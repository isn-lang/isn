//! Conservative static proofs about entries. Inconclusive cases are reported as info.

use crate::ast::{BinOp, Body, Entry, Expr, ExprKind, File, Item, Span};
use crate::desugar::{CScope, NameResolution, Program, Stream};
use crate::diag::Diagnostic;
use crate::num::Num;
use crate::read;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::sync::Arc;

/// Gap and missing-sink checks for domains whose endpoints have a proven order.
///
/// The sweep is exact for constants and for endpoints of the form `anchor + constant`.
/// Other endpoint expressions get an informational diagnostic rather than an inferred verdict.
pub fn coverage_warnings(prog: &Program) -> Vec<Diagnostic> {
    let may_return_block = stream_block_shapes(prog);
    let constants = Program {
        src: prog.src.clone(),
        streams: Vec::new(),
        index: Default::default(),
    };
    let mut out = Vec::new();
    for stream in &prog.streams {
        if !stream.entries.iter().any(|entry| entry.explicit_span) {
            continue;
        }
        let anchors: HashSet<&str> = stream
            .params
            .iter()
            .filter(|param| param.anchor)
            .map(|param| param.name.as_str())
            .collect();
        let mut entries = Vec::with_capacity(stream.entries.len());
        let mut unknown = Vec::new();
        let mut unknown_nonliteral = false;
        let mut unknown_bounds = false;
        let mut has_undefined_endpoint = false;
        let mut unknown_stream = false;
        for (order, entry) in stream.entries.iter().enumerate() {
            let bounds = match &entry.scope {
                CScope::Catcher { .. } => None,
                CScope::Range {
                    lo: lo_expr,
                    hi: hi_expr,
                    ..
                } => {
                    let lo_form = endpoint_form(&constants, lo_expr, &anchors);
                    let hi_form = endpoint_form(&constants, hi_expr, &anchors);
                    match (lo_form, hi_form) {
                        (Some(lo), Some(hi)) => {
                            let mut finite_preconditions = lo.finite_preconditions;
                            finite_preconditions.extend(hi.finite_preconditions);
                            let mut exact_preconditions = lo.exact_preconditions;
                            exact_preconditions.extend(hi.exact_preconditions);
                            Some(Bounds {
                                lo: lo.bound,
                                hi: hi.bound,
                                finite_preconditions,
                                exact_preconditions,
                                lo_span: lo_expr.span,
                                hi_span: hi_expr.span,
                                order,
                            })
                        }
                        (lo_form, hi_form) => {
                            unknown_bounds = true;
                            has_undefined_endpoint |=
                                matches!(lo_expr.strip().kind, ExprKind::Undefined)
                                    || matches!(hi_expr.strip().kind, ExprKind::Undefined);
                            if lo_form.is_none() {
                                unknown_nonliteral |=
                                    !matches!(lo_expr.strip().kind, ExprKind::Undefined);
                            }
                            if hi_form.is_none() {
                                unknown_nonliteral |=
                                    !matches!(hi_expr.strip().kind, ExprKind::Undefined);
                            }
                            unknown.extend(endpoint_names(prog, stream, lo_expr));
                            unknown.extend(endpoint_names(prog, stream, hi_expr));
                            unknown_stream |= endpoint_uses_stream(prog, stream, lo_expr)
                                || endpoint_uses_stream(prog, stream, hi_expr);
                            None
                        }
                    }
                }
            };
            entries.push(DomainEntry {
                bounds,
                explicit_span: entry.explicit_span,
                block: entry.block(),
                opaque_value: entry.block().is_none()
                    && expression_may_be_block_summary(
                        prog,
                        stream,
                        &entry.value,
                        &may_return_block,
                    ),
            });
        }

        let family = endpoint_family(&entries);
        if family.is_none() {
            unknown.extend(
                entries
                    .iter()
                    .filter_map(|entry| entry.bounds.as_ref())
                    .flat_map(|bounds| [&bounds.lo, &bounds.hi])
                    .filter_map(|bound| match bound {
                        CheckBound::Finite {
                            anchor: Some(anchor),
                            ..
                        } => Some(anchor.clone()),
                        _ => None,
                    }),
            );
        }
        if unknown_bounds || family.is_none() {
            let known_whole_line = entries.iter().any(|entry| {
                entry.bounds.as_ref().is_some_and(|bounds| {
                    matches!(bounds.lo, CheckBound::NegInf)
                        && matches!(bounds.hi, CheckBound::PosInf)
                })
            });
            let has_nested_blocks = entries.iter().any(|entry| entry.block.is_some());
            if known_whole_line && !has_nested_blocks {
                if !has_undefined_endpoint && entries.iter().any(|entry| entry.opaque_value) {
                    let at = entries
                        .iter()
                        .filter(|entry| entry.opaque_value)
                        .find_map(|entry| entry.bounds.as_ref().map(|bounds| bounds.lo_span))
                        .unwrap_or(stream.span);
                    out.push(nested_coverage_incomplete(&stream.name, at));
                }
                continue;
            }
            if has_undefined_endpoint {
                continue;
            }
            if unknown_bounds && !unknown_nonliteral && family.is_some() {
                continue;
            }
            let mut names: Vec<_> = unknown.into_iter().collect();
            names.sort();
            names.dedup();
            let detail = if names.is_empty() {
                "scope endpoints are not exact constants or one shared anchor plus constants"
                    .to_owned()
            } else {
                format!("scope endpoints depend on {}", names.join(", "))
            };
            let message = if !unknown_stream && !names.is_empty() {
                format!("coverage of `{}` depends on inputs", stream.name)
            } else {
                format!("coverage of `{}` could not be proved", stream.name)
            };
            let first = stream
                .entries
                .iter()
                .find(|entry| matches!(entry.scope, CScope::Range { .. }))
                .map(|entry| entry.scope.span())
                .unwrap_or(stream.span);
            out.push(
                Diagnostic::info("coverage-depends", message)
                    .primary(first, "no unconditional coverage verdict")
                    .note(detail)
                    .note("no gap or missing-sink warning was inferred for this stream"),
            );
            continue;
        }

        let family = family.expect("checked above");
        analyze_domain(
            prog,
            stream,
            &[],
            &entries,
            family.as_deref(),
            &may_return_block,
            &mut out,
        );
    }
    out.sort_by_key(|d| d.location().map_or(usize::MAX, |span| span.start));
    out
}

#[derive(Clone, Debug)]
struct Bounds {
    lo: CheckBound,
    hi: CheckBound,
    finite_preconditions: BTreeSet<String>,
    exact_preconditions: BTreeSet<String>,
    lo_span: Span,
    hi_span: Span,
    order: usize,
}

#[derive(Clone, Debug)]
enum CheckBound {
    NegInf,
    Finite { anchor: Option<String>, offset: Num },
    PosInf,
}

impl CheckBound {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (CheckBound::NegInf, CheckBound::NegInf) | (CheckBound::PosInf, CheckBound::PosInf) => {
                Ordering::Equal
            }
            (CheckBound::NegInf, _) | (_, CheckBound::PosInf) => Ordering::Less,
            (CheckBound::PosInf, _) | (_, CheckBound::NegInf) => Ordering::Greater,
            (CheckBound::Finite { offset: a, .. }, CheckBound::Finite { offset: b, .. }) => {
                a.cmp_num(b)
            }
        }
    }

    fn display(&self) -> String {
        match self {
            CheckBound::NegInf => "-inf".to_owned(),
            CheckBound::PosInf => "inf".to_owned(),
            CheckBound::Finite {
                anchor: None,
                offset,
            } => offset.to_string(),
            CheckBound::Finite {
                anchor: Some(anchor),
                offset,
            } if offset.is_zero() => anchor.clone(),
            CheckBound::Finite {
                anchor: Some(anchor),
                offset,
            } if offset.sign() < 0 => format!("{anchor} - {}", offset.neg()),
            CheckBound::Finite {
                anchor: Some(anchor),
                offset,
            } => format!("{anchor} + {offset}"),
        }
    }
}

struct Linear {
    coefficients: BTreeMap<String, Num>,
    offset: Num,
    finite_preconditions: BTreeSet<String>,
    exact_preconditions: BTreeSet<String>,
}

impl Linear {
    fn constant(value: Num) -> Self {
        Self {
            coefficients: BTreeMap::new(),
            offset: value,
            finite_preconditions: BTreeSet::new(),
            exact_preconditions: BTreeSet::new(),
        }
    }

    fn anchor(name: &str) -> Self {
        Self {
            coefficients: BTreeMap::from([(name.to_owned(), Num::one())]),
            offset: Num::zero(),
            finite_preconditions: BTreeSet::new(),
            exact_preconditions: BTreeSet::new(),
        }
    }

    fn add(self, other: Self, subtract: bool) -> Option<Self> {
        let mut exact_preconditions = self.exact_preconditions;
        exact_preconditions.extend(other.exact_preconditions.iter().cloned());
        exact_preconditions.extend(self.coefficients.keys().cloned());
        exact_preconditions.extend(other.coefficients.keys().cloned());

        let mut coefficients = self.coefficients;
        let mut finite_preconditions = self.finite_preconditions;
        finite_preconditions.extend(other.finite_preconditions);
        for (name, value) in other.coefficients {
            let value = if subtract { value.neg() } else { value };
            let next = match coefficients.remove(&name) {
                Some(current) => {
                    // Opposite-signed infinite terms make the source operation undefined.
                    if current.sign() != value.sign() {
                        finite_preconditions.insert(name.clone());
                    }
                    current.add(&value).ok()?
                }
                None => value,
            };
            if !finite_exact(&next) {
                return None;
            }
            if !next.is_zero() {
                coefficients.insert(name, next);
            }
        }
        let offset = if subtract {
            self.offset.sub(&other.offset).ok()?
        } else {
            self.offset.add(&other.offset).ok()?
        };
        finite_exact(&offset).then_some(Self {
            coefficients,
            offset,
            finite_preconditions,
            exact_preconditions,
        })
    }
}

fn finite_exact(value: &Num) -> bool {
    value.is_exact() && !value.is_infinite()
}

struct EndpointForm {
    bound: CheckBound,
    finite_preconditions: BTreeSet<String>,
    exact_preconditions: BTreeSet<String>,
}

fn endpoint_form(prog: &Program, expr: &Expr, anchors: &HashSet<&str>) -> Option<EndpointForm> {
    if let Some(value) = constant(prog, expr) {
        let bound = match value {
            Num::NegInf => Some(CheckBound::NegInf),
            Num::PosInf => Some(CheckBound::PosInf),
            value if finite_exact(&value) => Some(CheckBound::Finite {
                anchor: None,
                offset: value,
            }),
            _ => None,
        };
        return bound.map(|bound| EndpointForm {
            bound,
            finite_preconditions: BTreeSet::new(),
            exact_preconditions: BTreeSet::new(),
        });
    }
    let Linear {
        coefficients,
        offset,
        finite_preconditions,
        exact_preconditions,
    } = linear_endpoint(expr, anchors)?;
    let coefficients: Vec<_> = coefficients
        .into_iter()
        .filter(|(_, coefficient)| !coefficient.is_zero())
        .collect();
    let bound = match coefficients.as_slice() {
        [] => Some(CheckBound::Finite {
            anchor: None,
            offset,
        }),
        [(anchor, coefficient)] if coefficient.cmp_num(&Num::one()) == Ordering::Equal => {
            Some(CheckBound::Finite {
                anchor: Some(anchor.clone()),
                offset,
            })
        }
        _ => None,
    }?;
    Some(EndpointForm {
        bound,
        finite_preconditions,
        exact_preconditions,
    })
}

fn linear_endpoint(expr: &Expr, anchors: &HashSet<&str>) -> Option<Linear> {
    let expr = expr.strip();
    match &expr.kind {
        ExprKind::Num(value) if finite_exact(value) => Some(Linear::constant(value.clone())),
        ExprKind::Name(name) if anchors.contains(name.as_str()) => Some(Linear::anchor(name)),
        ExprKind::Neg(inner) => {
            let mut linear = linear_endpoint(inner, anchors)?;
            linear.offset = linear.offset.neg();
            for coefficient in linear.coefficients.values_mut() {
                *coefficient = coefficient.neg();
            }
            Some(linear)
        }
        ExprKind::Bin(BinOp::Add, left, right) => {
            linear_endpoint(left, anchors)?.add(linear_endpoint(right, anchors)?, false)
        }
        ExprKind::Bin(BinOp::Sub, left, right) => {
            linear_endpoint(left, anchors)?.add(linear_endpoint(right, anchors)?, true)
        }
        ExprKind::Chain(first, links) => {
            let mut value = linear_endpoint(first, anchors)?;
            for link in links {
                let right = linear_endpoint(&link.rhs, anchors)?;
                value = match link.op {
                    BinOp::Add => value.add(right, false)?,
                    BinOp::Sub => value.add(right, true)?,
                    _ => return None,
                };
            }
            Some(value)
        }
        _ => None,
    }
}

fn endpoint_family(entries: &[DomainEntry<'_>]) -> Option<Option<String>> {
    let mut family = None;
    let mut saw_finite = false;
    for bounds in entries.iter().filter_map(|entry| entry.bounds.as_ref()) {
        for bound in [&bounds.lo, &bounds.hi] {
            if let CheckBound::Finite { anchor, .. } = bound {
                if saw_finite && family.as_ref() != Some(anchor) {
                    return None;
                }
                family = Some(anchor.clone());
                saw_finite = true;
            }
        }
    }
    Some(family.flatten())
}

struct DomainEntry<'a> {
    bounds: Option<Bounds>,
    explicit_span: bool,
    block: Option<&'a Body>,
    opaque_value: bool,
}

fn endpoint_names(prog: &Program, stream: &Stream, expr: &Expr) -> HashSet<String> {
    let inputs: HashSet<&str> = stream
        .params
        .iter()
        .map(|param| param.name.as_str())
        .collect();
    let mut names = HashSet::new();
    expr.walk(&mut |node| {
        if let ExprKind::Name(name) = &node.kind {
            if inputs.contains(name.as_str())
                || matches!(
                    prog.resolve_name(name, false),
                    NameResolution::Free | NameResolution::Stream(_)
                )
            {
                names.insert(name.clone());
            }
        }
    });
    names
}

fn endpoint_uses_stream(prog: &Program, stream: &Stream, expr: &Expr) -> bool {
    let inputs: HashSet<&str> = stream
        .params
        .iter()
        .map(|param| param.name.as_str())
        .collect();
    let mut uses_stream = false;
    expr.walk(&mut |node| {
        if let ExprKind::Name(name) = &node.kind {
            if !inputs.contains(name.as_str())
                && matches!(prog.resolve_name(name, false), NameResolution::Stream(_))
            {
                uses_stream = true;
            }
        }
    });
    uses_stream
}

fn stream_block_shapes(prog: &Program) -> Vec<bool> {
    let mut may_return_block = vec![false; prog.streams.len()];
    let mut callers = vec![Vec::new(); prog.streams.len()];
    for (caller, stream) in prog.streams.iter().enumerate() {
        let mut dependencies = HashSet::new();
        for entry in &stream.entries {
            if expression_may_be_block(prog, stream, &entry.value, &mut dependencies) {
                may_return_block[caller] = true;
            }
        }
        for callee in dependencies {
            callers[callee].push(caller);
        }
    }

    let mut pending: VecDeque<_> = may_return_block
        .iter()
        .enumerate()
        .filter_map(|(index, &may)| may.then_some(index))
        .collect();
    while let Some(callee) = pending.pop_front() {
        for &caller in &callers[callee] {
            if !may_return_block[caller] {
                may_return_block[caller] = true;
                pending.push_back(caller);
            }
        }
    }
    may_return_block
}

fn expression_may_be_block(
    prog: &Program,
    stream: &Stream,
    expr: &Expr,
    dependencies: &mut HashSet<usize>,
) -> bool {
    match &expr.strip().kind {
        ExprKind::Block(_) => true,
        ExprKind::Call(callee, _) => match &callee.strip().kind {
            ExprKind::Name(name) => {
                let has_input = stream.params.iter().any(|param| param.name == *name);
                match prog.resolve_name(name, has_input) {
                    NameResolution::Input => true,
                    NameResolution::Stream(index) => {
                        dependencies.insert(index);
                        false
                    }
                    NameResolution::Free => false,
                    NameResolution::Reserved => false,
                }
            }
            _ => true,
        },
        ExprKind::Name(name) => {
            let has_input = stream.params.iter().any(|param| param.name == *name);
            match prog.resolve_name(name, has_input) {
                NameResolution::Input => true,
                NameResolution::Stream(index) => {
                    dependencies.insert(index);
                    false
                }
                NameResolution::Free | NameResolution::Reserved => false,
            }
        }
        _ => false,
    }
}

fn expression_may_be_block_summary(
    prog: &Program,
    stream: &Stream,
    expr: &Expr,
    may_return_block: &[bool],
) -> bool {
    let mut dependencies = HashSet::new();
    expression_may_be_block(prog, stream, expr, &mut dependencies)
        || dependencies
            .into_iter()
            .any(|index| may_return_block[index])
}

fn callable_may_be_block(
    prog: &Program,
    stream: &Stream,
    name: &str,
    may_return_block: &[bool],
) -> bool {
    let has_input = stream.params.iter().any(|param| param.name == name);
    match prog.resolve_name(name, has_input) {
        NameResolution::Input => true,
        NameResolution::Stream(index) => may_return_block[index],
        NameResolution::Free => false,
        NameResolution::Reserved => false,
    }
}

fn nested_coverage_incomplete(label: &str, at: Span) -> Diagnostic {
    Diagnostic::info(
        "coverage-incomplete",
        format!("nested coverage under `{label}` was not checked"),
    )
    .primary(at, "the value is not a literal block")
    .note("nested checks descend through literal blocks; mixed values and potentially block-valued calls are not resolved")
}

fn analyze_domain(
    prog: &Program,
    stream: &Stream,
    path: &[String],
    entries: &[DomainEntry<'_>],
    anchor: Option<&str>,
    may_return_block: &[bool],
    out: &mut Vec<Diagnostic>,
) {
    let finite_preconditions: BTreeSet<_> = entries
        .iter()
        .filter_map(|entry| entry.bounds.as_ref())
        .flat_map(|bounds| bounds.finite_preconditions.iter().cloned())
        .collect();
    let exact_preconditions: BTreeSet<_> = entries
        .iter()
        .filter_map(|entry| entry.bounds.as_ref())
        .flat_map(|bounds| bounds.exact_preconditions.iter().cloned())
        .collect();
    if entries.iter().any(|entry| entry.explicit_span) {
        let mut intervals: Vec<Bounds> = entries
            .iter()
            .filter_map(|entry| entry.bounds.as_ref())
            .filter(|bounds| bounds.lo.cmp(&bounds.hi) != Ordering::Greater)
            .cloned()
            .collect();
        intervals.sort_by(|a, b| {
            a.lo.cmp(&b.lo)
                .then_with(|| a.hi.cmp(&b.hi))
                .then_with(|| a.order.cmp(&b.order))
        });
        let label = if path.is_empty() {
            stream.name.clone()
        } else {
            format!("{}.{}", stream.name, path.join("."))
        };
        warn_for_intervals(
            prog,
            &label,
            &intervals,
            anchor,
            &finite_preconditions,
            &exact_preconditions,
            out,
        );
    }

    if entries.is_empty() {
        return;
    }
    if entries.iter().any(|entry| entry.block.is_none()) {
        if entries
            .iter()
            .any(|entry| entry.block.is_some() || entry.opaque_value)
        {
            let label = if path.is_empty() {
                stream.name.clone()
            } else {
                format!("{}.{}", stream.name, path.join("."))
            };
            let at = entries
                .iter()
                .filter(|entry| entry.block.is_none())
                .find_map(|entry| entry.bounds.as_ref().map(|bounds| bounds.lo_span))
                .unwrap_or(stream.span);
            out.push(nested_coverage_incomplete(&label, at));
        }
        return;
    }
    let mut children: BTreeMap<String, Vec<DomainEntry<'_>>> = BTreeMap::new();
    for parent in entries {
        let bounds = parent.bounds.clone();
        let explicit_span = parent.explicit_span;
        let block = parent.block.expect("all values are blocks");
        for child in &block.entries {
            match child {
                Entry::Keyed { name, value, .. } => {
                    children
                        .entry(name.name.clone())
                        .or_default()
                        .push(DomainEntry {
                            bounds: bounds.clone(),
                            explicit_span,
                            block: match &value.kind {
                                ExprKind::Block(body) => Some(body),
                                _ => None,
                            },
                            opaque_value: expression_may_be_block_summary(
                                prog,
                                stream,
                                value,
                                may_return_block,
                            ),
                        });
                }
                Entry::Call { name, .. } => {
                    children
                        .entry(name.name.clone())
                        .or_default()
                        .push(DomainEntry {
                            bounds: bounds.clone(),
                            explicit_span,
                            block: None,
                            opaque_value: callable_may_be_block(
                                prog,
                                stream,
                                &name.name,
                                may_return_block,
                            ),
                        });
                }
                Entry::Scoped { .. } => {}
            }
        }
    }
    for (key, child_entries) in children {
        let mut child_path = path.to_vec();
        child_path.push(key);
        analyze_domain(
            prog,
            stream,
            &child_path,
            &child_entries,
            anchor,
            may_return_block,
            out,
        );
    }
}

fn warn_for_intervals(
    prog: &Program,
    label: &str,
    intervals: &[Bounds],
    anchor: Option<&str>,
    finite_preconditions: &BTreeSet<String>,
    exact_preconditions: &BTreeSet<String>,
    out: &mut Vec<Diagnostic>,
) {
    if intervals.is_empty() {
        return;
    }
    let mut merged: Vec<Bounds> = Vec::new();
    for interval in intervals {
        let Some(current) = merged.last_mut() else {
            merged.push(interval.clone());
            continue;
        };
        if interval.lo.cmp(&current.hi) == Ordering::Greater {
            let left = current.clone();
            emit_gap(
                prog,
                label,
                &left,
                interval,
                anchor,
                finite_preconditions,
                exact_preconditions,
                out,
            );
            merged.push(interval.clone());
        } else if interval.hi.cmp(&current.hi) == Ordering::Greater
            || (interval.hi.cmp(&current.hi) == Ordering::Equal && interval.order > current.order)
        {
            current.hi = interval.hi.clone();
            current.hi_span = interval.hi_span;
            current.order = interval.order;
        }
    }
    let last = merged.last().expect("nonempty intervals");
    if last.hi.cmp(&CheckBound::PosInf) == Ordering::Less {
        let endpoint = last.hi.display();
        let text = prog.text(last.hi_span);
        let mut diagnostic = Diagnostic::warning(
            "missing-sink",
            format!("`{label}` has no value after {endpoint}"),
        )
        .primary(last.hi_span, "the last scope ends here")
        .help(format!(
            "end with a scope that reaches `inf_t`, such as `[{text} =>] : 0`"
        ));
        if let Some(note) = precondition_note(anchor, finite_preconditions, exact_preconditions) {
            diagnostic = diagnostic.note(note);
        }
        out.push(diagnostic);
    }
}

fn emit_gap(
    prog: &Program,
    label: &str,
    left: &Bounds,
    right: &Bounds,
    anchor: Option<&str>,
    finite_preconditions: &BTreeSet<String>,
    exact_preconditions: &BTreeSet<String>,
    out: &mut Vec<Diagnostic>,
) {
    let from = left.hi.display();
    let to = right.lo.display();
    let left_text = prog.text(left.hi_span);
    let right_text = prog.text(right.lo_span);
    let mut diagnostic = Diagnostic::warning(
        "gap",
        format!("`{label}` has no value between {from} and {to}"),
    )
    .primary(left.hi_span, "covered up to here")
    .secondary(right.lo_span, "and from here")
    .note(format!("a read between {from} and {to} has no value"));
    if !left_text.is_empty() && !right_text.is_empty() {
        diagnostic = diagnostic.help(format!(
            "if the gap is deliberate, cover it with `[{left_text} => {right_text}] : undefined`"
        ));
    }
    if let Some(note) = precondition_note(anchor, finite_preconditions, exact_preconditions) {
        diagnostic = diagnostic.note(note);
    }
    out.push(diagnostic);
}

fn precondition_note(
    anchor: Option<&str>,
    finite_preconditions: &BTreeSet<String>,
    exact_preconditions: &BTreeSet<String>,
) -> Option<String> {
    let mut finite_names = finite_preconditions.clone();
    if let Some(anchor) = anchor {
        finite_names.insert(anchor.to_owned());
    }
    let exact_names = exact_preconditions.clone();
    finite_names.extend(exact_names.iter().cloned());
    finite_names.retain(|name| !exact_names.contains(name));
    if exact_names.is_empty() && finite_names.is_empty() {
        return None;
    }
    let mut conditions = Vec::new();
    for (names, qualifier) in [
        (&exact_names, "finite and exact"),
        (&finite_names, "finite"),
    ] {
        if names.is_empty() {
            continue;
        }
        let names: Vec<_> = names.iter().map(|name| format!("`{name}_t`")).collect();
        let joined = match names.as_slice() {
            [name] => name.clone(),
            [first, second] => format!("{first} and {second}"),
            _ => format!(
                "{} and {}",
                names[..names.len() - 1].join(", "),
                names.last().expect("nonempty")
            ),
        };
        let verb = if names.len() == 1 { "is" } else { "are" };
        conditions.push(format!("{joined} {verb} {qualifier}"));
    }
    Some(format!(
        "this result holds when {}",
        conditions.join(", and ")
    ))
}

/// A literal undefined span endpoint makes coverage unknown.
pub fn undefined_endpoints(file: &File) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for item in &file.items {
        let Item::Stream(stream) = item else { continue };
        for entry in &stream.body.entries {
            let Entry::Scoped { scope, .. } = entry else {
                continue;
            };
            if !scope.arrow {
                continue;
            }
            for endpoint in [scope.start.as_ref(), scope.end.as_ref()]
                .into_iter()
                .flatten()
            {
                if matches!(endpoint.strip().kind, ExprKind::Undefined) {
                    out.push(
                        Diagnostic::warning(
                            "undefined-endpoint",
                            "`undefined` as an endpoint makes coverage unknown",
                        )
                        .primary(endpoint.span, "this endpoint makes coverage unknown")
                        .help("omit the bound if the span is unbounded in this direction")
                        .help("if the bound is real but unknown, use a free name")
                        .help("if nothing belongs here, leave a gap or declare `: undefined`"),
                    );
                }
            }
        }
    }
    out
}

/// Tags after the first consecutive `_t` do not change the value or anchor.
pub fn redundant_axis_tags(file: &File) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for item in &file.items {
        match item {
            Item::Binding(binding) => visit_tagged_expr(&binding.value, &mut out),
            Item::Stream(stream) => {
                for param in &stream.params {
                    visit_ident_tags(&param.name, &mut out);
                }
                visit_body(&stream.body, &mut out);
            }
        }
    }
    out.sort_by_key(|d| d.location().map_or(usize::MAX, |span| span.start));
    out
}

fn visit_body(body: &Body, out: &mut Vec<Diagnostic>) {
    for entry in &body.entries {
        match entry {
            Entry::Scoped { scope, value, .. } => {
                if let Some(start) = &scope.start {
                    visit_tagged_expr(start, out);
                }
                if let Some(end) = &scope.end {
                    visit_tagged_expr(end, out);
                }
                visit_tagged_expr(value, out);
            }
            Entry::Keyed { value, .. } => visit_tagged_expr(value, out),
            Entry::Call { name, args, .. } => {
                visit_ident_tags(name, out);
                for arg in args {
                    visit_tagged_expr(arg, out);
                }
            }
        }
    }
}

fn visit_ident_tags(name: &crate::ast::Ident, out: &mut Vec<Diagnostic>) {
    for tag in name.tags.iter().skip(1) {
        redundant_tag(*tag, out);
    }
}

fn visit_tagged_expr(expr: &Expr, out: &mut Vec<Diagnostic>) {
    expr.walk(&mut |node| match &node.kind {
        ExprKind::Tag(inner, tag) if tagged_through_parens(inner) => {
            redundant_tag(*tag, out);
        }
        ExprKind::Block(body) => {
            for entry in &body.entries {
                if let Entry::Call { name, .. } = entry {
                    visit_ident_tags(name, out);
                }
            }
        }
        _ => {}
    });
}

fn tagged_through_parens(expr: &Expr) -> bool {
    let mut expr = expr;
    loop {
        match &expr.kind {
            ExprKind::Paren(inner) => expr = inner,
            ExprKind::Tag(..) => return true,
            _ => return false,
        }
    }
}

fn redundant_tag(tag: Span, out: &mut Vec<Diagnostic>) {
    out.push(
        Diagnostic::warning("redundant-tag", "the second `_t` does nothing")
            .primary(tag, "already on the axis")
            .help("remove this `_t`")
            .fix(tag, ""),
    );
}

/// Free names used in source one edit away from a defined name are likely typos.
pub fn likely_typos(prog: &Program) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut near = NearStreams::new(prog);
    for stream in &prog.streams {
        let inputs: HashSet<&str> = stream.params.iter().map(|p| p.name.as_str()).collect();
        let mut cx = TypoCx {
            prog,
            inputs: &inputs,
            near: &mut near,
            seen: &mut seen,
            out: &mut out,
        };
        for entry in &stream.entries {
            match &entry.scope {
                CScope::Range { lo, hi, .. } => {
                    visit_expr(lo, &mut cx);
                    visit_expr(hi, &mut cx);
                }
                CScope::Catcher { .. } => {}
            }
            visit_expr(&entry.value, &mut cx);
        }
    }
    out.sort_by_key(|d| d.location().map_or(usize::MAX, |span| span.start));
    out
}

/// Reachable stream names one edit away from a name. Stream resolution does not depend on the
/// enclosing stream, so each distinct free name scans the program's streams once.
struct NearStreams<'p> {
    streams: Vec<&'p str>,
    cache: BTreeMap<String, Vec<&'p str>>,
}

impl<'p> NearStreams<'p> {
    fn new(prog: &'p Program) -> Self {
        let streams = prog
            .index
            .keys()
            .map(String::as_str)
            .filter(|name| matches!(prog.resolve_name(name, false), NameResolution::Stream(_)))
            .collect();
        Self {
            streams,
            cache: BTreeMap::new(),
        }
    }

    fn of(&mut self, name: &str) -> &[&'p str] {
        if !self.cache.contains_key(name) {
            let near = self
                .streams
                .iter()
                .copied()
                .filter(|candidate| one_edit_apart(name, candidate))
                .collect();
            self.cache.insert(name.to_string(), near);
        }
        &self.cache[name]
    }
}

struct TypoCx<'a, 'p> {
    prog: &'p Program,
    inputs: &'a HashSet<&'a str>,
    near: &'a mut NearStreams<'p>,
    seen: &'a mut HashSet<(Span, String)>,
    out: &'a mut Vec<Diagnostic>,
}

fn visit_expr(expr: &Expr, cx: &mut TypoCx) {
    expr.walk(&mut |node| {
        if let ExprKind::Name(name) = &node.kind {
            visit_name(node.span, name, cx);
        }
    });
}

fn visit_name(span: Span, name: &str, cx: &mut TypoCx) {
    let TypoCx {
        prog,
        inputs,
        near,
        seen,
        out,
    } = cx;
    if seen.contains(&(span, name.to_string())) {
        return;
    }
    if crate::read::is_native_name(name) {
        return;
    }
    if !matches!(
        prog.resolve_name(name, inputs.contains(name)),
        NameResolution::Free
    ) {
        return;
    }

    // An input shadows a stream of the same name, so such a stream is judged as an input.
    let near_inputs = inputs.iter().copied().filter(|candidate| {
        one_edit_apart(name, candidate)
            && matches!(prog.resolve_name(candidate, true), NameResolution::Input)
    });
    let near_streams = near
        .of(name)
        .iter()
        .copied()
        .filter(|candidate| !inputs.contains(candidate));
    let mut matches = near_inputs.chain(near_streams);
    let (Some(target), None) = (matches.next(), matches.next()) else {
        return;
    };

    seen.insert((span, name.to_string()));
    out.push(
        Diagnostic::warning(
            "likely-typo",
            format!("`{name}` may be a typo for `{target}`"),
        )
        .primary(span, format!("did you mean `{target}`?")),
    );
}

fn one_edit_apart(a: &str, b: &str) -> bool {
    let mut a = a.chars();
    let mut b = b.chars();
    loop {
        let a_before = a.as_str();
        let b_before = b.as_str();
        match (a.next(), b.next()) {
            (Some(ac), Some(bc)) if ac == bc => {}
            (Some(_), Some(_)) => {
                return a.as_str() == b.as_str()
                    || a.as_str() == b_before
                    || a_before == b.as_str();
            }
            (Some(_), None) => return a.as_str().is_empty(),
            (None, Some(_)) => return b.as_str().is_empty(),
            (None, None) => return false,
        }
    }
}

/// Later plain entries together cover this entry wherever the reader can reach it.
#[derive(Clone, Debug)]
pub struct NeverWinsProof {
    pub entry: Span,
    coverage: ProofCoverage,
}

#[derive(Clone, Debug)]
enum ProofCoverage {
    Catcher(Span),
    Range {
        root: Arc<Node>,
        cells: usize,
        first: usize,
        last: usize,
    },
}

impl NeverWinsProof {
    /// The later entries used by this proof, in source order.
    pub fn covered_by(&self) -> Vec<Span> {
        let mut spans = Vec::new();
        match &self.coverage {
            ProofCoverage::Catcher(span) => spans.push(*span),
            ProofCoverage::Range {
                root,
                cells,
                first,
                last,
            } => {
                witnesses(root, 0, cells - 1, *first, *last, &mut spans);
            }
        }
        spans.sort_by_key(|s| (s.start, s.end));
        spans.dedup();
        spans
    }
}

enum Coverage {
    Range(Num, Num),
    Catcher,
}

/// A persistent union of closed intervals, represented by endpoint points and open
/// intervals between them. Snapshots share nodes, so proofs need not copy witnesses.
#[derive(Debug)]
struct Node {
    full: bool,
    witness: Option<Span>,
    left: Option<Arc<Node>>,
    right: Option<Arc<Node>>,
}

/// Proves whole entries unreachable. This deliberately does not attempt per-key proofs.
pub fn never_winning_entries(prog: &Program) -> Vec<NeverWinsProof> {
    let mut proofs = Vec::new();
    // Error recovery can give an entry a span that includes skipped source.
    if !crate::parse::parse(&prog.src).diags.is_empty() {
        return proofs;
    }
    // Constant expressions cannot refer to this program. An empty program lets the
    // reader evaluate them without rescanning all streams for each endpoint.
    let constants = Program {
        src: prog.src.clone(),
        streams: Vec::new(),
        index: Default::default(),
    };
    for stream in &prog.streams {
        // Same-coordinate self-reads see only earlier entries. Exclude every stream
        // that could initiate such a read, directly or through an input/other stream.
        if !cannot_call_stream(prog, stream) {
            continue;
        }
        let scopes: Vec<_> = stream
            .entries
            .iter()
            .map(|e| coverage(&constants, &e.scope))
            .collect();
        let mut endpoints: Vec<Num> = scopes
            .iter()
            .filter_map(|scope| match scope {
                Some(Coverage::Range(lo, hi)) => Some((lo, hi)),
                _ => None,
            })
            .flat_map(|(lo, hi)| [lo.clone(), hi.clone()])
            .collect();
        endpoints.sort_by(Num::cmp_num);
        endpoints.dedup_by(|a, b| a.cmp_num(b) == Ordering::Equal);
        let cells = if endpoints.is_empty() {
            0
        } else {
            endpoints.len() * 2 - 1
        };
        let mut root: Option<Arc<Node>> = None;
        let mut catcher = None;
        for (i, entry) in stream.entries.iter().enumerate().rev() {
            match &scopes[i] {
                Some(Coverage::Catcher) => {
                    if let Some(span) = catcher {
                        proofs.push(NeverWinsProof {
                            entry: entry.span,
                            coverage: ProofCoverage::Catcher(span),
                        });
                    }
                    if entry.block().is_none() {
                        catcher = Some(entry.span);
                    }
                }
                Some(Coverage::Range(lo, hi)) => {
                    let first = 2 * endpoints
                        .binary_search_by(|n| n.cmp_num(lo))
                        .expect("endpoint exists");
                    let last = 2 * endpoints
                        .binary_search_by(|n| n.cmp_num(hi))
                        .expect("endpoint exists");
                    if root
                        .as_ref()
                        .is_some_and(|n| covered(n, 0, cells - 1, first, last))
                    {
                        proofs.push(NeverWinsProof {
                            entry: entry.span,
                            coverage: ProofCoverage::Range {
                                root: Arc::clone(root.as_ref().expect("covered root")),
                                cells,
                                first,
                                last,
                            },
                        });
                    }
                    if entry.block().is_none() {
                        root = Some(insert(root.as_ref(), 0, cells - 1, first, last, entry.span));
                    }
                }
                None => {}
            }
        }
    }
    proofs.sort_by_key(|p| (p.entry.start, p.entry.end));
    proofs
}

fn insert(
    node: Option<&Arc<Node>>,
    lo: usize,
    hi: usize,
    first: usize,
    last: usize,
    span: Span,
) -> Arc<Node> {
    if let Some(node) = node
        && node.full
    {
        return Arc::clone(node);
    }
    if first <= lo && hi <= last {
        return Arc::new(Node {
            full: true,
            witness: Some(span),
            left: None,
            right: None,
        });
    }
    let mid = lo + (hi - lo) / 2;
    let mut left = node.and_then(|n| n.left.clone());
    let mut right = node.and_then(|n| n.right.clone());
    if first <= mid {
        left = Some(insert(left.as_ref(), lo, mid, first, last, span));
    }
    if last > mid {
        right = Some(insert(right.as_ref(), mid + 1, hi, first, last, span));
    }
    let full = left.as_ref().is_some_and(|n| n.full) && right.as_ref().is_some_and(|n| n.full);
    Arc::new(Node {
        full,
        witness: None,
        left,
        right,
    })
}

fn covered(node: &Node, lo: usize, hi: usize, first: usize, last: usize) -> bool {
    if node.full {
        return true;
    }
    if first <= lo && hi <= last {
        return false;
    }
    let mid = lo + (hi - lo) / 2;
    (first > mid
        || node
            .left
            .as_ref()
            .is_some_and(|n| covered(n, lo, mid, first, last)))
        && (last <= mid
            || node
                .right
                .as_ref()
                .is_some_and(|n| covered(n, mid + 1, hi, first, last)))
}

fn witnesses(node: &Node, lo: usize, hi: usize, first: usize, last: usize, out: &mut Vec<Span>) {
    if let Some(span) = node.witness {
        out.push(span);
        return;
    }
    let mid = lo + (hi - lo) / 2;
    if first <= mid {
        witnesses(
            node.left.as_ref().expect("covered left"),
            lo,
            mid,
            first,
            last,
            out,
        );
    }
    if last > mid {
        witnesses(
            node.right.as_ref().expect("covered right"),
            mid + 1,
            hi,
            first,
            last,
            out,
        );
    }
}

fn cannot_call_stream(prog: &Program, stream: &Stream) -> bool {
    let mut safe = true;
    let inputs: HashSet<&str> = stream.params.iter().map(|p| p.name.as_str()).collect();
    let mut visit = |e: &Expr| {
        e.walk(&mut |node| match &node.kind {
            ExprKind::Call(..) => safe = false,
            ExprKind::Name(name) => {
                let input = inputs.contains(name.as_str());
                if matches!(
                    prog.resolve_name(name, input),
                    NameResolution::Input | NameResolution::Stream(_)
                ) {
                    safe = false;
                }
            }
            ExprKind::Block(body)
                if body.entries.iter().any(|e| matches!(e, Entry::Call { .. })) =>
            {
                safe = false
            }
            _ => {}
        });
    };
    for entry in &stream.entries {
        if let CScope::Range { lo, hi, .. } = &entry.scope {
            visit(lo);
            visit(hi);
        }
        visit(&entry.value);
    }
    safe
}

fn constant(prog: &Program, expr: &Expr) -> Option<Num> {
    let mut allowed = true;
    expr.walk(&mut |node| {
        if matches!(
            node.kind,
            ExprKind::Name(_)
                | ExprKind::Undefined
                | ExprKind::Call(..)
                | ExprKind::Block(_)
                | ExprKind::Path(..)
                | ExprKind::Error
        ) {
            allowed = false;
        }
    });
    if !allowed {
        return None;
    }
    let value = read::read(prog, expr, &Num::zero(), None).as_num()?;
    value.is_exact().then_some(value)
}

fn coverage(prog: &Program, scope: &CScope) -> Option<Coverage> {
    match scope {
        CScope::Catcher { .. } => Some(Coverage::Catcher),
        CScope::Range { lo, hi, .. } => {
            let lo = constant(prog, lo)?;
            let hi = constant(prog, hi)?;
            (lo.cmp_num(&hi) != Ordering::Greater).then_some(Coverage::Range(lo, hi))
        }
    }
}

#[cfg(test)]
mod typo_tests {
    use super::one_edit_apart;

    #[test]
    fn exactly_one_unicode_scalar_edit() {
        for (a, b, expected) in [
            ("", "", false),
            ("", "é", true),
            ("é", "", true),
            ("a", "a", false),
            ("é", "ø", true),
            ("café", "cafés", true),
            ("café", "cafè", true),
            ("café", "cfe", false),
            ("ab", "ba", false),
            ("aaaa", "aaba", true),
            ("abc", "axbc", true),
            ("abc", "axbd", false),
            ("abc", "abcdef", false),
        ] {
            assert_eq!(one_edit_apart(a, b), expected, "{a:?} {b:?}");
            assert_eq!(one_edit_apart(b, a), expected, "{b:?} {a:?}");
        }
    }
}
