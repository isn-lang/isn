use isn::api::{Coordinate, Model, Reading, Value};
use isn::desugar::compile;
use isn::diag::{Source, render_all};

fn coverage_diagnostics(source: &str) -> Vec<isn::diag::Diagnostic> {
    compile(source)
        .1
        .into_iter()
        .filter(|diagnostic| {
            matches!(
                diagnostic.code,
                "gap" | "missing-sink" | "coverage-depends" | "coverage-incomplete"
            )
        })
        .collect()
}

#[test]
fn reports_an_interior_gap_with_both_inclusive_boundaries() {
    let source = "level() {\n    [0_t => 3_t] : 1,\n    [5_t =>] : 2,\n}\n";
    let diagnostics = coverage_diagnostics(source);
    assert_eq!(diagnostics.len(), 1);
    let gap = &diagnostics[0];
    assert_eq!(gap.code, "gap");
    assert_eq!(gap.message, "`level` has no value between 3 and 5");
    assert_eq!(gap.labels.len(), 2);
    assert_eq!(
        &source[gap.labels[0].span.start..gap.labels[0].span.end],
        "3_t"
    );
    assert_eq!(
        &source[gap.labels[1].span.start..gap.labels[1].span.end],
        "5_t"
    );

    let model = Model::compile(source);
    let query = model.query("level").unwrap();
    assert!(matches!(
        query.read(&Coordinate::integer(4), None),
        Reading::Gap { .. }
    ));
    assert!(matches!(
        query.read(&Coordinate::integer(3), None),
        Reading::Value {
            value: Value::Number(_),
            ..
        }
    ));
}

#[test]
fn points_only_and_explicit_undefined_coverage_are_exempt() {
    assert!(coverage_diagnostics("points() { [0_t]: 1, [10_t]: 2 }\n").is_empty());
    assert!(coverage_diagnostics(
        "sensor() {\n    [0_t => 3_t] : 1,\n    [3_t => 5_t] : undefined,\n    [5_t =>] : 2,\n}\n"
    )
    .is_empty());
}

#[test]
fn closed_endpoints_and_infinities_keep_their_exact_order() {
    assert!(
        coverage_diagnostics(
            "joined() { [-inf_t => 0_t]: 1, [0_t => 1/2_t]: 2, [1/2_t => inf_t]: 3 }\n"
        )
        .is_empty()
    );
    let diagnostics = coverage_diagnostics("split() { [-inf_t => 0_t]: 1, [1/2_t => inf_t]: 2 }\n");
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(
        diagnostics[0].message,
        "`split` has no value between 0 and 0.5"
    );
}

#[test]
fn reports_a_missing_sink_but_not_for_a_points_only_stream() {
    assert!(coverage_diagnostics("points() { [0_t]: 1, [5_t]: 2 }\n").is_empty());
    let source = "burn() { [0_t => 5_t]: 1 }\n";
    let diagnostics = coverage_diagnostics(source);
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].code, "missing-sink");
    assert_eq!(diagnostics[0].message, "`burn` has no value after 5");
    assert!(matches!(
        Model::compile(source)
            .query("burn")
            .unwrap()
            .read(&Coordinate::integer(6), None),
        Reading::Gap { .. }
    ));
}

#[test]
fn same_anchor_offsets_require_exact_finite_anchors() {
    let diagnostics =
        coverage_diagnostics("relative(x_t) { [x_t => x_t + 3_t]: 1, [x_t + 5_t =>]: 2 }\n");
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(
        diagnostics[0].message,
        "`relative` has no value between x + 3 and x + 5"
    );
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.contains("`x_t` is finite and exact"))
    );
}

#[test]
fn approximate_anchor_rounding_can_collapse_a_static_gap() {
    let source = "s(x_t) { [x_t + 3_t => x_t + 3_t]: 1, [x_t + 5_t =>]: 2 }\n";
    let diagnostics = coverage_diagnostics(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].code, "gap");
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.contains("`x_t` is finite and exact")),
        "{:?}",
        diagnostics[0].notes
    );

    let model = Model::compile(source);
    let lower = model
        .coordinate("sqrt(10000000000000000000000000000000000000000) + 3", None)
        .unwrap();
    let upper = model
        .coordinate("sqrt(10000000000000000000000000000000000000000) + 5", None)
        .unwrap();
    assert_eq!(lower, upper);

    let query = model
        .query("s(sqrt(10000000000000000000000000000000000000000)_t)")
        .unwrap();
    let reading = query.read(&lower, None);
    assert!(matches!(reading, Reading::Value { .. }), "{reading:?}");

    let exact_query = model.query("s(10_t)").unwrap();
    assert!(matches!(
        exact_query.read(&Coordinate::integer(14), None),
        Reading::Gap { .. }
    ));

    let sink_source = "burn(x_t) { [x_t => x_t + 1e308_t]: 1 }\n";
    let sink_diagnostics = coverage_diagnostics(sink_source);
    assert_eq!(sink_diagnostics.len(), 1, "{sink_diagnostics:?}");
    assert_eq!(sink_diagnostics[0].code, "missing-sink");
    assert!(
        sink_diagnostics[0]
            .notes
            .iter()
            .any(|note| note.contains("`x_t` is finite and exact")),
        "{:?}",
        sink_diagnostics[0].notes
    );
    let sink_query = Model::compile(sink_source)
        .query("burn(exp(709)_t)")
        .unwrap();
    assert!(matches!(
        sink_query.read(&Coordinate::approx(1.5e308).unwrap(), None),
        Reading::Value { .. }
    ));
}

#[test]
fn anchor_cancellation_keeps_finite_preconditions_and_reader_errors() {
    for expression in [
        "x_t - x_t",
        "(x_t + 1_t) - (x_t + 1_t)",
        "-x_t + x_t",
        "x_t + -x_t",
        "x_t + x_t - x_t - x_t",
    ] {
        let source = format!("s(x_t) {{ [{expression} => 1_t]: 1, [2_t =>]: 2 }}\n");
        let diagnostics = coverage_diagnostics(&source);
        assert_eq!(diagnostics.len(), 1, "{expression}: {diagnostics:?}");
        assert_eq!(diagnostics[0].code, "gap", "{expression}");
        assert!(
            diagnostics[0]
                .notes
                .iter()
                .any(|note| note.contains("`x_t` is finite")),
            "{expression}: {:?}",
            diagnostics[0].notes
        );
        assert!(matches!(
            Model::compile(&source)
                .query("s(inf_t)")
                .unwrap()
                .read(&Coordinate::integer(0), None),
            Reading::Error { .. }
        ));
    }
}

#[test]
fn cancellation_dependencies_join_the_shared_anchor_precondition() {
    let source = "s(x_t, y_t) { [x_t - y_t + y_t => x_t + 1_t]: 1, [x_t + 2_t =>]: 2 }\n";
    let diagnostics = coverage_diagnostics(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].code, "gap");
    let note = diagnostics[0]
        .notes
        .iter()
        .find(|note| note.contains("result holds"))
        .expect("finite preconditions are documented");
    assert!(note.contains("`x_t`"), "{note}");
    assert!(note.contains("`y_t`"), "{note}");
    assert!(note.contains("are finite"), "{note}");

    assert!(matches!(
        Model::compile(source)
            .query("s(0_t, inf_t)")
            .unwrap()
            .read(&Coordinate::integer(0), None),
        Reading::Error { .. }
    ));
}

#[test]
fn partial_anchor_cancellation_keeps_the_precondition() {
    let source = "s(x_t) { [x_t + x_t - x_t => x_t + 1_t]: 1, [x_t + 2_t =>]: 2 }\n";
    let diagnostics = coverage_diagnostics(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].code, "gap");
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.contains("`x_t` is finite")),
        "{:?}",
        diagnostics[0].notes
    );
    assert!(matches!(
        Model::compile(source)
            .query("s(inf_t)")
            .unwrap()
            .read(&Coordinate::integer(0), None),
        Reading::Error { .. }
    ));
}

#[test]
fn canceled_anchor_preconditions_qualify_missing_sink_warnings() {
    let diagnostics = coverage_diagnostics("s(x_t) { [x_t - x_t => 1_t]: 1 }\n");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].code, "missing-sink");
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.contains("`x_t` is finite")),
        "{:?}",
        diagnostics[0].notes
    );
}

#[test]
fn unsupported_anchor_arithmetic_stays_inconclusive() {
    for expression in [
        "x_t * 0_t",
        "x_t / x_t",
        "(x_t - x_t) * 0_t",
        "x_t - x_t + inf_t - inf_t",
        "x_t - x_t + 1 / 0",
    ] {
        let source = format!("s(x_t) {{ [{expression} => 1_t]: 1, [2_t =>]: 2 }}\n");
        let diagnostics = coverage_diagnostics(&source);
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == "coverage-depends"),
            "{expression}: {diagnostics:?}"
        );
        assert!(
            diagnostics
                .iter()
                .all(|diagnostic| !matches!(diagnostic.code, "gap" | "missing-sink")),
            "{expression}: {diagnostics:?}"
        );
    }
}

#[test]
fn input_dependent_endpoint_order_is_reported_as_inconclusive() {
    let diagnostics = coverage_diagnostics("moving(a_t, b_t) { [0_t => a_t]: 1, [b_t =>]: 2 }\n");
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].code, "coverage-depends");
    assert_eq!(
        diagnostics[0].message,
        "coverage of `moving` depends on inputs"
    );
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.contains("a, b"))
    );
}

#[test]
fn literal_undefined_endpoint_is_not_given_a_second_coverage_diagnostic() {
    let (_, diagnostics) = compile("unknown() { [0_t => undefined_t]: 1 }\n");
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].code, "undefined-endpoint");
}

#[test]
fn nested_block_keys_inherit_the_parent_scope_and_are_clipped() {
    let source = "outer() {\n    [4_t => 6_t] : { value: { inner: 2 } },\n}\n";
    let diagnostics = coverage_diagnostics(source);
    let sink_messages: Vec<_> = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.code == "missing-sink")
        .map(|diagnostic| diagnostic.message.as_str())
        .collect();
    assert_eq!(
        sink_messages,
        [
            "`outer` has no value after 6",
            "`outer.value` has no value after 6",
            "`outer.value.inner` has no value after 6",
        ]
    );

    let model = Model::compile(source);
    let value = model
        .query("outer")
        .unwrap()
        .read(&Coordinate::integer(5), None);
    assert!(matches!(
        value,
        Reading::Value {
            value: Value::Block { .. },
            ..
        }
    ));
}

#[test]
fn key_domains_are_checked_after_inheriting_the_enclosing_scope() {
    let source = "s() {\n    [0_t => 3_t] : { key: 1 },\n    [5_t =>] : { other: 2 },\n}\n";
    let diagnostics = coverage_diagnostics(source);
    let messages: Vec<_> = diagnostics
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect();
    assert!(messages.contains(&"`s` has no value between 3 and 5"));
    assert!(messages.contains(&"`s.key` has no value after 3"));
    assert!(!messages.iter().any(|message| message.contains("s.other")));
}

#[test]
fn scalar_call_sites_retain_reader_clipping_without_nested_incompleteness() {
    let source = "inner() { [0_t => 2_t]: 1, [4_t =>]: 2 }\n\
        outer() { [3_t => 5_t]: { value: inner } }\n";
    let diagnostics = coverage_diagnostics(source);
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.code == "gap" && diagnostic.message == "`inner` has no value between 2 and 4"
    }));
    assert!(!diagnostics.iter().any(|diagnostic| {
        diagnostic.code == "coverage-incomplete"
            && diagnostic.message == "nested coverage under `outer.value` was not checked"
    }));

    let model = Model::compile(source);
    let query = model.query("outer").unwrap();
    assert!(matches!(
        query.read(&Coordinate::integer(3), None),
        Reading::Value { value: Value::Block { entries }, .. }
            if matches!(entries.first().map(|entry| &entry.reading), Some(Reading::Gap { .. }))
    ));
    assert!(matches!(
        query.read(&Coordinate::integer(4), None),
        Reading::Value { value: Value::Block { entries }, .. }
            if matches!(entries.first().map(|entry| &entry.reading), Some(Reading::Value { .. }))
    ));
}

#[test]
fn recursive_scalar_stream_shapes_reach_a_fixed_point() {
    let diagnostics = coverage_diagnostics("a() { [0_t =>]: b }\nb() { [0_t =>]: a }\n");
    assert!(
        !diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "coverage-incomplete")
    );
}

#[test]
fn known_block_returning_calls_keep_nested_incompleteness() {
    let diagnostics =
        coverage_diagnostics("inner() { [0_t =>]: { key: 1 } }\nouter() { [0_t =>]: inner }\n");
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.code == "coverage-incomplete"
            && diagnostic.message == "nested coverage under `outer` was not checked"
    }));
}

#[test]
fn whole_line_shortcut_reports_skipped_nested_coverage_for_known_block_calls() {
    let source = "inner() { [0_t => 1_t]: { key: 1 } }\n\
        outer() { [=>]: inner, [0_t => edge_t]: 0 }\n";
    let diagnostics = coverage_diagnostics(source);
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic.code == "coverage-incomplete"
                && diagnostic.message == "nested coverage under `outer` was not checked"
        }),
        "{diagnostics:?}"
    );
}

#[test]
fn input_stream_calls_keep_nested_incompleteness() {
    let diagnostics = coverage_diagnostics("outer(f) { [0_t =>]: { value: f() } }\n");
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.code == "coverage-incomplete"
            && diagnostic.message == "nested coverage under `outer.value` was not checked"
    }));
}

#[test]
fn input_values_can_be_blocks_and_keep_nested_incompleteness() {
    let source = "f(t) { [=>]: t }\n";
    let diagnostics = coverage_diagnostics(source);
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.code == "coverage-incomplete"
            && diagnostic.message == "nested coverage under `f` was not checked"
    }));

    assert!(matches!(
        Model::compile(source)
            .query("f({ x: 1 })")
            .unwrap()
            .read(&Coordinate::integer(0), None),
        Reading::Value {
            value: Value::Block { .. },
            ..
        }
    ));
}

#[test]
fn free_calls_are_known_symbolic_values_not_unknown_block_results() {
    let diagnostics = coverage_diagnostics("outer() { [0_t =>]: { value: definitely_free() } }\n");
    assert!(
        !diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "coverage-incomplete")
    );
}

#[test]
fn mixed_scalar_and_block_values_mark_skipped_nested_analysis() {
    let diagnostics = coverage_diagnostics("mixed() { [0_t => 3_t]: { key: 1 }, [5_t =>]: 2 }\n");
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.code == "coverage-incomplete"
            && diagnostic.message == "nested coverage under `mixed` was not checked"
    }));
}

#[test]
fn large_interval_bodies_have_no_entry_count_cutoff() {
    let mut source = String::from("large() { ");
    for _ in 0..4096 {
        source.push_str("[0_t => 1_t]: 0, ");
    }
    source.push_str("[2_t =>]: 1 }\n");
    let diagnostics = coverage_diagnostics(&source);
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(
        diagnostics[0].message,
        "`large` has no value between 1 and 2"
    );
}

#[test]
fn renders_gap_and_missing_sink_diagnostics_as_documented() {
    let source = concat!(
        "level() {\n",
        "    [0_t => 3_t] : 1,\n",
        "    [5_t =>] : 2,\n",
        "}\n",
        "burn() {\n",
        "    [0_t => 5_t] : 1,\n",
        "}\n"
    );
    let rendered = render_all(
        &coverage_diagnostics(source),
        &Source::new("coverage.isn", source),
    );
    assert!(include_str!("../README.md").contains(&rendered));
    assert_eq!(
        rendered,
        concat!(
            "warning: `level` has no value between 3 and 5\n",
            " --> coverage.isn:2:13\n",
            "  |\n",
            "2 |     [0_t => 3_t] : 1,\n",
            "  |             ^^^ covered up to here\n",
            "3 |     [5_t =>] : 2,\n",
            "  |      --- and from here\n",
            "  |\n",
            "  = note: a read between 3 and 5 has no value\n",
            "  = help: if the gap is deliberate, cover it with `[3_t => 5_t] : undefined`\n",
            "\n",
            "warning: `burn` has no value after 5\n",
            " --> coverage.isn:6:13\n",
            "  |\n",
            "6 |     [0_t => 5_t] : 1,\n",
            "  |             ^^^ the last scope ends here\n",
            "  |\n",
            "  = help: end with a scope that reaches `inf_t`, such as `[5_t =>] : 0`"
        )
    );
}

#[test]
fn renders_input_dependent_coverage_as_inconclusive_info() {
    let source = concat!(
        "moving(a_t, b_t) {\n",
        "    [0_t => a_t] : 1,\n",
        "    [b_t =>] : 2,\n",
        "}\n"
    );
    let rendered = render_all(
        &coverage_diagnostics(source),
        &Source::new("moving.isn", source),
    );
    assert_eq!(
        rendered,
        concat!(
            "info: coverage of `moving` depends on inputs\n",
            " --> moving.isn:2:5\n",
            "  |\n",
            "2 |     [0_t => a_t] : 1,\n",
            "  |     ^^^^^^^^^^^^ no unconditional coverage verdict\n",
            "  |\n",
            "  = note: scope endpoints depend on a, b\n",
            "  = note: no gap or missing-sink warning was inferred for this stream"
        )
    );
    assert!(matches!(
        Model::compile(source)
            .query("moving(3_t, 5_t)")
            .unwrap()
            .read(&Coordinate::integer(4), None),
        Reading::Gap { .. }
    ));
}
