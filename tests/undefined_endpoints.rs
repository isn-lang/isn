use isn::api::{Request, Severity, respond};
use isn::desugar::compile;
use serde_json::json;

#[test]
fn each_literal_span_endpoint_has_its_own_exact_source_span() {
    let source = "s() {\n\
        [undefinedₜ => 5_t]: 1,\n\
        [0_t => undefined_t]: 2,\n\
        [(undefined) => ((undefinedₜ))]: 3,\n\
        [undefined_t =>]: 4,\n\
        [=> undefinedₜ]: 5,\n\
    }\n";
    let (_, diagnostics) = compile(source);
    let expected = ["undefinedₜ", "undefined_t", "(undefined)", "((undefinedₜ))", "undefined_t", "undefinedₜ"];
    assert_eq!(diagnostics.len(), expected.len(), "{diagnostics:?}");
    let mut previous_end = 0;
    for (diagnostic, text) in diagnostics.iter().zip(expected) {
        assert_eq!(diagnostic.code, "undefined-endpoint");
        assert_eq!(diagnostic.severity, Severity::Warning);
        assert_eq!(diagnostic.message, "`undefined` as an endpoint makes coverage unknown");
        assert_eq!(diagnostic.labels.len(), 1);
        let label = &diagnostic.labels[0];
        let start = previous_end + source[previous_end..].find(text).unwrap();
        assert_eq!(label.span.start, start);
        assert_eq!(label.span.end, start + text.len());
        assert!(label.primary);
        assert!(diagnostic.fixes.is_empty());
        previous_end = label.span.end;
    }
}

#[test]
fn catcher_computed_endpoints_do_not_get_gap_or_sink_verdicts() {
    let source = "missing: undefined\n\
        s() {\n\
            [undefinedₜ]: undefined,\n\
            [((undefined_t))]: 1,\n\
            [missing_t => 5_t]: undefined,\n\
            [(undefined + 1)_t => 5_t]: 1,\n\
            [0_t => (missing + 1)_t]: 2,\n\
            [=>]: { value: undefined },\n\
        }\n";
    let (_, diagnostics) = compile(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].code, "coverage-depends");
    assert_eq!(diagnostics[0].severity, Severity::Info);
}

#[test]
fn malformed_source_does_not_get_an_endpoint_warning() {
    for source in ["s() { [undefined_t =>]: 1", "s() { [undefined_t =>]: 2v }\n"] {
        let (_, diagnostics) = compile(source);
        assert!(diagnostics.iter().any(|d| d.severity == Severity::Error));
        assert!(!diagnostics.iter().any(|d| d.code == "undefined-endpoint"));
    }
}

#[test]
fn json_warning_keeps_the_unknown_reading_and_unicode_span() {
    let response = respond(&Request {
        source: "s() {\n [undefinedₜ => 5ₜ]: 1,\n}\n".into(),
        query: Some("s".into()),
        at: Some("3".into()),
        ..Request::default()
    });
    let response = serde_json::to_value(response).unwrap();
    assert_eq!(response["diagnostics"], json!([{
        "severity": "warning",
        "code": "undefined-endpoint",
        "message": "`undefined` as an endpoint makes coverage unknown",
        "labels": [{
            "span": {"in": "source", "start": 8, "end": 20, "line": 2, "col": 3, "end_line": 2, "end_col": 13},
            "text": "this endpoint makes coverage unknown",
            "primary": true
        }],
        "notes": [
            "help: omit the bound if the span is unbounded in this direction",
            "help: if the bound is real but unknown, use a free name",
            "help: if nothing belongs here, leave a gap or declare `: undefined`"
        ]
    }]));
    assert_eq!(response["reading"]["kind"], "unknown");
    assert_eq!(response["display"], "undefined (unknown coverage)");
}

#[test]
fn lowering_errors_in_each_endpoint_suppress_the_warning_without_duplicates() {
    for (expression, code, highlighted) in [
        ("{ [0_t =>]: 1 }", "scoped-entry-in-block", "[0_t =>]: 1"),
        ("(1 => 2)", "arrow-in-value", "1 => 2"),
    ] {
        for scope in [
            format!("{expression} => 5_t"),
            format!("0_t => {expression}"),
            expression.to_string(),
        ] {
            let source = format!("s() {{ [{scope}]: 0, [undefined_t =>]: 1 }}\n");
            let (_, diagnostics) = compile(&source);
            assert_eq!(diagnostics.len(), 1, "{source}: {diagnostics:?}");
            let diagnostic = &diagnostics[0];
            assert_eq!(diagnostic.severity, Severity::Error);
            assert_eq!(diagnostic.code, code);
            let span = diagnostic.labels[0].span;
            assert_eq!(&source[span.start..span.end], highlighted);
        }
    }
}

#[test]
fn both_distinct_range_endpoint_errors_are_reported() {
    let source = "s() { [{ [0_t =>]: 1 } => (1 => 2)]: 0, [undefined_t =>]: 1 }\n";
    let (_, diagnostics) = compile(source);
    assert_eq!(
        diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(),
        ["scoped-entry-in-block", "arrow-in-value"]
    );
}

#[test]
fn valid_point_and_catcher_still_read_as_before() {
    let source = "s() { [(1_t + 1_t)]: 9, [undefined_t]: 7 }\n";
    for (query, at, expected) in [("s", "2", "9"), ("s(undefined_t)", "0", "7")] {
        let response = respond(&Request {
            source: source.into(),
            query: Some(query.into()),
            at: Some(at.into()),
            ..Request::default()
        });
        assert!(response.diagnostics.is_empty(), "{:?}", response.diagnostics);
        assert_eq!(response.display.as_deref(), Some(expected));
    }
}
