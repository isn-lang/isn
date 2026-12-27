use isn::api::{Coordinate, Model, Reading, Severity};
use isn::desugar::compile;
use isn::diag::{Source, render_all};
use std::io::Write;
use std::process::{Command, Stdio};

fn json_cli(source: &str) -> (std::process::ExitStatus, serde_json::Value) {
    let request = serde_json::json!({ "source": source });
    let mut child = Command::new(env!("CARGO_BIN_EXE_isn"))
        .arg("json")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(request.to_string().as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let response = serde_json::from_slice(&output.stdout).unwrap();
    (output.status, response)
}

#[test]
fn redundant_tags_report_each_actual_tag_span() {
    let source = "x: (7ₜ)ₜ\ns(a _t _t) { [aₜ]: 7, }\npoint() { [0ₜₜ]: 9, }\n";
    let (_, diagnostics) = compile(source);
    assert_eq!(diagnostics.len(), 3, "{diagnostics:?}");
    let mut actual: Vec<_> = diagnostics
        .iter()
        .map(|d| {
            assert_eq!(d.code, "redundant-tag");
            assert_eq!(d.severity, Severity::Warning);
            assert_eq!(d.message, "the second `_t` does nothing");
            let label = &d.labels[0];
            assert!(label.primary);
            assert_eq!(label.text, "already on the axis");
            assert!(matches!(
                &source[label.span.start..label.span.end],
                "_t" | "ₜ"
            ));
            assert_eq!(d.notes, ["help: remove this `_t`"]);
            assert_eq!(d.fixes.len(), 1);
            assert_eq!(d.fixes[0].span, label.span);
            assert_eq!(d.fixes[0].replacement, "");
            label.span.start
        })
        .collect();
    actual.sort_unstable();
    let mut expected = [
        source.find("(7ₜ)ₜ").unwrap() + "(7ₜ)".len(),
        source.find("a _t _t").unwrap() + "a _t ".len(),
        source.find("0ₜₜ").unwrap() + "0ₜ".len(),
    ];
    expected.sort_unstable();
    assert_eq!(actual, expected);
}

#[test]
fn nested_parentheses_ascii_unicode_and_multiple_tags_are_handled() {
    let source = "value: (((3_t))) _t _t _t\n";
    let (_, diagnostics) = compile(source);
    assert_eq!(diagnostics.len(), 3, "{diagnostics:?}");
    let starts: Vec<_> = diagnostics.iter().map(|d| d.labels[0].span.start).collect();
    assert_eq!(
        starts,
        [
            source.find("_t)))").unwrap() + 6,
            source.find("_t _t _t").unwrap() + 3,
            source.find("_t _t _t").unwrap() + 6,
        ]
    );
}

#[test]
fn multiline_parenthesized_tags_are_reported_at_the_redundant_token() {
    let source = "value: (\n    (3_t)\n)_t\n";
    let (_, diagnostics) = compile(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let span = diagnostics[0].labels[0].span;
    assert_eq!(&source[span.start..span.end], "_t");
    assert_eq!(diagnostics[0].code, "redundant-tag");
}

#[test]
fn unrelated_tags_and_existing_tagged_definition_errors_are_unchanged() {
    let source = "plain: (7_t)\nseparate: 1_t + 2ₜ\ncall: f(7_t)_t\n";
    assert!(compile(source).1.is_empty());

    let (_, diagnostics) = compile("x_t_t: 1\n");
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].code, "tagged-definition");
    assert_eq!(diagnostics[0].severity, Severity::Error);
}

#[test]
fn redundant_parameter_tag_preserves_anchor_and_reading() {
    let (program, diagnostics) = compile("s(aₜₜ) { [aₜ]: 7, }\n");
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].code, "redundant-tag");
    assert!(program.stream("s").unwrap().params[0].anchor);

    let read_value = |source: &str| {
        let model = Model::compile(source);
        assert!(
            model
                .diagnostics()
                .iter()
                .all(|d| d.severity == Severity::Warning)
        );
        match model
            .query("x")
            .unwrap()
            .read(&Coordinate::integer(0), None)
        {
            Reading::Value { value, .. } => value,
            other => panic!("expected a value, got {other:?}"),
        }
    };
    assert_eq!(read_value("x: (7ₜ)\n"), read_value("x: (7ₜ)ₜ\n"));
}

#[test]
fn documented_nested_call_example_has_local_help_and_fix() {
    let source = "mode() {\n    [=>] : mode(alt(t)_t_t),\n}\n";
    let (_, diagnostics) = compile(source);
    let redundant_tag: Vec<_> = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.code == "redundant-tag")
        .cloned()
        .collect();
    assert_eq!(redundant_tag.len(), 1);
    assert_eq!(redundant_tag[0].notes, ["help: remove this `_t`"]);
    assert_eq!(
        render_all(&redundant_tag, &Source::new("mode.isn", source)),
        r#"warning: the second `_t` does nothing
 --> mode.isn:2:25
  |
2 |     [=>] : mode(alt(t)_t_t),
  |                         ^^ already on the axis
  |
  = help: remove this `_t`"#
    );
    let fix = &redundant_tag[0].fixes[0];
    assert_eq!(&source[fix.span.start..fix.span.end], "_t");
    assert_eq!(fix.replacement, "");

    let mut fixed = source.to_string();
    fixed.replace_range(fix.span.start..fix.span.end, &fix.replacement);
    assert!(
        compile(&fixed)
            .1
            .iter()
            .all(|diagnostic| diagnostic.code != "redundant-tag")
    );
}

#[test]
fn a_long_tag_chain_keeps_help_and_fix_output_linear() {
    const TAGS: usize = 2048;
    let source = format!("value: 1{}\n", "_t".repeat(TAGS));
    let (_, diagnostics) = compile(&source);
    assert_eq!(diagnostics.len(), TAGS - 1);
    assert!(diagnostics.iter().all(|d| {
        d.notes == ["help: remove this `_t`"]
            && d.fixes.len() == 1
            && d.fixes[0].replacement.is_empty()
            && d.fixes[0].span.end - d.fixes[0].span.start == 2
    }));
    let output_bytes: usize = diagnostics
        .iter()
        .map(|d| d.notes.iter().map(String::len).sum::<usize>())
        .sum();
    assert_eq!(
        output_bytes,
        diagnostics.len() * "help: remove this `_t`".len()
    );

    let (status, response) = json_cli(&source);
    assert_eq!(status.code(), Some(0));
    let json_diagnostics = response["diagnostics"].as_array().unwrap();
    assert_eq!(json_diagnostics.len(), TAGS - 1);
    let json_help_bytes: usize = json_diagnostics
        .iter()
        .map(|d| {
            assert_eq!(d["code"], "redundant-tag");
            assert_eq!(d["severity"], "warning");
            assert_eq!(d["fixes"].as_array().unwrap().len(), 1);
            assert_eq!(d["fixes"][0]["replacement"], "");
            d["notes"][0].as_str().unwrap().len()
        })
        .sum();
    assert_eq!(json_help_bytes, (TAGS - 1) * "help: remove this `_t`".len());
}

#[test]
fn check_cli_prints_redundant_tag_warning_without_failing() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixture = root
        .join("tests")
        .join("fixtures")
        .join("redundant_tags.isn");
    let output = Command::new(env!("CARGO_BIN_EXE_isn"))
        .arg("check")
        .arg(fixture)
        .current_dir(root)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        stdout
            .matches("warning: the second `_t` does nothing")
            .count(),
        1
    );
    assert!(stdout.contains("^^ already on the axis"));
    assert!(stdout.contains("help: remove this `_t`"));
}
