//! Complete qualification modules through the ordinary source driver.
mod common;
use common::{Scratch, expect_code, success};
use std::process::Output;

const TARGET: [&str; 5] = [
    "--llvm-preview",
    "--target-triple",
    "aarch64-apple-darwin",
    "--data-layout",
    "e-m:o-i64:64-n32:64-S128",
];
const TABLE: &str = "pub indexed finite A { x; y; }
indexed table swap(A) -> A { (y) => x; (x) => y; }
pub fn pick(a: A<>) -> A<> { finite::lookup::<swap>(a) }";
const ASSEMBLED: &str = "fn keep(x: Bool) -> Bool { false }
contribution prefer : keep {
    fn keep(x: Bool) requires (HasEq) -> Bool { x }
}
assemble keep { apply prefer; }
fn main() -> Int { if keep(false) { 314 } else { 9 } }";

const ORDERED_CALLS: &str = include_str!("../llvm/fixtures/OrderedCalls.vast");

fn preview(s: &Scratch, source: &str) -> Output {
    s.write_package("app", source, "");
    s.command("check", "app/Vastitas.toml")
        .args(TARGET)
        .output()
        .unwrap()
}

#[test]
fn output_calls_borrow_the_once_computed_values_in_statement_order() {
    let s = Scratch::empty("LLVM output");
    let r = preview(
        &s,
        "fn main() -> Int { let x = show!(20 + 22); println!(x); x }",
    );
    success(&r);
    assert!(r.stderr.is_empty());
    let ir = String::from_utf8(r.stdout).unwrap();
    let calls: Vec<_> = ir
        .lines()
        .filter(|line| line.contains("call void @vastitas_print_v1"))
        .collect();
    assert_eq!(calls.len(), 2);
    assert!(calls[0].contains("ptr @show1, i64 7, i32 0, ptr %b1v0"));
    assert!(calls[1].contains("ptr null, i64 0, i32 0, ptr %b2v0"));
    assert_eq!(
        ir.matches("call ptr @vastitas_int_add_v1").count(),
        1,
        "{ir}"
    );
}

#[test]
fn proof_input_pairs_the_complete_revision_with_the_same_llvm_publication() {
    let s = Scratch::empty("LLVM proof input");
    let source = include_str!("../llvm/fixtures/ComparisonMethod.vast");
    for body in [source.to_owned(), source.replace("apply ordered;", "")] {
        let assembly = preview(&s, &body);
        success(&assembly);
        let check = || s.command("check", "app/Vastitas.toml");
        let receipt = check().arg("--print-function-revision").output().unwrap();
        success(&receipt);
        let capture = check()
            .arg("--llvm-proof-input")
            .args(&TARGET[1..])
            .output()
            .unwrap();
        success(&capture);
        let bundle: serde_json::Value = serde_json::from_slice(&capture.stdout).unwrap();
        let revision: serde_json::Value = serde_json::from_slice(&receipt.stdout).unwrap();
        assert_eq!(bundle["revision"], revision);
        assert_eq!(
            bundle["llvm"]["ir"].as_str().unwrap().as_bytes(),
            assembly.stdout
        );
        assert_eq!(bundle["llvm"]["kind"], "program");
        assert_eq!(bundle["llvm"]["runtime"], serde_json::json!(["exact"]));
        assert_eq!(bundle["llvm"]["loops"], false);
        assert_eq!(bundle["llvm"]["official_kernel_checked"], false);
    }
    for conflicting in [
        vec!["--llvm-preview"],
        vec!["--expect-function-revision", "missing.json"],
        vec!["--print-function-revision"],
        vec!["--llvm-proof-input"],
    ] {
        let rejected = s
            .command("check", "app/Vastitas.toml")
            .arg("--llvm-proof-input")
            .args(&TARGET[1..])
            .args(conflicting)
            .output()
            .unwrap();
        expect_code(&rejected, "E_USAGE");
        assert!(rejected.stdout.is_empty());
    }
}

const LITERAL_COMPARISON: &str = include_str!("../llvm/fixtures/LiteralComparison.vast");
const BOXED_PAIRS: &str = include_str!("../llvm/fixtures/BoxedPairs.vast");

/// The text of a module whose entry returns the literal `value`.
fn literal_program(value: &str, status: u8) -> String {
    format!(
        "; flow -> Status
define internal i32 @vq_f0() {{
; block ()
b0:
  %b0v0 = sub i32 {status}, 0 ; status {value}
  ret i32 %b0v0
}}
define i32 @main() {{
entry:
  %status = call i32 @vq_f0()
  ret i32 %status
}}
"
    )
}

fn assembled_selectors(parent: &str, child: &str) -> String {
    format!(
        "abstract type {parent};
abstract type {child} <: {parent};
subtype Bool <: {child};
fn pick(x) domain((Bool));
contribution methods : pick {{
    fn pick(x: Cold) -> Bool {{ false }}
    fn pick(x: Warm) -> Bool {{ true }}
}}
assemble pick {{ apply methods; }}
fn main() -> Int {{ if pick(false) {{ 42 }} else {{ 7 }} }}"
    )
}

#[test]
fn assembled_selector_hierarchy_binds_the_winner_on_every_kernel_route() {
    let s = Scratch::empty("physical selector revision");
    let compile = |parent, child| {
        let output = preview(&s, &assembled_selectors(parent, child));
        success(&output);
        let raw = s.captured("app/Vastitas.toml", common::CURRENT_PROTOCOL);
        let revision = common::kernel(&raw, "function-revision");
        let text = String::from_utf8(output.stdout).unwrap();
        (raw, revision["function_revision"].clone(), text)
    };
    let (warm, revision, warm_ir) = compile("Cold", "Warm");
    let (mut cold, other, cold_ir) = compile("Warm", "Cold");
    let call = "/pure/dispatch_calls/0";
    let a = revision.pointer(call).unwrap();
    let b = other.pointer(call).unwrap();
    assert_eq!(a["id"], b["id"]);
    assert_eq!(a["key"], b["key"]);
    assert_ne!(a["method"], b["method"]);
    for (ir, value) in [(&warm_ir, 1), (&cold_ir, 0)] {
        assert!(ir.contains(&format!(
            "define internal i32 @vq_f0(i32 %b0v0) {{\n; block (Bool)\nb0:\n  %b0v1 = or i32 0, {value}\n  ret i32 %b0v1\n}}"
        )));
        assert_eq!(ir.matches("call i32 @vq_f").count(), 2);
        assert!(ir.contains("call i32 @vq_f0(i32 %b0v0)"));
    }
    cold["expected_function_revision"] = revision;
    common::assert_wire_rejected(&common::kernel(&cold, "check"), "E_FUNCTION_REVISION");
    cold.as_object_mut()
        .unwrap()
        .remove("expected_function_revision");
    // Both decoded hierarchies are lawful. Only the original .vast bytes
    // determine which of the two contributed definitions is more specific.
    cold["root_source"] = warm["root_source"].clone();
    for args in [
        &["check"][..],
        &["check-entry"],
        &["function-revision"],
        &["llvm-check", TARGET[2], TARGET[4]],
        &["llvm-build", TARGET[2], TARGET[4]],
    ] {
        let response = common::kernel_with_args(&cold, args);
        common::assert_wire_rejected(&response, "E_HIERARCHY_SOURCE");
        assert!(response.get("llvm").is_none());
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn assembled_selector_order_drives_both_native_exit_edges() {
    let s = Scratch::empty("native selector order");
    for (parent, child, status) in [("Cold", "Warm", 42), ("Warm", "Cold", 7)] {
        s.write_package("app", &assembled_selectors(parent, child), "");
        for (name, flags) in [("lean", &[][..]), ("llvm", &["--llvm-preview"][..])] {
            let build = s
                .command("build", "app/Vastitas.toml")
                .args(flags)
                .args(["-o", name])
                .output()
                .unwrap();
            success(&build);
            assert_eq!(
                std::process::Command::new(s.0.join(name))
                    .status()
                    .unwrap()
                    .code(),
                Some(status)
            );
        }
    }
}

#[test]
fn boolean_comparison_replays_the_selected_truth_table_and_checks_the_other_method() {
    let s = Scratch::empty("boxed Boolean comparison");
    let source = include_str!("../llvm/fixtures/BoolComparison.vast");
    let selected = preview(&s, source);
    success(&selected);
    let text = std::str::from_utf8(&selected.stdout).unwrap();
    for predicate in ["eq", "ne"] {
        let operation = format!(
            "%cmp0_2 = icmp {predicate} i32 %b0v0, %b0v1\n  %b0v2 = zext i1 %cmp0_2 to i32"
        );
        assert_eq!(text.matches(&operation).count(), 1);
    }
    let revision = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    s.write(
        "selected.json",
        std::str::from_utf8(&revision.stdout).unwrap(),
    );

    let fallback = preview(&s, &source.replace("apply equality;", ""));
    success(&fallback);
    assert_ne!(selected.stdout, fallback.stdout);
    let stale = s
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .args(["--expect-function-revision", "selected.json"])
        .output()
        .unwrap();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());

    for invalid in [
        source.replace("left != right", "left < right"),
        source.replace("left == right", "left >= right"),
    ] {
        let rejected = preview(&s, &invalid);
        expect_code(&rejected, "E_OPERATOR");
        assert!(rejected.stdout.is_empty());
    }
}

#[test]
fn repeated_assembled_calls_retain_both_occurrences_in_the_revision_and_llvm() {
    let s = Scratch::empty("repeated assembled comparison");
    let original = include_str!("../llvm/fixtures/ComparisonMethod.vast");
    let repeated = original.replace("{ 42 }", "{ if before(right, left) { 9 } else { 42 } }");
    let result = preview(&s, &repeated);
    success(&result);
    let text = String::from_utf8(result.stdout).unwrap();
    let bodies: Vec<_> = text
        .split("define internal ")
        .filter_map(|section| section.split_once("\n}").map(|(body, _)| body))
        .filter(|body| body.contains("call i32 @vq_f"))
        .collect();
    assert_eq!(bodies.len(), 1);
    let calls: Vec<_> = bodies[0]
        .lines()
        .filter_map(|line| line.split_once("call i32 @vq_f"))
        .map(|(dst, call)| (dst.trim(), call.split_once('(').unwrap().0))
        .collect();
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0].1, calls[1].1);
    assert_ne!(calls[0].0, calls[1].0);

    let receipt = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&receipt);
    let revision: serde_json::Value = serde_json::from_slice(&receipt.stdout).unwrap();
    let records = revision["pure"]["dispatch_calls"].as_array().unwrap();
    assert_eq!(records.len(), 2);
    let family = revision["families"]
        .as_array()
        .unwrap()
        .iter()
        .find(|family| family["id"]["name"] == "before")
        .unwrap();
    let selected = &family["dispatch"][0]["selected"];
    assert_eq!(selected["origin"]["contribution"]["name"], "ordered");
    for record in records {
        assert_eq!(record["method"], selected["ordinal"]);
        assert_eq!(record["id"], records[0]["id"]);
    }
    s.write("twice.json", std::str::from_utf8(&receipt.stdout).unwrap());
    s.write_package("app", original, "");
    let once = s
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .args(["--expect-function-revision", "twice.json"])
        .output()
        .unwrap();
    expect_code(&once, "E_FUNCTION_REVISION");
    assert!(once.stdout.is_empty());
}

#[test]
fn literal_comparisons_bind_both_assembled_bodies_to_the_revision() {
    let s = Scratch::empty("exact literal comparison");
    let original = preview(&s, LITERAL_COMPARISON);
    success(&original);
    let receipt = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&receipt);
    std::fs::write(s.0.join("receipt.json"), receipt.stdout).unwrap();
    let replay = || {
        s.command("check", "app/Vastitas.toml")
            .args(TARGET)
            .args(["--expect-function-revision", "receipt.json"])
            .output()
            .unwrap()
    };
    let matched = replay();
    success(&matched);
    assert_eq!(matched.stdout, original.stdout);

    // Editing either method preserves its Boolean answer and all LLVM bytes.
    // Each original integer is still part of the checked program's revision.
    for (old, new) in [("0 == 256", "0 == 512"), ("!= -1", "!= -257")] {
        let edited = preview(&s, &LITERAL_COMPARISON.replace(old, new));
        success(&edited);
        assert_eq!(edited.stdout, original.stdout);
        let stale = replay();
        expect_code(&stale, "E_FUNCTION_REVISION");
        assert!(stale.stdout.is_empty());
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn literal_comparisons_use_full_integers_in_the_native_selected_method() {
    for (op, status) in [("!=", 42), ("==", 7)] {
        check_native_status(&LITERAL_COMPARISON.replace("!=", op), status);
    }
}

#[cfg(feature = "llvm-native")]
fn check_native_status(source: &str, status: i32) {
    let s = Scratch::empty("assembled native comparison");
    s.write_package("app", source, "");
    for (name, flags) in [("lean", &[][..]), ("llvm", &["--llvm-preview"][..])] {
        let build = s
            .command("build", "app/Vastitas.toml")
            .args(flags)
            .args(["-o", name])
            .output()
            .unwrap();
        success(&build);
        assert_eq!(
            std::process::Command::new(s.0.join(name))
                .status()
                .unwrap()
                .code(),
            Some(status)
        );
    }
}

#[test]
fn executable_actions_return_one_artifact_for_the_same_wire_and_target() {
    let project = Scratch::empty("shared executable artifact");
    for (source, kind) in [
        (include_str!("../llvm/fixtures/ExitStatus.vast"), "program"),
        (ASSEMBLED, "program"),
        ("resource fn main() -> Int { value { -1 } }", "program"),
    ] {
        project.write_package("app", source, "");
        let wire = project.captured("app/Vastitas.toml", common::CURRENT_PROTOCOL);
        for (triple, layout) in [
            (TARGET[2], TARGET[4]),
            ("x86_64-unknown-linux-gnu", "e-m:e-i64:64-n8:16:32:64-S128"),
        ] {
            let checked = common::kernel_with_args(&wire, &["llvm-check", triple, layout]);
            let built = common::kernel_with_args(&wire, &["llvm-build", triple, layout]);
            assert_eq!(checked["ok"], true, "{checked}");
            assert_eq!(checked["llvm"]["kind"], kind);
            assert_eq!(checked["llvm"]["triple"], triple);
            assert_eq!(checked["llvm"]["layout"], layout);
            assert_eq!(checked, built);
            let proof = common::kernel_with_args(&wire, &["llvm-proof-input", triple, layout]);
            assert_eq!(proof["ok"], true, "{proof}");
            assert_eq!(proof["llvm"], checked["llvm"]);
            let fields = proof["function_revision"].as_object().unwrap();
            assert!(fields.contains_key("schema") && !fields.contains_key("input"));
        }
        let mut stale = wire;
        stale["expected_function_revision"] = serde_json::json!({});
        let check = common::kernel_with_args(&stale, &["llvm-check", TARGET[2], TARGET[4]]);
        let build = common::kernel_with_args(&stale, &["llvm-build", TARGET[2], TARGET[4]]);
        common::assert_wire_rejected(&check, "E_FUNCTION_REVISION");
        assert!(check.get("llvm").is_none());
        assert_eq!(check, build);
        let proof = common::kernel_with_args(&stale, &["llvm-proof-input", TARGET[2], TARGET[4]]);
        common::assert_wire_rejected(&proof, "E_ARGUMENT");
        assert!(proof.get("llvm").is_none() && proof.get("function_revision").is_none());
    }
}

#[test]
fn only_a_root_main_selects_a_program() {
    let project = Scratch::empty("library entry scope");
    project.write_package("lib", "pub fn main() -> Int { 19 }", "");
    for (source, dependencies) in [
        (TABLE.to_string(), ""),
        (
            format!("{TABLE}\nmod inner {{ pub fn main() -> Int {{ 7 }} }}"),
            "",
        ),
        (TABLE.to_string(), "lib={path='../lib'}"),
    ] {
        project.write_package("app", &source, dependencies);
        let wire = project.captured("app/Vastitas.toml", common::CURRENT_PROTOCOL);
        let check = common::kernel_with_args(&wire, &["llvm-check", TARGET[2], TARGET[4]]);
        // A library contains every function of the root package and those that
        // they call. It has no process entry.
        assert_eq!(check["llvm"]["kind"], "library", "{check}");
        let text = check["llvm"]["ir"].as_str().unwrap();
        assert!(!text.contains("@main("), "{text}");
        assert_eq!(
            text.matches("define ").count(),
            1 + usize::from(source != TABLE),
            "{text}"
        );
        assert_eq!(text.matches("; public pick\ndefine i32 @vq_f").count(), 1);
        let build = common::kernel_with_args(&wire, &["llvm-build", TARGET[2], TARGET[4]]);
        common::assert_wire_rejected(&build, "E_MAIN");
        assert!(build.get("llvm").is_none());
    }
}

#[test]
fn exact_exit_status_and_library_bytes_come_from_checked_public_core() {
    let s = Scratch::empty("LLVM check");
    for (literal, status) in [
        ("0", 0),
        ("42", 42),
        ("256", 0),
        ("-257", 255),
        ("340282366920938463463374607431768211498", 42),
    ] {
        let out = preview(&s, &format!("fn main() -> Int {{ {literal} }}"));
        success(&out);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(text.starts_with("target triple = "), "{text}");
        assert!(
            text.ends_with(&format!("\n\n{}", literal_program(literal, status))),
            "{text}"
        );
        assert_eq!(text.matches("define ").count(), 2);
        assert!(!text.contains("declare "), "{text}");
    }
    let a = preview(&s, TABLE);
    success(&a);
    let leaf = String::from_utf8(a.stdout).unwrap();
    assert!(leaf.contains(
        "; table 2\n@vq_t0 = private unnamed_addr constant [3 x i32] [i32 1, i32 0, i32 4294967295]\n"
    ));
    let b = preview(
        &s,
        &format!("{TABLE}\npub fn forward(a: A<>) -> A<> {{ pick(a) }}"),
    );
    success(&b);
    let linked = String::from_utf8(b.stdout).unwrap();
    assert!(linked.starts_with(&leaf));
    assert!(linked.ends_with(
        "; public forward\ndefine i32 @vq_f1(i32 %b0v0) {\n; block (Finite)\nb0:\n  \
         %b0v1 = call i32 @vq_f0(i32 %b0v0)\n  ret i32 %b0v1\n}\n"
    ));
}

#[test]
fn binary_lookup_preserves_nominal_axes_and_composition_order() {
    let s = Scratch::empty("binary LLVM lookup");
    let group = include_str!("../llvm/fixtures/S3Composition.vast");
    let layout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32";
    let emit = |source: &str, layout: &str| {
        s.write_package("app", source, "");
        s.command("check", "app/Vastitas.toml")
            .args(&TARGET[..4])
            .arg(layout)
            .output()
            .unwrap()
    };
    let output = emit(group, layout);
    success(&output);
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("; public composeArrow\ndefine i32 @vq_f0(i32 %b0v0, i32 %b0v1)"));
    // (1,2) and (2,1) have different products in S3. The last cell is the
    // ordinal of every pair outside the table.
    let cells = text
        .split_once("; table 6 6\n@vq_t0 = private unnamed_addr constant [37 x i32] [")
        .unwrap()
        .1
        .split_once("]\n")
        .unwrap()
        .0
        .split(", ")
        .collect::<Vec<_>>();
    assert_eq!(cells.len(), 37);
    assert_eq!(cells[8], "i32 4");
    assert_eq!(cells[13], "i32 3");
    assert_eq!(cells[36], "i32 4294967295");
    let row = |text: &str| -> Vec<String> {
        text.lines()
            .filter_map(|l| l.split_once("_2_"))
            .filter_map(|(_, l)| l.split_once("icmp ult i32 "))
            .map(|(_, l)| l.to_owned())
            .collect()
    };
    assert_eq!(row(&text), ["%b0v0, 6", "%b0v1, 6"]);
    let swapped = group.replace(">(g, f)", ">(f, g)");
    let reversed = emit(&swapped, layout);
    success(&reversed);
    assert_eq!(
        row(&String::from_utf8(reversed.stdout).unwrap()),
        ["%b0v1, 6", "%b0v0, 6"]
    );
    let rectangular = "indexed finite A { a; b; }
indexed finite B { x; y; z; }
indexed table t(A,B) -> A {
    (a,x) => b; (b,x) => a; (a,y) => a; (b,y) => b; (a,z) => a; (b,z) => a;
}
pub fn pick(i: A<>, j: B<>) -> A<> { finite::lookup::<t>(i,j) }";
    let output = emit(rectangular, layout);
    success(&output);
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(row(&text), ["%b0v0, 2", "%b0v1, 3"]);
    assert!(text.contains(" = mul i32 %b0v0, 3\n"));
    let empty = "indexed finite A {} indexed finite B { x; }
indexed table t(B,A) -> B {} pub fn pick(i: B<>, j: A<>) -> B<> { finite::lookup::<t>(i,j) }";
    let output = emit(empty, layout);
    success(&output);
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(row(&text), ["%b0v0, 1", "%b0v1, 0"]);
    assert!(text.contains(
        "; table 1 0\n@vq_t0 = private unnamed_addr constant [1 x i32] [i32 4294967295]\n"
    ));
    // A pointer index of 8 bits cannot address the rows, so this target gets a
    // module that reads the table without a pointer.
    for (source, rows) in [(group, 36), (rectangular, 6), (empty, 0)] {
        let output = emit(source, "e-p:32:32:32:8");
        success(&output);
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.contains("  switch i32 %row, label %miss ["), "{text}");
        assert!(!text.contains("getelementptr"), "{text}");
        assert_eq!(text.matches(", label %r").count(), rows, "{text}");
        let wide = emit(source, "e-p:32:32:32:32");
        success(&wide);
        let wide = String::from_utf8(wide.stdout).unwrap();
        assert!(wide.contains("getelementptr") && !wide.contains("switch"));
    }
}

/// The limit on the blocks of one function holds for a program with storage and
/// for one without it, and it is above the statements of one function.
#[test]
fn many_branches_and_many_values_stay_within_the_limits() {
    let s = Scratch::empty("LLVM growth");
    let conditions = |n: usize| -> String {
        let steps: String = (1..=n)
            .map(|i| format!("    let x{i} = if b {{ x{} }} else {{ a }};\n", i - 1))
            .collect();
        format!(
            "fn f(a: Int, b: Bool) -> Int {{\n    let x0 = 1;\n{steps}    x{n}\n}}\n\
             fn main() -> Int {{ f(3, true) }}"
        )
    };
    for n in [100, 1400] {
        let output = preview(&s, &conditions(n));
        success(&output);
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.matches("  br i1 ").count() >= n);
    }
    // One value and the calls of the storage runtime. The emission takes
    // time in proportion to the size of the program.
    let values = |n: usize| -> String {
        let steps: String = (0..n)
            .map(|i| format!("    let v{i}: Int = value {{ {i} + {i} }};\n"))
            .collect();
        format!(
            "resource fn main() -> Int {{\n{steps}    allocate x: F64<RR>[1];\n    drop(x);\n    value {{ 0 }}\n}}"
        )
    };
    // Work that grows with the square of the values takes half a minute here.
    let start = std::time::Instant::now();
    success(&preview(&s, &values(400)));
    assert!(start.elapsed().as_secs() < 10, "{:?}", start.elapsed());
}

#[test]
fn closed_exact_operators_retain_method_keys_and_unbounded_values() {
    let s = Scratch::empty("LLVM canonical arithmetic");
    let big = "340282366920938463463374607431768211457";
    for (expression, value, status) in [
        ("int(2 - 9)", "0", 0),
        ("int(4 * 70)", "280", 24),
        ("let n: Nat = 7; let d: Nat = 2; int(n / d)", "3", 3),
        ("let n: Nat = 7; let d: Int = -3; n / d", "-2", 254),
        ("let n: Nat = 3; -7 / n", "-3", 253),
        ("let n: Nat = 0; -7 / n", "0", 0),
        ("-7 / 0", "0", 0),
        ("std::operator::neg(-17)", "17", 17),
        (
            &format!("({big} * {big}) - ({big} + 1)"),
            "115792089237316195423570985008687907853610267032561502502920958615344897851391",
            255,
        ),
    ] {
        let output = preview(&s, &format!("fn main() -> Int {{ {expression} }}"));
        success(&output);
        assert!(
            String::from_utf8(output.stdout)
                .unwrap()
                .ends_with(&literal_program(value, status)),
            "{expression}"
        );
    }

    let mut results = Vec::new();
    for expression in [
        "n / d + 12",
        "std::operator::add(std::operator::div(n, d), 12)",
    ] {
        let output = preview(
            &s,
            &format!("fn main() -> Int {{ let n: Nat = 7; let d = -3; {expression} }}"),
        );
        success(&output);
        let receipt = s
            .command("check", "app/Vastitas.toml")
            .arg("--print-function-revision")
            .output()
            .unwrap();
        success(&receipt);
        let mut revision: serde_json::Value = serde_json::from_slice(&receipt.stdout).unwrap();
        let sites = revision["pure"]["operator_sites"].as_array().unwrap();
        let divide = sites.iter().find(|s| s["id"]["name"] == "div").unwrap();
        assert_eq!(
            divide["id"]["package"]["source"],
            "vastitas:compat:operators"
        );
        assert_eq!(divide["key"], serde_json::json!(["Nat", "Int"]));
        results.push((output.stdout, sites.clone()));
        revision["pure"]["operator_sites"][0]["key"] = serde_json::json!(["Bool"]);
        std::fs::write(
            s.0.join("forged.json"),
            serde_json::to_vec(&revision).unwrap(),
        )
        .unwrap();
        let forged = s
            .command("check", "app/Vastitas.toml")
            .args(TARGET)
            .args(["--expect-function-revision", "forged.json"])
            .output()
            .unwrap();
        expect_code(&forged, "E_FUNCTION_REVISION");
        assert!(forged.stdout.is_empty());
    }
    assert_eq!(results[0], results[1]);
}

#[test]
fn boxed_integer_exports_bind_their_argument_order_and_full_revision() {
    let s = Scratch::empty("boxed integer ABI");
    let source = include_str!("../llvm/fixtures/BoxedArithmetic.vast");
    let out = preview(&s, source);
    success(&out);
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains(
        "; flow -> Int\n; public quotient\n@c0_0_2 = private constant [2 x i8] c\"5\\00\"\n\
         define ptr @vq_f0(ptr %b0v0, ptr %b0v1) {\n; block (Nat, Int)\n"
    ));
    assert!(text.contains("call ptr @vastitas_nat_int_div_v1(ptr %b0v3, ptr %b0v1)"));
    assert!(text.contains("call ptr @vastitas_int_add_v1(ptr %b0v4, ptr %b0v4)"));
    let revision = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    std::fs::write(s.0.join("revision.json"), revision.stdout).unwrap();

    let changed = source.replace("div(remainder, divisor)", "div(divisor, remainder)");
    let other = preview(&s, &changed);
    success(&other);
    assert!(
        String::from_utf8(other.stdout)
            .unwrap()
            .contains("call ptr @vastitas_int_nat_div_v1(ptr %b0v1, ptr %b0v3)")
    );
    let stale = s
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .arg("--expect-function-revision")
        .arg(s.0.join("revision.json"))
        .output()
        .unwrap();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
    // A function without `pub` stays in the module under internal linkage.
    for (hidden, function) in [
        (
            source.replace("pub fn", "fn"),
            "define internal ptr @vq_f0(ptr %b0v0, ptr %b0v1) {",
        ),
        (
            format!("{source} fn sibling(x: Int) -> Int {{ x }}"),
            "; flow -> Int\ndefine internal ptr @vq_f1(ptr %b0v0) {",
        ),
    ] {
        let result = preview(&s, &hidden);
        success(&result);
        let text = String::from_utf8(result.stdout).unwrap();
        assert!(text.contains(function), "{text}");
        assert_eq!(
            text.matches("; public ").count(),
            hidden.matches("pub fn").count()
        );
    }
}

#[test]
fn integer_predicate_binds_operand_order_and_scalar_result_to_its_revision() {
    let s = Scratch::empty("integer predicate revision");
    let source = include_str!("../llvm/fixtures/IntegerPredicate.vast");
    let original = preview(&s, source);
    success(&original);
    let text = String::from_utf8(original.stdout).unwrap();
    assert!(text.contains("define i32 @vq_f0(ptr %b0v0, ptr %b0v1)"));
    assert!(text.contains("call i32 @vastitas_int_le_v1(ptr %b0v3, ptr %b0v1)"));
    assert!(text.contains("ret i32 %b0v4"));

    let revision = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    let saved = s.0.join("revision.json");
    std::fs::write(&saved, revision.stdout).unwrap();

    let changed = preview(&s, &source.replace("offset <= b", "b <= offset"));
    success(&changed);
    assert!(
        String::from_utf8(changed.stdout)
            .unwrap()
            .contains("call i32 @vastitas_int_le_v1(ptr %b0v1, ptr %b0v3)")
    );
    let stale = s
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .arg("--expect-function-revision")
        .arg(saved)
        .output()
        .unwrap();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
}

#[test]
fn boxed_program_preserves_call_targets_and_borrowed_returns() {
    let s = Scratch::empty("boxed integer module");
    let source = include_str!("../llvm/fixtures/BoxedProgram.vast");
    let out = preview(&s, source);
    success(&out);
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text.matches("define internal ptr ").count(), 4);
    assert!(text.contains("call void @vastitas_retain_v1(ptr %b0v0)\n  ret ptr %b0v0"));
    assert!(text.contains("%b0v3 = call ptr @vq_f2(ptr %b0v1, ptr %b0v2)"));
    assert!(text.contains("call i32 @vastitas_exit_status_v1(ptr %result)"));
    let revision = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    s.write("saved.json", std::str::from_utf8(&revision.stdout).unwrap());
    let changed = preview(&s, &source.replace("keep(x) + x", "keep(x) - x"));
    success(&changed);
    assert_ne!(text.as_bytes(), changed.stdout);
    let stale = s
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .args(["--expect-function-revision", "saved.json"])
        .output()
        .unwrap();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
    let excessive = "fn sq(x: Int) -> Int { x * x } fn main() -> Int { let x = sq(256);";
    let mut source = excessive.to_string();
    for i in 1..=12 {
        let prev = if i == 1 {
            "x".into()
        } else {
            format!("x{}", i - 1)
        };
        source.push_str(&format!("let x{i} = sq({prev});"));
    }
    source.push_str("x12 }");
    // sq(256) has 17 bits, and each call doubles the exponent: the ninth call
    // after it computes 2^8192. The rejection names the product and its call.
    let message = expect_code(&preview(&s, &source), "E_LIMIT");
    let column = |marker: &str| source.find(marker).unwrap() + 1;
    for expected in [
        "4096 bits".into(),
        format!("main.vast:1:{}: E_LIMIT", column("x * x")),
        "this expression computes an integer of ".into(),
        format!(
            "main.vast:1:{}: note: called from this statement",
            column("let x8 ")
        ),
    ] {
        assert!(message.contains(&expected), "missing {expected}\n{message}");
    }
}

/// `s1` adds one, and each `s2k` applies `sk` twice.
fn doubled(last: usize) -> String {
    let mut source = String::from("fn s1(x: Int) -> Int { x + 1 }\n");
    let mut k = 1;
    while k < last {
        source += &format!("fn s{}(x: Int) -> Int {{ s{k}(s{k}(x)) }}\n", 2 * k);
        k *= 2;
    }
    source
}

/// The two limits on work name the call that uses the budget and the amount
/// that the program needs (#1191).
#[test]
fn work_limits_name_the_expensive_call_and_the_amount() {
    let s = Scratch::empty("work limits");
    let rejected = |source: &str, marker: &str, message: &str, notes: &[(&str, &str)]| {
        let place = |marker: &str| {
            let before = &source[..source.find(marker).unwrap()];
            let line = before.matches('\n').count() + 1;
            let column = before.len() - before.rfind('\n').map_or(0, |i| i + 1) + 1;
            format!("main.vast:{line}:{column}: ")
        };
        let rendered = expect_code(&preview(&s, source), "E_LIMIT");
        let first = rendered.lines().next().unwrap();
        assert!(
            first.contains(&format!("{}E_LIMIT: ", place(marker))) && first.ends_with(message),
            "{rendered}"
        );
        for (marker, note) in notes {
            let note = format!("{}note: {note}", place(marker));
            assert!(rendered.contains(&note), "missing {note}\n{rendered}");
        }
    };
    // The statements before `last` stay below the limit.
    let source = format!(
        "{}fn main() -> Int {{\n    let a = s1024(0);\n    let b = s2048(a);\n    let last = show!(s4096(b));\n    0\n}}",
        doubled(4096)
    );
    rejected(
        &source,
        "s1(s1(x))",
        "; this program needs 57340; the limit is reached in the call of `s1` in this expression",
        &[
            ("s2(s2(x))", "called from this expression"),
            ("let last", "called from this statement"),
        ],
    );
    let source = format!(
        "{}fn skipped(n: Int) -> Int {{ if n == 0 {{ 0 }} else {{ s262144(n) }} }}\nfn main() -> Int {{\n    let first = show!(1);\n    let last = show!(skipped(0));\n    0\n}}",
        doubled(262_144)
    );
    rejected(
        &source,
        "if n == 0",
        "; the call of `s262144` in this expression needs 14155726",
        &[("let last", "called from this statement")],
    );
    // No call of `main` needs more than half of the work.
    let source = format!(
        "{}fn main() -> Int {{\n    let a = s65536(1);\n    let b = s65536(s65536(a));\n    b - b\n}}",
        doubled(65_536)
    );
    rejected(
        &source,
        "let b",
        "; this statement needs the most, 6291411",
        &[],
    );
    // A loop counts once, so it does not lift the limit on expanded work. Each
    // call pays for the table of functions, which the second program extends.
    for (unused, first, units) in [
        ("", "for _ in 0..0 { }", 3_145_684),
        (
            "fn unused() -> Int { for _ in 0..9 { } 0 }\n",
            "",
            3_276_754,
        ),
    ] {
        let source = format!(
            "{}{unused}fn main() -> Int {{\n    {first}\n    s65536(0)\n}}",
            doubled(65_536)
        );
        rejected(
            &source,
            "s65536(0)",
            &format!("; the call of `s65536` in this expression needs {units}"),
            &[],
        );
    }
}

/// A function of a dependency that nothing calls has no place in the module. It
/// comes before the root package in the checked program (#1222).
#[test]
fn a_work_limit_keeps_its_place_with_an_unused_dependency() {
    let s = Scratch::empty("work limit dependency");
    let source = format!(
        "{}fn main() -> Int {{\n    let last = show!(s8192(0));\n    0\n}}",
        doubled(8192)
    );
    s.write_package("app", &source, "dep = { path = \"../dep\" }");
    let rejected = |dependency: &str| {
        s.write_package("dep", dependency, "");
        let output = s
            .command("check", "app/Vastitas.toml")
            .args(TARGET)
            .output()
            .unwrap();
        expect_code(&output, "E_LIMIT")
    };
    let plain = rejected("");
    assert!(
        plain.contains("this program needs 65538; the limit is reached in the call of `s1`"),
        "{plain}"
    );
    assert_eq!(rejected("pub fn unused(x: Int) -> Int { x }"), plain);
}

#[test]
fn assembled_calls_keep_the_selected_target_and_ordered_nested_arguments() {
    let s = Scratch::empty("assembled nested calls");
    let original = preview(&s, ORDERED_CALLS);
    success(&original);
    let llvm = std::str::from_utf8(&original.stdout).unwrap();
    let mut calls = llvm.lines().filter(|line| line.contains("call ptr @vq_f"));
    assert_eq!(
        calls.next().unwrap().trim(),
        "%b0v2 = call ptr @vq_f0(ptr %b0v0, ptr %b0v1)"
    );
    assert_eq!(
        calls.next().unwrap().trim(),
        "%b0v5 = call ptr @vq_f0(ptr %b0v3, ptr %b0v4)"
    );
    assert_eq!(
        calls.next().unwrap().trim(),
        "%b0v6 = call ptr @vq_f1(ptr %b0v2, ptr %b0v5)"
    );
    let revision = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    s.write(
        "original.json",
        std::str::from_utf8(&revision.stdout).unwrap(),
    );

    for changed in [
        ORDERED_CALLS.replace(
            "pick(delta(9, 4), delta(3, 1))",
            "let a = delta(9, 4); let b = delta(3, 1); pick(b, a)",
        ),
        ORDERED_CALLS.replace("apply forward;", ""),
    ] {
        let other = preview(&s, &changed);
        success(&other);
        assert_ne!(other.stdout, original.stdout);
        let stale = s
            .command("check", "app/Vastitas.toml")
            .args(TARGET)
            .args(["--expect-function-revision", "original.json"])
            .output()
            .unwrap();
        expect_code(&stale, "E_FUNCTION_REVISION");
        assert!(stale.stdout.is_empty());
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn native_assembled_nested_calls_observe_argument_and_method_changes() {
    check_native_status(ORDERED_CALLS, 23);
    check_native_status(
        &ORDERED_CALLS.replace("delta(9, 4), delta(3, 1)", "delta(3, 1), delta(9, 4)"),
        17,
    );
    check_native_status(&ORDERED_CALLS.replace("apply forward;", ""), 17);
}

#[test]
fn typed_forwarding_preserves_the_llvm_module_for_singleton_and_assembled_methods() {
    let project = Scratch::empty("typed forwarding in a sealed family");
    let direct = "fn relay(x: Int) -> Int { x }
fn keep(x: Int) -> Int { x }
contribution prefer : keep { fn keep(x: Int) requires (HasEq) -> Int { x } }
assemble keep { apply prefer; }
fn main() -> Int { relay(keep(42)) }";
    let original = preview(&project, direct);
    success(&original);
    let revision = project
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    project.write(
        "direct.json",
        std::str::from_utf8(&revision.stdout).unwrap(),
    );

    let bound = direct.replace("{ x }", "{ let y: Int = x; y }");
    let forwarded = preview(&project, &bound);
    success(&forwarded);
    assert_eq!(forwarded.stdout, original.stdout);
    let text = std::str::from_utf8(&forwarded.stdout).unwrap();
    assert_eq!(text.matches("; flow -> Int").count(), 4);
    assert_eq!(text.matches("; block (Int)").count(), 3);
    assert_eq!(text.matches("ret ptr %b0v0\n").count(), 3);
    let stale = project
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .args(["--expect-function-revision", "direct.json"])
        .output()
        .unwrap();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
}

#[test]
fn boxed_pair_results_bind_both_methods_to_the_revision() {
    let s = Scratch::empty("pair-valued method revision");
    let original = preview(&s, BOXED_PAIRS);
    success(&original);
    let text = std::str::from_utf8(&original.stdout).unwrap();
    assert_eq!(text.matches("define internal ptr ").count(), 5);
    let signatures: Vec<_> = text
        .split("; flow -> ")
        .skip(1)
        .map(|function| {
            let (result, rest) = function.split_once('\n').unwrap();
            let params = rest.split_once("; block (").unwrap().1;
            format!("({} -> {result}", params.split_once('\n').unwrap().0)
        })
        .collect();
    assert_eq!(
        signatures,
        [
            "(Nat) -> Pair<Nat>",
            "(Pair<Int>) -> Pair<Int>",
            "(Int) -> Pair<Int>",
            "() -> Int",
            "(Int) -> Pair<Int>",
        ]
    );
    let receipt = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&receipt);
    s.write(
        "revision.json",
        std::str::from_utf8(&receipt.stdout).unwrap(),
    );
    let replay = || {
        s.command("check", "app/Vastitas.toml")
            .args(TARGET)
            .args(["--expect-function-revision", "revision.json"])
            .output()
            .unwrap()
    };
    let matched = replay();
    success(&matched);
    assert_eq!(matched.stdout, original.stdout);

    for edited in [
        BOXED_PAIRS.replace("apply prioritized;", ""),
        BOXED_PAIRS.replace("pair(0, x)", "pair(1, x)"),
    ] {
        let other = preview(&s, &edited);
        success(&other);
        assert_ne!(other.stdout, original.stdout);
        let stale = replay();
        expect_code(&stale, "E_FUNCTION_REVISION");
        assert!(stale.stdout.is_empty());
    }
    let invalid = preview(&s, "pub fn bad(p: Pair<Int>) -> Pair<Nat> { p }");
    expect_code(&invalid, "E_TYPE");
    assert!(invalid.stdout.is_empty());
}

#[cfg(feature = "llvm-native")]
#[test]
fn boxed_output_records_the_separate_output_shim() {
    use sha2::{Digest, Sha256};
    let s = Scratch::empty("boxed output");
    s.write_package("app", "fn main() -> Int { println!(42); 0 }", "");
    success(
        &s.command("build", "app/Vastitas.toml")
            .args(["-o", "program"])
            .output()
            .unwrap(),
    );
    let path = s.0.join("program");
    let record = common::native_build_record(&path);
    assert_eq!(
        record["link_inputs"]["sha256"]["output.c"],
        format!(
            "{:x}",
            Sha256::digest(include_bytes!("../llvm/runtime/output.c"))
        )
    );
    let run = std::process::Command::new(path).output().unwrap();
    success(&run);
    assert_eq!(run.stdout, b"42\n");
    assert!(run.stderr.is_empty());
}

/// An extent of the run needs storage and boxed integers, so only such a program links the shim.
#[cfg(feature = "llvm-native")]
#[test]
fn an_extent_of_the_run_records_the_separate_extent_shim() {
    use sha2::{Digest, Sha256};
    let s = Scratch::empty("runtime extent");
    s.write_package(
        "app",
        "resource fn main() -> Int {
    let n: Int = value { 2 + 1 };
    runtime_allocate data: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_drop(data);
    value { n }
}",
        "",
    );
    success(
        &s.command("build", "app/Vastitas.toml")
            .args(["-o", "program"])
            .output()
            .unwrap(),
    );
    let path = s.0.join("program");
    let record = common::native_build_record(&path);
    assert_eq!(
        record["link_inputs"]["sha256"]["extent.c"],
        format!(
            "{:x}",
            Sha256::digest(include_bytes!("../llvm/runtime/extent.c"))
        )
    );
    let run = std::process::Command::new(path).output().unwrap();
    assert_eq!(run.status.code(), Some(3));
}

/// The affine example with its `main` replaced by `body`.
fn affine_program(prefix: &str, body: &str) -> Scratch {
    let source = include_str!("../examples/packages/geometry/affine-geometry/src/main.vast");
    let (declarations, _) = source.split_once("fn main() -> Int {").unwrap();
    common::example_package(
        prefix,
        "examples/packages/geometry/affine-geometry",
        &[(
            "src/main.vast",
            &format!("{declarations}fn main() -> Int {{ {body} }}\n"),
        )],
    )
}

/// The runtime of the indexed primitives, in the order of the linker, joins the
/// boxed runtime only for a program that calls one (#1018).
#[cfg(feature = "llvm-native")]
#[test]
fn primitive_calls_link_their_runtime_and_return_the_exact_values() {
    use sha2::{Digest, Sha256};
    const PARTS: [&str; 3] = ["primitive.c", "libvastitas_llvm_primitive.a", "libInit.a"];
    // t^2 at -7 is 49, and at the larger point it has more than 64 bits. The
    // coefficient of t in (t + 1)^2 is 2, and t^2 + 1 is another map.
    let s = affine_program(
        "native primitive calls",
        "println!(value(compose(sq(), at(-7))));
         println!(value(compose(sq(), at(123456789012345678901234567890))));
         println!(slope(compose(sq(), shift())));
         println!(same(compose(sq(), shift()), compose(shift(), sq())));
         println!(same(compose(toS(), toX()), dsToS()));
         5",
    );
    assert_eq!(
        s.check_build_and_run("Vastitas.toml"),
        common::Run {
            status: 5,
            stdout: "(49, 1)\n(15241578753238836750495351562536198787501905199875019052100, 1)\n\
                     (2, 1)\nfalse\ntrue\n"
                .into(),
            stderr: String::new(),
        }
    );
    let record = common::native_build_record(&s.0.join("program"));
    let inputs = &record["link_inputs"]["sha256"];
    assert_eq!(
        inputs["primitive.c"],
        format!(
            "{:x}",
            Sha256::digest(include_bytes!("../llvm/runtime/primitive.c"))
        )
    );
    let arguments: Vec<&str> = record["link_arguments"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|argument| argument.as_str())
        .collect();
    let place = |name: &str| arguments.iter().position(|argument| *argument == name);
    let archives = ["libvastitas_llvm_primitive.a", "libInit.a", "libleanrt.a"].map(|name| {
        assert_eq!(inputs[name].as_str().unwrap().len(), 64, "{name}");
        place(name).unwrap_or_else(|| panic!("{name} is not linked: {arguments:?}"))
    });
    assert!(archives.is_sorted(), "{arguments:?}");
    let ir = record["llvm"]["ir"].as_str().unwrap();
    assert!(ir.contains("call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1("));

    let plain = affine_program("native program without primitives", "println!(7 / 2); 0");
    plain.build_and_run("Vastitas.toml");
    let record = common::native_build_record(&plain.0.join("program"));
    for name in PARTS {
        assert!(
            record["link_inputs"]["sha256"].get(name).is_none(),
            "{name}"
        );
    }
    let ir = record["llvm"]["ir"].as_str().unwrap();
    assert!(!ir.contains("primitive"), "{ir}");
}

/// The kernel runs a program once before it emits it, so it stops a call whose
/// polynomial is too large before it expands it. Each `twice` squares the
/// degree of the map: the last one has degree 2^4096.
#[cfg(feature = "llvm-native")]
#[test]
fn the_work_of_primitive_calls_is_bounded_before_the_build() {
    let steps: String = (0..12)
        .map(|i| format!("let m{} = compose(m{i}, m{i});\n", i + 1))
        .collect();
    let s = affine_program(
        "bounded primitive work",
        &format!("let m0 = sq();\n{steps}if same(m12, m12) {{ 1 }} else {{ 0 }}"),
    );
    success(&s.check_manifest("Vastitas.toml"));
    let message = common::refused_build(
        &mut s.command("build", "Vastitas.toml"),
        &s.0.join("program"),
        "E_LIMIT",
    );
    assert!(message.contains("the work of primitive calls"), "{message}");
}

/// `main` has no call in the source, so a loop that it runs itself is the place
/// of the limit. A loop of another function keeps the call as its place (#1216).
#[test]
fn a_work_limit_in_main_points_to_its_loop() {
    let compose = "println!(value(compose(sq(), at(-7)))); 0";
    let rejected = |body: &str, functions: &str| {
        let s = affine_program("work limit in main", body);
        let path = s.0.join("src/main.vast");
        let source = std::fs::read_to_string(&path).unwrap() + functions;
        std::fs::write(&path, &source).unwrap();
        let output = s
            .command("check", "Vastitas.toml")
            .args(TARGET)
            .output()
            .unwrap();
        (source, expect_code(&output, "E_LIMIT"))
    };
    let place = |source: &str, marker: &str| {
        let before = &source[..source.rfind(marker).unwrap()];
        let line = before.matches('\n').count() + 1;
        let column = before.len() - before.rfind('\n').map_or(0, |i| i + 1) + 1;
        format!("main.vast:{line}:{column}: E_LIMIT: ")
    };
    let (source, message) = rejected(
        &format!(
            "let mut x = 0;\nfor i in 0..3 {{ x = x + i; }}\nfor i in 0..150000 {{ x = x + i; }}\nprintln!(x);\n{compose}"
        ),
        "",
    );
    assert!(
        message.contains(&place(&source, "for i in 0..150000"))
            && message.contains(
                "; the limit is reached in `main` itself, in or after the loop of this statement"
            ),
        "{message}"
    );
    let (source, message) = rejected(
        &format!("println!(sum(150000));\n{compose}"),
        "fn sum(n: Int) -> Int { let mut x = 0; for i in 0..n { x = x + i; } x }\n",
    );
    assert!(
        message.contains(&place(&source, "println!(sum(150000))"))
            && message.contains("; the limit is reached in the call of `sum` in this statement"),
        "{message}"
    );
    // The compiler never runs the work past the limit to find its place: the
    // exponent of this map is 2^61. A loop before it is the last known place.
    let steps: String = (0..60)
        .map(|i| format!("let m{} = compose(sq(), m{i});\n", i + 1))
        .collect();
    let power = format!("let m0 = sq();\n{steps}println!(value(compose(m60, at(1)))); 0");
    let (_, message) = rejected(&power, "");
    assert!(!message.contains("is reached in"), "{message}");
    let (source, message) = rejected(
        &format!("let mut x = 0;\nfor i in 0..3 {{ x = x + i; }}\nprintln!(x);\n{power}"),
        "",
    );
    assert!(
        message.contains(&place(&source, "for i in 0..3")),
        "{message}"
    );
}

/// The exponent of the composite map is 2^61. Its value at zero needs no
/// steps, and the compiler and the program both have to see that: a product
/// with the zero polynomial has no work that a budget could count.
#[cfg(feature = "llvm-native")]
#[test]
fn a_huge_power_of_zero_ends_in_the_compiler_and_in_the_program() {
    let steps: String = (0..60)
        .map(|i| format!("let m{} = compose(sq(), m{i});\n", i + 1))
        .collect();
    let body =
        |point| format!("let m0 = sq();\n{steps}println!(value(compose(m60, at({point})))); 0");
    let zero = affine_program("huge power of zero", &body(0));
    let run = zero.check_build_and_run("Vastitas.toml");
    assert_eq!((run.status, run.stdout.as_str()), (0, "(0, 1)\n"));

    let one = affine_program("huge power of one", &body(1));
    common::refused_build(
        &mut one.command("build", "Vastitas.toml"),
        &one.0.join("program"),
        "E_LIMIT",
    );
}

#[cfg(feature = "llvm-native")]
#[test]
fn boxed_pair_results_select_both_native_methods() {
    check_native_status(BOXED_PAIRS, 42);
    check_native_status(&BOXED_PAIRS.replace("apply prioritized;", ""), 43);
}

#[cfg(feature = "llvm-native")]
#[test]
fn boxed_program_links_the_integer_runtime_and_returns_the_checked_status() {
    let s = Scratch::empty("boxed integer executable");
    let source = include_str!("../llvm/fixtures/BoxedProgram.vast");
    for (divisor, status) in [(3, 84), (0, 0), (1, 254)] {
        s.write_package("app", &source.replace(", 3)", &format!(", {divisor})")), "");
        let build = || {
            let mut command = s.command("build", "app/Vastitas.toml");
            command.args(["--llvm-preview", "-o", "program"]);
            command
        };
        success(&build().output().unwrap());
        let path = s.0.join("program");
        assert_eq!(
            std::process::Command::new(&path).status().unwrap().code(),
            Some(status)
        );
        let record = common::native_build_record(&path);
        let inputs = &record["link_inputs"];
        assert_eq!(
            inputs["lean_toolchain"],
            include_str!("../lean-toolchain").trim()
        );
        assert_eq!(inputs["sha256"]["exact.c"].as_str().unwrap().len(), 64);
        assert!(inputs["sha256"].get("output.c").is_none());
        assert!(inputs["sha256"].get("extent.c").is_none());
        let prefix = std::process::Command::new("lean")
            .arg("--print-prefix")
            .output()
            .unwrap();
        success(&prefix);
        let archive = std::path::Path::new(std::str::from_utf8(&prefix.stdout).unwrap().trim())
            .join("lib/lean/libleanrt.a");
        use sha2::{Digest, Sha256};
        assert_eq!(
            inputs["sha256"]["libleanrt.a"],
            format!("{:x}", Sha256::digest(std::fs::read(archive).unwrap()))
        );
        assert!(
            record["link_arguments"]
                .as_array()
                .unwrap()
                .contains(&serde_json::json!("libleanrt.a"))
        );

        let saved = std::fs::read(&path).unwrap();
        let failed = build().args(["--native-cc", "false"]).output().unwrap();
        expect_code(&failed, "E_BUILD");
        assert_eq!(std::fs::read(path).unwrap(), saved);
    }
}

#[test]
fn singleton_uses_boxed_runtime_when_a_closed_fold_exceeds_its_budget() {
    let s = Scratch::empty("singleton exact runtime");
    let source = include_str!("../llvm/fixtures/SingletonPower.vast");
    let original = preview(&s, source);
    success(&original);
    let receipt = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&receipt);
    let revision: serde_json::Value = serde_json::from_slice(&receipt.stdout).unwrap();
    let sites = revision["pure"]["operator_sites"].as_array().unwrap();
    assert_eq!(sites.len(), 9);
    for (i, site) in sites.iter().enumerate() {
        assert_eq!(site["core"], 0);
        assert_eq!(site["id"]["name"], if i < 8 { "mul" } else { "div" });
        assert_eq!(site["key"], serde_json::json!(["Int", "Int"]));
    }
    std::fs::write(s.0.join("revision.json"), receipt.stdout).unwrap();
    let named = source.replace("x0 * x0", "std::operator::mul(x0, x0)");
    let changed = preview(&s, &named);
    success(&changed);
    assert_eq!(changed.stdout, original.stdout);
    let stale = s
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .args(["--expect-function-revision", "revision.json"])
        .output()
        .unwrap();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
}

// The s4096 tree costs 32767 units including the entry. One more s1
// exceeds 32768 even though the source and its call depth are still small.
#[test]
fn build_reports_the_exhausted_budget_and_preserves_the_executable() {
    let s = Scratch::empty("LLVM execution limits");
    let mut functions = String::from("fn s1(x: Int) -> Int { x + 1 }\n");
    for i in 1..=16 {
        let n = 1 << i;
        let half = n / 2;
        functions.push_str(&format!(
            "fn s{n}(x: Int) -> Int {{ s{half}(s{half}(x)) }}\n"
        ));
        if i != 12 && i != 16 {
            continue;
        }
        let build = |body: &str| {
            s.write(
                "steps.vast",
                &format!("{functions}fn main() -> Int {{ {body} }}"),
            );
            success(&s.cli().args(["check", "steps.vast"]).output().unwrap());
            s.cli()
                .args(["build", "steps.vast", "-o", "out"])
                .output()
                .unwrap()
        };
        let binary = s.0.join("out");
        if i == 12 {
            success(&build("s4096(0)"));
            assert_eq!(
                common::ran(&std::process::Command::new(&binary).output().unwrap()),
                common::exits(0)
            );
        }
        let prior = std::fs::read(&binary).unwrap();
        let (body, bound) = if i == 12 {
            ("s4096(s1(0))", "32768 execution")
        } else {
            ("s65536(0)", "1000000 expanded")
        };
        let refused = build(body);
        let diagnostic = expect_code(&refused, "E_LIMIT");
        assert!(diagnostic.contains(bound), "{diagnostic}");
        assert!(refused.stdout.is_empty());
        assert_eq!(std::fs::read(binary).unwrap(), prior);
    }
}

#[test]
fn closed_constant_folding_limits_expansion_through_bindings() {
    let s = Scratch::empty("LLVM fold budget");
    let mut body = String::from("let x0 = 256;");
    for i in 1..=12 {
        body.push_str(&format!("let x{i} = x{} * x{};", i - 1, i - 1));
    }
    body.push_str("x12");
    for source in [
        format!("fn main() -> Int {{ {body} }}"),
        format!("resource fn main() -> Int {{ value {{ {body} }} }}"),
    ] {
        let rejected = preview(&s, &source);
        success(&s.command("check", "app/Vastitas.toml").output().unwrap());
        let why = expect_code(&rejected, "E_LIMIT");
        assert!(why.contains("4096 bits"), "{why}");
        assert!(rejected.stdout.is_empty());
    }
}

#[test]
fn repeated_direct_calls_pay_for_each_finite_table_lookup() {
    let s = Scratch::empty("finite LLVM table budget");
    let tags: Vec<_> = (0..128).map(|i| format!("a{i}")).collect();
    let rows: Vec<_> = tags
        .iter()
        .map(|tag| format!("({tag}) => {tag};"))
        .collect();
    let mut definitions = format!(
        "indexed finite A {{ {}; }} indexed table tableA(A) -> A {{ {} }}
         fn f0(x: A<>) -> A<> {{ finite::lookup::<tableA>(x) }}",
        tags.join("; "),
        rows.join(" "),
    );
    for depth in 1..=12 {
        let prev = depth - 1;
        definitions.push_str(&format!(
            "\nfn f{depth}(x: A<>) -> A<> {{ f{prev}(f{prev}(x)) }}"
        ));
    }
    for depth in [3, 12] {
        let program = format!(
            "{definitions}\nfn main() -> Int {{ if f{depth}(A::a0) == A::a0 {{ 0 }} else {{ 1 }} }}"
        );
        let llvm = preview(&s, &program);
        success(&s.check_manifest("app/Vastitas.toml"));
        if depth == 3 {
            success(&llvm);
        } else {
            assert!(expect_code(&llvm, "E_LIMIT").contains("1000000"));
            assert!(llvm.stdout.is_empty());
        }
    }
}

/// `head`, a body that squares 2^64 six times, which passes 4096 bits, and `tail`.
fn oversized(head: &str, tail: &str) -> String {
    let squares: String = (1..=7)
        .map(|i| format!("let x{i} = x{} * x{}; ", i - 1, i - 1))
        .collect();
    format!("{head} let x0 = 18446744073709551616; {squares}if x7 == 0 {{ 0 }} else {{ 1 }} {tail}")
}

#[test]
fn llvm_preview_rejects_unsupported_bodies_and_stale_revisions_before_printing() {
    let s = Scratch::empty("LLVM preview rejected");
    for source in [
        "fn choose(n: Int) -> Int { if n == 0 { 1 } else { n } } fn main() -> Int { choose(4) }",
        "fn f(n: Int) -> Int { if n == 0 { 1 } else { n } } fn main() -> Int { 7 }",
    ] {
        let result = preview(&s, source);
        success(&result);
        let llvm = String::from_utf8(result.stdout).unwrap();
        assert!(llvm.contains("call i32 @vastitas_int_eq_v1"));
        assert!(llvm.contains(" = phi ptr "));
    }
    let object = preview(
        &s,
        "fn main() -> Int { let x = Affine(QQ, 1); int(dim(x)) }",
    );
    success(&object);
    assert!(
        String::from_utf8(object.stdout)
            .unwrap()
            .contains("call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(")
    );
    let o = preview(&s, &oversized("resource fn main() -> Int { value {", "} }"));
    success(&s.command("check", "app/Vastitas.toml").output().unwrap());
    expect_code(&o, "E_LIMIT");
    assert!(
        o.stdout.is_empty(),
        "partial bytes for an integer over the limit"
    );
    for (result, body) in [
        ("a", "  ret i32 %b0v0\n}\n"),
        ("!a", "  %b0v1 = xor i32 %b0v0, 1\n  ret i32 %b0v1\n}\n"),
    ] {
        let library = preview(&s, &format!("pub fn pick(a: Bool) -> Bool {{ {result} }}"));
        success(&library);
        let text = String::from_utf8(library.stdout).unwrap();
        assert!(text.contains(&format!(
            "define i32 @vq_f0(i32 %b0v0) {{\n; block (Bool)\nb0:\n{body}"
        )));
        assert!(!text.contains("vastitas_retain") && !text.contains("vastitas_release"));
    }

    let original = "fn main() -> Int { 7 }";
    s.write_package("app", original, "");
    let rev = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&rev);
    std::fs::write(s.0.join("revision.json"), rev.stdout).unwrap();
    let with_revision = || {
        s.command("check", "app/Vastitas.toml")
            .args(TARGET)
            .args(["--expect-function-revision", "revision.json"])
            .output()
            .unwrap()
    };
    success(&with_revision());
    s.write("app/main.vast", "fn main() -> Int { 263 }"); // same exit byte
    let stale = with_revision();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
}

#[test]
fn linked_closure_program_preserves_kleisli_calls_and_both_exit_edges() {
    let source = include_str!("../examples/packages/finite-kleisli/src/main.vast");
    let p = Scratch::empty("LLVM closure package");
    p.copy_stdlib(&common::STDLIB_PACKAGES, &[]);
    p.copy_sources(&common::root().join("monad"), "monad", &[]);
    let manifest = "app/Vastitas.toml";
    for (comparison, status) in [("==", 0), ("!=", 1)] {
        p.write_package(
            "app",
            &source.replace(
                "lifted == C::rightId",
                &format!("lifted {comparison} C::rightId"),
            ),
            "std={path='../stdlib'}\nmonad={path='../monad'}",
        );
        let rev = p
            .command("check", manifest)
            .arg("--print-function-revision")
            .output()
            .unwrap();
        success(&rev);
        let revision: serde_json::Value = serde_json::from_slice(&rev.stdout).unwrap();
        let file = p.0.join("closure.json");
        std::fs::write(&file, rev.stdout).unwrap();
        let check = || {
            p.command("check", manifest)
                .args(TARGET)
                .args(["--expect-function-revision", "closure.json"])
                .output()
                .unwrap()
        };
        let result = check();
        success(&result);
        let text = std::str::from_utf8(&result.stdout).unwrap();
        assert_eq!(text.matches("define internal i32 @vq_f").count(), 6);
        assert!(text.contains("phi i32 ["));
        assert!(text.contains("@vq_t0 = private unnamed_addr constant ["));
        assert!(text.contains("and i32"));
        assert!(text.contains(&format!("sub i32 {status}, 0 ; status {status}\n")));
        let mut forged = revision.clone();
        let symbols = forged["pure"]["symbols"].as_array_mut().unwrap();
        let mut operations = Vec::new();
        for symbol in symbols {
            if symbol["id"]["package"]["name"] == "vastitas_monad"
                && symbol["specialization"]["finite_indices"].is_array()
            {
                assert_eq!(symbol["id"]["module"], serde_json::json!(["kleisli"]));
                operations.push(symbol["id"]["name"].as_str().unwrap().to_owned());
                let monad = &mut symbol["specialization"]["finite_indices"][0]["monad"]["name"];
                assert_eq!(monad, "M");
                *monad = "Other".into();
            }
        }
        operations.sort();
        assert_eq!(operations, ["bind", "compose", "lift", "unit"]);
        std::fs::write(file, serde_json::to_vec(&forged).unwrap()).unwrap();
        let rejected = check();
        expect_code(&rejected, "E_FUNCTION_REVISION");
        assert!(rejected.stdout.is_empty());

        #[cfg(feature = "llvm-native")]
        {
            let out = p
                .command("build", manifest)
                .args(["--llvm-preview", "-o", "closure"])
                .output()
                .unwrap();
            success(&out);
            let run = std::process::Command::new(p.0.join("closure"))
                .output()
                .unwrap();
            assert_eq!(run.status.code(), Some(status));
            assert!(run.stdout.is_empty() && run.stderr.is_empty());
        }
        #[cfg(not(feature = "llvm-native"))]
        assert!(text.contains(if status == 0 { "icmp eq" } else { "icmp ne" }));
    }
}

/// The checker accepts the body of a declaration without a concrete instance,
/// and of a resource function that no entry reaches. Neither adds code, and
/// the program keeps its value.
#[test]
fn a_declaration_without_an_instance_adds_no_function() {
    let s = Scratch::empty("LLVM source exports");
    let printing = "fn main() -> Int { println!(3); 7 }";
    let plain = preview(&s, printing);
    success(&plain);
    for extra in [
        "fn extra(f: Fn<Int, Int>) -> Int { f(1) }",
        "fn extra(x, y) domain(); assemble extra {}",
        "resource fn extra() -> Unit { allocate d: F64<RR>[1]; drop(d); value { () } }",
    ] {
        let result = preview(&s, &format!("{printing}\n{extra}"));
        success(&result);
        assert_eq!(result.stdout, plain.stdout, "{extra}");
        #[cfg(feature = "llvm-native")]
        check_native_status(&format!("fn main() -> Int {{ 40 + 2 }}\n{extra}"), 42);
    }
}

/// A library contains every pure function and exports the public functions of
/// the root module. A generic function without an instance has no body to print.
/// The checker accepts a resource function of a library, which adds no code: no
/// entry reaches it.
#[test]
fn a_library_contains_every_pure_function_and_no_resource_function() {
    let s = Scratch::empty("LLVM library exports");
    let caller = "pub fn forward(a: A<>) -> A<> { pick(a) }";
    let template = "pub fn extra(f: Fn<Int, Int>) -> Int { f(1) }";
    let resource = "resource fn extra() -> Unit { allocate d: F64<RR>[1]; drop(d); value { () } }";
    for module in [
        TABLE.to_string(),
        format!("{TABLE}\n{caller}"),
        "pub fn twice(n: Int) -> Int { n + n }".into(),
    ] {
        let alone = preview(&s, &module);
        success(&alone);
        assert!(alone.stderr.is_empty());
        let generic = preview(&s, &format!("{module}\n{template}"));
        success(&generic);
        assert_eq!(generic.stdout, alone.stdout);
        // The command names the public function that has no symbol.
        let notes = String::from_utf8(generic.stderr).unwrap();
        assert_eq!(
            notes,
            "note: the library has no symbol for the public function `extra`: it takes static \
             arguments, and each call selects an instance\n"
        );
        let with_resource = preview(&s, &format!("{module}\n{resource}"));
        success(&with_resource);
        assert_eq!(with_resource.stdout, alone.stdout);
    }
    let entry = "resource fn main() -> Int { value { 0 } }";
    let alone = preview(&s, entry);
    success(&alone);
    let generic = preview(&s, &format!("{entry}\n{template}"));
    success(&generic);
    assert_eq!(generic.stdout, alone.stdout);
}

/// The instances of a public function that takes a function are private: a
/// public name with several instances does not say which one a symbol is. The
/// methods of a function are public, and their arguments tell them apart.
#[test]
fn a_library_exports_no_instance_of_a_generic_function() {
    let s = Scratch::empty("LLVM library instances");
    let output = preview(
        &s,
        "fn inc(x: Int) -> Int { x + 1 }\nfn dec(x: Int) -> Int { x - 1 }\n\
         pub fn twice(f: Fn<Int, Int>, x: Int) -> Int { f(f(x)) }\n\
         pub fn both(x: Int) -> Int { twice(inc, x) * twice(dec, x) }",
    );
    success(&output);
    let text = String::from_utf8(output.stdout).unwrap();
    let public: Vec<&str> = text
        .lines()
        .filter_map(|line| line.strip_prefix("; public "))
        .collect();
    assert_eq!(public, ["both"], "{text}");
    assert_eq!(text.matches("\ndefine ptr @").count(), 1, "{text}");
    let notes = String::from_utf8(output.stderr).unwrap();
    assert!(notes.contains("public function `twice`"), "{notes}");
    let methods = preview(
        &s,
        "pub fn size(x: Int) -> Int { x }\npub fn size(b: Bool) -> Int { if b { 1 } else { 0 } }",
    );
    success(&methods);
    assert!(methods.stderr.is_empty());
    let text = String::from_utf8(methods.stdout).unwrap();
    for line in ["\n; public size\n", "\ndefine ptr @"] {
        assert_eq!(text.matches(line).count(), 2, "{text}");
    }
}

#[test]
fn sealed_library_revision_is_checked_on_the_complete_module() {
    let s = Scratch::empty("LLVM assembly revision");
    let source = format!(
        "{TABLE}\nuse self::pick as selected; assemble selected {{}}\n\
         pub fn forward(a: A<>) -> A<> {{ selected(a) }}"
    );
    let original = preview(&s, &source);
    success(&original);
    let receipt = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&receipt);
    let mut revision: serde_json::Value = serde_json::from_slice(&receipt.stdout).unwrap();
    let file = s.0.join("revision.json");
    std::fs::write(&file, &receipt.stdout).unwrap();
    let replay = || {
        s.command("check", "app/Vastitas.toml")
            .args(TARGET)
            .args(["--expect-function-revision", "revision.json"])
            .output()
            .unwrap()
    };
    let matched = replay();
    success(&matched);
    assert_eq!(matched.stdout, original.stdout);

    // The alias and the defining name seal the same function and produce the
    // same LLVM bytes. Only the revision of this particular assembly is valid.
    let changed = preview(&s, &source.replace("assemble selected", "assemble pick"));
    success(&changed);
    assert_eq!(changed.stdout, original.stdout);
    let stale = replay();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());

    s.write("app/main.vast", &source);
    assert_eq!(revision["pure"]["calls"][0]["core"], 0);
    revision["pure"]["calls"][0]["core"] = 1.into();
    std::fs::write(file, serde_json::to_vec(&revision).unwrap()).unwrap();
    let forged = replay();
    expect_code(&forged, "E_FUNCTION_REVISION");
    assert!(forged.stdout.is_empty());
}

#[test]
fn assembled_bool_uses_the_checked_contribution_and_keeps_the_other_body() {
    let s = Scratch::empty("LLVM assembled Bool");
    let original = preview(&s, ASSEMBLED);
    success(&original);
    let text = std::str::from_utf8(&original.stdout).unwrap();
    assert_eq!(text.matches("define ").count(), 4);
    assert!(text.contains("  %b0v0 = or i32 0, 0\n  %b0v1 = call i32 @vq_f0(i32 %b0v0)\n"));
    assert!(text.contains("b1:\n  %b1v0 = sub i32 58, 0 ; status 314\n"));
    assert!(text.contains("b2:\n  %b2v0 = sub i32 9, 0 ; status 9\n"));
    assert!(text.contains("phi i32 [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]"));
    let method = |index, body: &str| {
        format!("define internal i32 @vq_f{index}(i32 %b0v0) {{\n; block (Bool)\nb0:\n{body}\n}}\n")
    };
    assert!(text.contains(&method(0, "  ret i32 %b0v0")));
    assert!(text.contains(&method(2, "  %b0v1 = or i32 0, 0\n  ret i32 %b0v1")));

    let receipt = s
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&receipt);
    let file = s.write(
        "revision.json",
        std::str::from_utf8(&receipt.stdout).unwrap(),
    );
    let replay = || {
        s.command("check", "app/Vastitas.toml")
            .args(TARGET)
            .args(["--expect-function-revision", "revision.json"])
            .output()
            .unwrap()
    };
    let matched = replay();
    success(&matched);
    assert_eq!(matched.stdout, original.stdout);
    let revision: serde_json::Value = serde_json::from_slice(&receipt.stdout).unwrap();
    let (selected, definition, symbol) = (
        &revision["pure"]["dispatch_calls"][0],
        &revision["families"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["id"]["name"] == "keep")
            .unwrap()["dispatch"][0]["selected"],
        &revision["pure"]["symbols"][0],
    );
    assert_eq!(selected["id"], symbol["id"]);
    assert_eq!(selected["method"], definition["ordinal"]);
    assert_eq!(definition["origin"]["contribution"]["name"], "prefer");
    assert_eq!(
        symbol["specialization"]["definition"],
        definition["definition"]
    );
    for pointer in ["/pure/dispatch_calls/0/method", "/pure/calls/0/core"] {
        let mut forged = revision.clone();
        let value = forged.pointer_mut(pointer).unwrap();
        *value = (value.as_u64().unwrap() + 1).into();
        std::fs::write(&file, serde_json::to_vec(&forged).unwrap()).unwrap();
        let rejected = replay();
        expect_code(&rejected, "E_FUNCTION_REVISION");
        assert!(rejected.stdout.is_empty());
    }
    std::fs::write(file, receipt.stdout).unwrap();
    let renamed = preview(&s, &ASSEMBLED.replace("prefer", "alternate"));
    success(&renamed);
    assert_eq!(renamed.stdout, original.stdout);
    expect_code(&replay(), "E_FUNCTION_REVISION");

    let changed = preview(&s, &ASSEMBLED.replace("Bool { false }", "Bool { true }"));
    success(&changed);
    assert!(
        std::str::from_utf8(&changed.stdout)
            .unwrap()
            .contains(&method(2, "  %b0v1 = or i32 0, 1\n  ret i32 %b0v1"))
    );
}

#[test]
fn target_choice_and_output_form_are_explicit() {
    let s = Scratch::empty("LLVM options");
    s.write_package("app", "fn main() -> Int { 1 }", "");
    for options in [
        vec!["--llvm-preview"],
        vec!["--target-triple", "test"],
        vec!["--llvm-preview", "--data-layout", "e"],
        vec!["--llvm-proof-input", "--target-triple", "test"],
        [TARGET.as_slice(), &["--print-function-revision"]].concat(),
        [TARGET.as_slice(), &["--native"]].concat(),
        vec!["--native", "--native"],
        vec!["--native", "--mode=fast"],
        vec!["--native", "--print-function-revision"],
        vec!["--native", "--target-triple", "test"],
    ] {
        let o = s
            .command("check", "app/Vastitas.toml")
            .args(options)
            .output()
            .unwrap();
        expect_code(&o, "E_USAGE");
    }
    for option in ["--llvm-proof-input", "--native"] {
        let build = s
            .command("build", "app/Vastitas.toml")
            .args([option, "-o", "program"])
            .output()
            .unwrap();
        expect_code(&build, "E_USAGE");
        assert!(build.stdout.is_empty());
    }
    for (triple, layout) in [("bad\"triple", "e"), ("arm64", "e\n;injected")] {
        let o = s
            .command("check", "app/Vastitas.toml")
            .args([
                "--llvm-preview",
                "--target-triple",
                triple,
                "--data-layout",
                layout,
            ])
            .output()
            .unwrap();
        expect_code(&o, "E_ARGUMENT");
        assert!(o.stdout.is_empty());
    }
}

/// `check --native` stops where `build` has its checked module: it refuses the
/// same programs with the same diagnostics (#1184).
#[cfg(feature = "llvm-native")]
#[test]
fn check_native_refuses_what_build_refuses_and_installs_nothing() {
    let s = Scratch::empty("LLVM native check");
    let power = |last: &str| {
        format!(
            "fn square(x: Int) -> Int {{ x * x }}\nfn pow16(x: Int) -> Int {{ square(square(square(square(x)))) }}\nfn main() -> Int {{\n    println!({last});\n    0\n}}"
        )
    };
    let small = power("pow16(pow16(2))");
    let large = power("pow16(pow16(pow16(2)))");
    s.write_package("app", &small, "");
    s.write_package("large", &large, "");
    s.write_package("library", "pub fn twice(x: Int) -> Int { x + x }", "");
    s.write("small.vast", &small);
    s.write("large.vast", &large);
    let run = |arguments: &[&str]| s.cli().args(arguments).output().unwrap();
    for input in [
        &["small.vast"][..],
        &["--manifest-path", "app/Vastitas.toml"],
        &["--manifest-path", "library/Vastitas.toml"],
    ] {
        let checked = run(&[&["check", "--native"], input].concat());
        success(&checked);
        let line = String::from_utf8(checked.stdout).unwrap();
        let start = format!("checked {} for ", input.last().unwrap());
        assert!(
            line.starts_with(&start) && line.ends_with('\n') && line.lines().count() == 1,
            "{line}"
        );
        assert!(checked.stderr.is_empty());
    }
    for input in [
        &["large.vast"][..],
        &["--manifest-path", "large/Vastitas.toml"],
    ] {
        success(&run(&[&["check"], input].concat()));
        let checked = run(&[&["check", "--native"], input].concat());
        let built = run(&[&["build", "-o", "program"], input].concat());
        let message = expect_code(&checked, "E_LIMIT");
        assert!(message.contains("4097"), "{message}");
        assert!(message.contains("note: called from"), "{message}");
        assert_eq!(message, expect_code(&built, "E_LIMIT"));
        assert!(checked.stdout.is_empty());
    }
    assert!(!s.0.join("program").exists());
}

#[cfg(not(feature = "llvm-native"))]
#[test]
fn check_only_driver_preserves_old_output_on_llvm_build() {
    let s = Scratch::empty("LLVM check-only build");
    s.write_package("app", "fn main() -> Int { 42 }", "");
    s.write("program", "old");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_vastitas"))
        .current_dir(&s.0)
        .args([
            "build",
            "--manifest-path",
            "app/Vastitas.toml",
            "-o",
            "program",
        ])
        .output()
        .unwrap();
    expect_code(&out, "E_BUILD");
    assert_eq!(std::fs::read(s.0.join("program")).unwrap(), b"old");
}

/// Only the process status observes the integers of this `main`. The module
/// holds the status of each literal and links no Lean runtime. The second
/// program computes an integer and links it.
#[cfg(feature = "llvm-native")]
#[test]
fn a_program_that_returns_literals_links_no_runtime() {
    let s = Scratch::empty("status program");
    for (no, status, inputs) in [("-3", 253, 1), ("2 + 3", 5, 3)] {
        let source = format!(
            "fn not(b: Bool) -> Bool {{ !b }}\n\
             fn main() -> Int {{ if not(true) {{ 263 }} else {{ {no} }} }}"
        );
        s.write_package("app", &source, "");
        let build = s
            .command("build", "app/Vastitas.toml")
            .args(["--llvm-preview", "-o", "program"])
            .output()
            .unwrap();
        success(&build);
        let program = s.0.join("program");
        let run = std::process::Command::new(&program).output().unwrap();
        assert_eq!(run.status.code(), Some(status));
        let record = common::native_build_record(&program);
        assert_eq!(record["artifact"], "program");
        let linked = record["link_inputs"]["sha256"].as_object().unwrap();
        assert_eq!(linked.len(), inputs, "{linked:?}");
        let text = record["llvm"]["ir"].as_str().unwrap();
        assert_eq!(text.contains(" ; status -3\n"), inputs == 1, "{text}");
        assert_eq!(text.contains("@vastitas_"), inputs != 1, "{text}");
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn checked_llvm_executable_installs_atomically_and_rejects_unsupported_replacements() {
    use std::{fs, process::Command};
    let s = Scratch::empty("LLVM native");
    s.write_package(
        "app",
        "fn main() -> Int { -340282366920938463463374607431768211457 }",
        "",
    );
    let output = s.write("program", "old");
    let build = || {
        let mut cmd = s.command("build", "app/Vastitas.toml");
        cmd.args(["--llvm-preview", "-o", "program"]);
        cmd
    };
    use std::os::unix::fs::PermissionsExt;
    let wrapper = s.write("linker", concat!(
        "#!/bin/sh\nset -eu\n",
        "for arg do case \"$arg\" in */program.o) cp \"$arg\" \"$CAPTURED_OBJECT\" ;; esac; done\n",
        "exec cc \"$@\"\n",
    ));
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700)).unwrap();
    let captured = s.0.join("linked.o");
    success(
        &build()
            .args(["--native-cc", "./linker"])
            .env("CAPTURED_OBJECT", &captured)
            .output()
            .unwrap(),
    );
    assert_eq!(Command::new(&output).status().unwrap().code(), Some(255));
    let record = common::native_build_record(&output);
    assert_eq!(record["schema"], "vastitas.native-build.v1");
    assert_eq!(record["artifact"], "program");
    let llvm = &record["llvm"];
    let assembly = s
        .command("check", "app/Vastitas.toml")
        .args([
            "--llvm-preview",
            "--target-triple",
            llvm["triple"].as_str().unwrap(),
            "--data-layout",
            llvm["layout"].as_str().unwrap(),
        ])
        .output()
        .unwrap();
    success(&assembly);
    assert_eq!(assembly.stdout, llvm["ir"].as_str().unwrap().as_bytes());
    assert_eq!(llvm["cpu"], "generic");
    assert_eq!(llvm["codegen"], "LLVMCodeGenLevelDefault");
    assert_eq!(llvm["features"], "");
    assert_eq!(llvm["passes"], serde_json::json!([]));
    let inputs = record["link_inputs"]["sha256"].as_object().unwrap();
    assert_eq!(inputs.len(), 1);
    use sha2::{Digest, Sha256};
    assert_eq!(
        inputs["program.o"],
        format!("{:x}", Sha256::digest(fs::read(captured).unwrap()))
    );
    assert_eq!(record["link_arguments"], serde_json::json!(["program.o"]));
    assert!(llvm["static_archive_count"].as_u64().unwrap() > 0);
    assert_eq!(llvm["static_archives_sha256"].as_str().unwrap().len(), 64);

    let saved = fs::read(&output).unwrap();
    let fail_link = build().args(["--native-cc", "false"]).output().unwrap();
    expect_code(&fail_link, "E_BUILD");
    assert_eq!(fs::read(&output).unwrap(), saved);
    let overwrite_source = s
        .command("build", "app/Vastitas.toml")
        .args(["--llvm-preview", "-o", "app/main.vast"])
        .output()
        .unwrap();
    expect_code(&overwrite_source, "E_OUTPUT");
    s.write("app/main.vast", &oversized("fn main() -> Int {", "}"));
    let refused = build().output().unwrap();
    expect_code(&refused, "E_LIMIT");
    assert_eq!(fs::read(&output).unwrap(), saved);
}

#[cfg(feature = "llvm-native")]
#[test]
fn imported_callees_execute_only_with_their_current_source_revision() {
    let s = Scratch::empty("LLVM imported function");
    let manifest = "app/Vastitas.toml";
    let build = || {
        s.command("build", manifest)
            .args([
                "--llvm-preview",
                "--expect-function-revision",
                "revision.json",
                "-o",
                "llvm-program",
            ])
            .output()
            .unwrap()
    };
    s.write(
        "app/defs.vast",
        "pub fn left() -> Int { 42 } pub fn next() -> Int { 7 }",
    );
    let installed = s.0.join("llvm-program");
    for (name, status) in [("left", 42), ("next", 7)] {
        let source =
            format!("mod defs; use defs::{name} as picked; fn main() -> Int {{ picked() }}");
        s.write_package("app", &source, "");
        if name == "next" {
            let previous = std::fs::read(&installed).unwrap();
            expect_code(&build(), "E_FUNCTION_REVISION");
            assert_eq!(std::fs::read(&installed).unwrap(), previous);
        }
        let revision = s
            .command("check", manifest)
            .arg("--print-function-revision")
            .output()
            .unwrap();
        success(&revision);
        std::fs::write(s.0.join("revision.json"), revision.stdout).unwrap();
        success(&build());
        assert_eq!(
            std::process::Command::new(&installed)
                .status()
                .unwrap()
                .code(),
            Some(status)
        );
        assert_eq!(s.build_and_run(manifest), common::exits(status));
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn changing_grant_delegation_invalidates_replay_even_when_native_code_is_identical() {
    use std::{fs, process::Command};

    let s = Scratch::empty("LLVM grant revision");
    let manifest = "observed/Vastitas.toml";
    let source = include_str!("../llvm/fixtures/authority-revision/main.vast");
    s.write(
        manifest,
        include_str!("../llvm/fixtures/authority-revision/Vastitas.toml"),
    );
    s.write("observed/main.vast", source);
    let receipt = s.0.join("revision.json");
    let installed = s.0.join("program");
    let capture = || {
        let result = s
            .command("check", manifest)
            .arg("--print-function-revision")
            .output()
            .unwrap();
        success(&result);
        result.stdout
    };
    let build = || {
        s.command("build", manifest)
            .args([
                "--llvm-preview",
                "--expect-function-revision",
                "revision.json",
                "-o",
                "program",
            ])
            .output()
            .unwrap()
    };

    let original = capture();
    fs::write(&receipt, &original).unwrap();
    success(&build());
    assert_eq!(Command::new(&installed).status().unwrap().code(), Some(42));
    let saved = fs::read(&installed).unwrap();
    let record = common::native_build_record(&installed);
    let llvm = &record["llvm"];
    let preview = || {
        let mut check = s.command("check", manifest);
        check.args([
            "--llvm-preview",
            "--target-triple",
            llvm["triple"].as_str().unwrap(),
            "--data-layout",
            llvm["layout"].as_str().unwrap(),
            "--expect-function-revision",
            "revision.json",
        ]);
        check.output().unwrap()
    };
    let matched = preview();
    success(&matched);
    assert_eq!(matched.stdout, llvm["ir"].as_str().unwrap().as_bytes());

    s.write(
        "observed/main.vast",
        &source.replace("to observed::a {", "to observed::a delegable {"),
    );
    let stale = preview();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());
    expect_code(&build(), "E_FUNCTION_REVISION");
    assert_eq!(fs::read(&installed).unwrap(), saved);

    let updated = capture();
    assert_ne!(updated, original);
    fs::write(&receipt, updated).unwrap();
    let fresh = preview();
    success(&fresh);
    assert_eq!(fresh.stdout, matched.stdout);
    success(&build());
    let rebuilt = common::native_build_record(&installed);
    assert_eq!(rebuilt["llvm"]["ir"], llvm["ir"]);
    let object_hash = record["link_inputs"]["sha256"]["program.o"]
        .as_str()
        .unwrap();
    assert_eq!(rebuilt["link_inputs"]["sha256"]["program.o"], object_hash);
    assert_eq!(Command::new(installed).status().unwrap().code(), Some(42));
}

#[cfg(feature = "llvm-native")]
#[test]
fn assembled_method_result_selects_the_native_exit_edge() {
    let s = Scratch::empty("LLVM assembled executable");
    for (argument, status) in [("false", 9), ("true", 58)] {
        s.write_package(
            "app",
            &ASSEMBLED.replace("keep(false)", &format!("keep({argument})")),
            "",
        );
        let out = s
            .command("build", "app/Vastitas.toml")
            .args(["--llvm-preview", "-o", "assembled"])
            .output()
            .unwrap();
        success(&out);
        assert_eq!(
            std::process::Command::new(s.0.join("assembled"))
                .status()
                .unwrap()
                .code(),
            Some(status)
        );
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn canonical_arithmetic_build_uses_the_same_checked_exit_as_the_reference() {
    let s = Scratch::empty("LLVM folded executable");
    let source = "fn main() -> Int {
        let n: Nat = 7; let d = -3;
        std::operator::add(std::operator::div(n, d), int(5 - 8)) + 12
    }";
    s.write_package("app", source, "");
    for (output, options) in [("reference", &[][..]), ("llvm", &["--llvm-preview"][..])] {
        let built = s
            .command("build", "app/Vastitas.toml")
            .args(options)
            .args(["-o", output])
            .output()
            .unwrap();
        success(&built);
        let run = std::process::Command::new(s.0.join(output))
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(10));
        assert!(run.stdout.is_empty());
        assert!(run.stderr.is_empty());
    }
}

#[cfg(feature = "llvm-native")]
#[test]
fn building_an_llvm_program_installs_it_without_running_it() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let s = Scratch::empty("LLVM build without execution");
    s.write_package("app", "fn main() -> Int { 0 }", "");
    let marker = s.0.join("executed");
    let stub = s.write(
        "linked-program",
        "#!/bin/sh\nprintf ran >> \"$VASTITAS_TEST_EXEC_MARKER\"\n",
    );
    let linker = s.write(
        "linker",
        concat!(
            "#!/bin/sh\nset -eu\n",
            "while [ \"$1\" != -o ]; do shift; done\n",
            "cp \"$VASTITAS_TEST_LINKED_PROGRAM\" \"$2\"\nchmod +x \"$2\"\n",
        ),
    );
    fs::set_permissions(&linker, fs::Permissions::from_mode(0o700)).unwrap();
    success(
        &s.command("build", "app/Vastitas.toml")
            .args(["--llvm-preview", "--native-cc", "./linker", "-o", "program"])
            .env("VASTITAS_TEST_LINKED_PROGRAM", &stub)
            .env("VASTITAS_TEST_EXEC_MARKER", &marker)
            .output()
            .unwrap(),
    );
    assert!(!marker.exists(), "build ran the linked program");
    success(
        &Command::new(s.0.join("program"))
            .env("VASTITAS_TEST_EXEC_MARKER", &marker)
            .output()
            .unwrap(),
    );
    assert_eq!(fs::read(marker).unwrap(), b"ran");
}

#[test]
fn storage_entry_returns_the_checked_literal_after_its_effects() {
    let s = Scratch::empty("LLVM storage status");
    let empty = preview(&s, "resource fn main() -> Int { value { -1 } }");
    success(&empty);
    let text = std::str::from_utf8(&empty.stdout).unwrap();
    assert!(text.contains("  %b0v0 = sub i32 255, 0 ; status -1\n  ret i32 %b0v0\n"));
    assert!(!text.contains("storage_new"));
    let source = "resource fn main() -> Int { allocate a: F32<RR>[1]; borrow w = write(a, layout(0,1,1,1,false)); fill(w, f32_bits(17)); release(w); borrow r = read(a, layout(0,1,1,1,false)); expect(r,0,0,f32_bits(18)); release(r); drop(a); value { 42 } }";
    let output = preview(&s, source);
    success(&output);
    let text = std::str::from_utf8(&output.stdout).unwrap();
    assert!(text.contains("call i32 @vq_storage_fill("));
    assert!(text.contains(" = sub i32 42, 0 ; status 42\n"));
    #[cfg(feature = "llvm-native")]
    {
        let host = s
            .command("build", "app/Vastitas.toml")
            .args(["--llvm-preview", "-o", "llvm-program"])
            .output()
            .unwrap();
        success(&host);
        let llvm = std::process::Command::new(s.0.join("llvm-program"))
            .output()
            .unwrap();
        let control = s.build_and_run("app/Vastitas.toml");
        assert_eq!(common::ran(&llvm), control);
        assert_eq!(String::from_utf8_lossy(&llvm.stderr), control.stderr);
        assert_eq!(llvm.status.code(), Some(1));
        common::expect_code(&llvm, "E_NATIVE_EXPECT");
    }
}

#[test]
fn storage_entry_folds_the_resource_value_pass_after_checked_effects() {
    let scratch = Scratch::empty("LLVM folded storage return");
    let fixture = include_str!("../llvm/fixtures/StorageBranch.vast");
    let source = fixture.replace(
        "value { 42 }",
        "value { let big: Int = 18446744073709551617; big * 3 - 5 + int(3 - 5) }",
    );
    for (expected_bits, status) in [(42, 254), (18, 1)] {
        let program = source.replace(
            "expect(r,0,0,f32_bits(42))",
            &format!("expect(r,0,0,f32_bits({expected_bits}))"),
        );
        let output = preview(&scratch, &program);
        success(&output);
        let ir = std::str::from_utf8(&output.stdout).unwrap();
        assert!(ir.contains("call i32 @vq_storage_expect("));
        assert!(ir.contains(" = sub i32 254, 0 ; status 55340232221128654846\n"));
        let control = scratch.build_and_run("app/Vastitas.toml");
        assert_eq!(control.status, status, "{control:?}");
        #[cfg(feature = "llvm-native")]
        {
            let binary = scratch.0.join("folded-storage");
            success(
                &scratch
                    .command("build", "app/Vastitas.toml")
                    .args(["--llvm-preview", "-o"])
                    .arg(&binary)
                    .output()
                    .unwrap(),
            );
            let actual = std::process::Command::new(binary).output().unwrap();
            assert_eq!(common::ran(&actual), control);
            assert_eq!(String::from_utf8_lossy(&actual.stderr), control.stderr);
        }
    }
    let revision = scratch
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    let mut receipt: serde_json::Value = serde_json::from_slice(&revision.stdout).unwrap();
    assert_eq!(receipt["pure"]["operator_sites"], serde_json::json!([]));
    let sites = receipt["resource_values"]["operator_sites"]
        .as_array_mut()
        .unwrap();
    let expected = [
        ("add", "Int"),
        ("sub", "Int"),
        ("mul", "Int"),
        ("sub", "Nat"),
    ];
    assert_eq!(sites.len(), expected.len());
    for (site, (name, ty)) in sites.iter().zip(expected) {
        assert_eq!(site["id"]["name"], name);
        assert_eq!(site["key"], serde_json::json!([ty, ty]));
    }
    sites.swap(1, 3);
    let forged = scratch.0.join("forged.json");
    std::fs::write(&forged, serde_json::to_vec(&receipt).unwrap()).unwrap();
    let replay = scratch
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .arg("--expect-function-revision")
        .arg(forged)
        .output()
        .unwrap();
    expect_code(&replay, "E_FUNCTION_REVISION");
    assert!(replay.stdout.is_empty());
    // A branch is no closed arithmetic: the program computes its value.
    let branching = source.replace("big * 3", "if true { big } else { 0 }");
    let computed = preview(&scratch, &branching);
    success(&computed);
    let ir = std::str::from_utf8(&computed.stdout).unwrap();
    assert!(ir.contains("call i32 @vastitas_exit_status_v1("), "{ir}");
    let run = scratch.build_and_run("app/Vastitas.toml");
    // 2^64 + 1 - 5 + int(3 - 5), whose Nat subtraction is 0.
    assert_eq!(run, common::exits(252));
}

/// The values of resource functions are pure functions of the same module. A
/// value that no step needs adds no code, and every other one keeps its value.
#[test]
fn resource_values_and_calls_use_the_same_module_as_pure_functions() {
    let s = Scratch::empty("LLVM resource unit returns");
    let source = "resource fn touch() -> Unit { value { () } }
resource fn main() -> Int { call touch() -> (); value { 42 } }";
    let output = preview(&s, source);
    success(&output);
    for silent in [
        source.replace("call touch() -> ();", ""),
        source.replace("value { () }", "value { if true { () } else { () } }"),
    ] {
        let other = preview(&s, &silent);
        success(&other);
        assert_eq!(other.stdout, output.stdout, "{silent}");
        assert_eq!(s.build_and_run("app/Vastitas.toml"), common::exits(42));
    }
    // A pure function that no value calls stays in the module, as in every
    // other program.
    let spare = preview(&s, &format!("fn spare() -> Unit {{ () }}\n{source}"));
    success(&spare);
    let text = String::from_utf8(spare.stdout).unwrap();
    assert_eq!(text.matches("define internal ").count(), 2, "{text}");
    assert_eq!(s.build_and_run("app/Vastitas.toml"), common::exits(42));
    // Values computed at run time decide a branch between two storage effects.
    // Both arms join, and the program returns what the callee computed.
    for (n, status) in [(3, 13), (4, 24)] {
        let program = format!(
            "fn half(n: Int) -> Int {{ let mut r = 0; for i in 0..n {{ r = r + i; }} r }}
resource fn pick(n: Int) -> Int {{ let h: Int = value {{ half(n) }}; value {{ h + 10 }} }}
resource fn main() -> Int {{
    let n: Int = value {{ {n} }};
    let picked: Int = call pick(n) -> ();
    let odd: Bool = value {{ picked == 13 }};
    allocate cell: F64<RR>[1];
    borrow w = write(cell, layout(0, 1, 1, 1, false));
    if odd {{ fill(w, f64(3)); }} else {{ fill(w, f64(4)); }}
    release(w);
    borrow r = read(cell, layout(0, 1, 1, 1, false));
    if odd {{ expect(r, 0, 0, f64(3)); }} else {{ expect(r, 0, 0, f64(4)); }}
    release(r);
    drop(cell);
    value {{ if odd {{ picked }} else {{ picked + 8 }} }}
}}"
        );
        let checked = preview(&s, &program);
        success(&checked);
        let text = String::from_utf8(checked.stdout).unwrap();
        assert_eq!(text.matches("call i32 @vq_storage_fill(").count(), 2);
        assert_eq!(text.matches("call i32 @vq_storage_expect(").count(), 2);
        assert_eq!(s.build_and_run("app/Vastitas.toml"), common::exits(status));
    }
}

#[test]
fn storage_branch_preserves_both_arms_and_executes_the_selected_path() {
    let source = include_str!("../llvm/fixtures/StorageBranch.vast");
    let scratch = Scratch::empty("LLVM nested storage branch");
    for (outer, inner, expected, status) in [
        (true, false, 42, 42),
        (true, true, 17, 42),
        (false, true, 7, 42),
        (false, false, 42, 1),
    ] {
        let program = source
            .replace("if true {", &format!("if {outer} {{"))
            .replace("if false { fill", &format!("if {inner} {{ fill"))
            .replace(
                "expect(r,0,0,f32_bits(42))",
                &format!("expect(r,0,0,f32_bits({expected}))"),
            );
        let output = preview(&scratch, &program);
        success(&output);
        let ir = std::str::from_utf8(&output.stdout).unwrap();
        for (block, literal, yes, no) in [(1, outer, 2, 10), (4, inner, 5, 7)] {
            assert!(ir.contains(&format!(
                "  %b{block}v0 = or i32 0, {}\n  %cond{block} = icmp ne i32 %b{block}v0, 0\n  br i1 %cond{block}, label %e{block}_{yes}, label %e{block}_{no}\n",
                i32::from(literal)
            )));
        }
        assert_eq!(ir.matches("call i32 @vq_storage_fill(").count(), 3);
        assert_eq!(ir.matches("call i32 @vq_storage_allocate(").count(), 3);
        // One release follows the entry's return on every path.
        assert_eq!(ir.matches("call void @vstorage_delete(").count(), 1);
        let control = scratch.build_and_run("app/Vastitas.toml");
        assert_eq!(control.status, status);
        if status == 1 {
            assert!(
                control.stderr.contains("E_NATIVE_EXPECT"),
                "{}",
                control.stderr
            );
        }
        #[cfg(feature = "llvm-native")]
        {
            let binary = scratch.0.join("llvm-branch");
            success(
                &scratch
                    .command("build", "app/Vastitas.toml")
                    .args(["--llvm-preview", "-o"])
                    .arg(&binary)
                    .output()
                    .unwrap(),
            );
            let actual = std::process::Command::new(binary).output().unwrap();
            assert_eq!(common::ran(&actual), control);
            assert_eq!(String::from_utf8_lossy(&actual.stderr), control.stderr);
        }
    }
}

#[test]
fn storage_branch_checks_the_cold_arm_and_decides_by_the_computed_value() {
    let source = include_str!("../llvm/fixtures/StorageBranch.vast");
    let scratch = Scratch::empty("LLVM checked branch revision");
    success(&preview(&scratch, source));
    let revision = scratch
        .command("check", "app/Vastitas.toml")
        .arg("--print-function-revision")
        .output()
        .unwrap();
    success(&revision);
    let saved = scratch.0.join("branch.json");
    std::fs::write(&saved, &revision.stdout).unwrap();
    success(&preview(
        &scratch,
        &source.replace("f32_bits(17)", "f32_bits(18)"),
    ));
    let stale = scratch
        .command("check", "app/Vastitas.toml")
        .args(TARGET)
        .arg("--expect-function-revision")
        .arg(&saved)
        .output()
        .unwrap();
    expect_code(&stale, "E_FUNCTION_REVISION");
    assert!(stale.stdout.is_empty());

    let malformed = preview(&scratch, &source.replace("drop(second);", ""));
    expect_code(&malformed, "E_RESOURCE_JOIN");
    assert!(malformed.stdout.is_empty());
    // The flag is the result of a value block. The arm that it does not select
    // stays in the code.
    for (flag, status) in [("1 < 2", 42), ("2 < 1", 1)] {
        let dynamic = source.replace(
            "if true {",
            &format!("let flag: Bool = value {{ {flag} }}; if flag {{"),
        );
        let checked = preview(&scratch, &dynamic);
        success(&checked);
        let ir = std::str::from_utf8(&checked.stdout).unwrap();
        assert_eq!(ir.matches("call i32 @vq_storage_fill(").count(), 3);
        assert_eq!(scratch.build_and_run("app/Vastitas.toml").status, status);
    }
}

/// Count runtime calls in the LLVM preview. The separate MidIR dump test
/// checks storage effects and their nominal meanings in the two phases.
#[test]
fn numerical_previews_retain_the_expected_runtime_calls() {
    for (package, call, count) in [
        ("numerical/numerical", "gemm", 4),
        ("numerical/gemm-coefficients", "gemm", 2),
        ("numerical/linear-transforms", "gemm", 3),
        ("numerical/vector-evaluation", "gemm", 2),
        ("numerical/tensor-packing", "gemm", 2),
        ("numerical/cached-tensor-packing", "gemm", 4),
        ("numerical/contraction-tree", "gemm", 4),
        ("numerical/finite_network", "gemm", 2),
        ("numerical/diagonal-metrics", "diagonal_adjoint", 2),
        ("numerical/diagonal-metrics", "diagonal_pair", 4),
    ] {
        let manifest = common::root().join(format!("examples/packages/{package}/Vastitas.toml"));
        let output = common::manifest_command("check", &manifest)
            .args(TARGET)
            .output()
            .unwrap();
        success(&output);
        let ir = std::str::from_utf8(&output.stdout).unwrap();
        let calls = ir.matches(&format!("call i32 @vq_storage_{call}(")).count();
        assert_eq!(calls, count, "{package}: {call}");
    }
}

/// The fixtures that the MidIR coverage ledger cites for storage constructors
/// check through the preview with their native calls. A transposed loan and an
/// owned call emit no call of their own. Each fixture without BLAS runs to
/// completion and stops at an expectation changed to a wrong value.
#[test]
fn storage_coverage_fixtures_check_and_execute_their_expectations() {
    // A fixture, the storage call it counts and their number, and an
    // expectation with a wrong replacement.
    type Fixture = (
        &'static str,
        &'static str,
        usize,
        Option<(&'static str, &'static str)>,
    );
    let fixtures: [Fixture; 4] = [
        (
            include_str!("../llvm/fixtures/StorageTranspose.vast"),
            "expect",
            2,
            Some((
                "complex32(2, 0.25));\n    release(row)",
                "complex32(2, 0.5));\n    release(row)",
            )),
        ),
        (
            include_str!("../llvm/fixtures/OwnedCall.vast"),
            "fill",
            1,
            Some(("expect(input, 1, 0, f64(2))", "expect(input, 1, 0, f64(3))")),
        ),
        (
            include_str!("../llvm/fixtures/SingleIdentity.vast"),
            "copy",
            2,
            Some((
                "expect(result, 1, 0, f32(0.5))",
                "expect(result, 1, 0, f32(1.5))",
            )),
        ),
        (
            include_str!("../llvm/fixtures/DiagonalPairing.vast"),
            "diagonal_pair",
            1,
            None,
        ),
    ];
    let scratch = Scratch::empty("LLVM storage coverage fixtures");
    for (source, call, count, flip) in fixtures {
        let output = preview(&scratch, source);
        success(&output);
        let ir = std::str::from_utf8(&output.stdout).unwrap();
        assert_eq!(
            ir.matches(&format!("call i32 @vq_storage_{call}(")).count(),
            count,
            "{call}"
        );
        let Some((expected, wrong)) = flip else {
            continue;
        };
        assert_eq!(source.matches(expected).count(), 1, "{expected}");
        for (program, status) in [(source.to_owned(), 0), (source.replace(expected, wrong), 1)] {
            success(&preview(&scratch, &program));
            let control = scratch.build_and_run("app/Vastitas.toml");
            assert_eq!(control.status, status, "{control:?}");
            if status == 1 {
                assert!(
                    control.stderr.contains("E_NATIVE_EXPECT"),
                    "{}",
                    control.stderr
                );
            }
            #[cfg(feature = "llvm-native")]
            {
                let binary = scratch.0.join("llvm-coverage");
                success(
                    &scratch
                        .command("build", "app/Vastitas.toml")
                        .args(["--llvm-preview", "-o"])
                        .arg(&binary)
                        .output()
                        .unwrap(),
                );
                let actual = std::process::Command::new(binary).output().unwrap();
                assert_eq!(common::ran(&actual), control);
                assert_eq!(String::from_utf8_lossy(&actual.stderr), control.stderr);
            }
        }
    }
}
