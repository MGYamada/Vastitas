//! Scalars `F32<RR>` and `F64<RR>` at the public commands (ADR 0003): results
//! against the IEEE 754 arithmetic of the host, the instructions of the module
//! and of the executable, rejected programs and changed requests. The Lean
//! regression `VastitasPublicTest.ScalarFloatRegression` changes the Core and
//! the LLVM text.
mod common;

use common::{CURRENT_PROTOCOL, Scratch, assert_wire_rejected, exits, expect_code, kernel, ran};
use serde_json::{Value, json};
use std::process::Command;

const MANIFEST: &str = "app/Vastitas.toml";

fn project(source: &str) -> Scratch {
    let s = Scratch::empty("scalar float");
    s.copy_sources(&common::root().join("monad"), "monad", &[]);
    s.copy_stdlib(&["src/category"], &[]);
    s.write_package("app", source, r#"monad = { path = "../monad" }"#);
    s
}

/// The bit patterns whose pairs the differential test takes: zeros, ones,
/// neighbours of a tie, subnormal and extreme values, and a fixed pseudorandom
/// sequence over all exponents.
fn samples(width: u32, fraction: u32) -> Vec<u64> {
    let sign = 1u64 << (width - 1);
    let one = ((1u64 << (width - fraction - 2)) - 1) << fraction;
    let infinity = ((1u64 << (width - fraction - 1)) - 1) << fraction;
    let mut bits = vec![
        0,
        1,
        (1 << fraction) - 1,
        1 << fraction,
        one,
        one + 1,
        one - 1,
        one + (1 << (fraction - 1)),
        infinity - 1,
    ];
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    while bits.len() < 24 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let magnitude = state >> (65 - width);
        if magnitude < infinity {
            bits.push(magnitude);
        }
    }
    let negative: Vec<u64> = bits.iter().map(|b| b | sign).collect();
    bits.extend(negative);
    bits
}

/// The checks of one width. The host computes each expected value. Each value
/// meets the ones at the distances `steps`: two halves stay within the limit
/// on the size of one module.
macro_rules! differential {
    ($type:ty, $name:literal, $width:literal, $fraction:literal, $steps:expr) => {{
        let literal = |x: $type| {
            // The shortest decimal that rounds to `x`, with an exponent.
            let text = format!("{:e}", x.abs());
            if x.is_sign_negative() { format!("(-{text})") } else { text }
        };
        let same = |call: String, x: $type| {
            if x.is_nan() {
                format!("nan({call})")
            } else if x.is_infinite() {
                format!("{call} == {}", if x > 0.0 { "huge()" } else { "-huge()" })
            } else {
                format!("{call} == {}", literal(x))
            }
        };
        let values: Vec<$type> = samples($width, $fraction)
            .into_iter()
            .map(|b| <$type>::from_bits(b as _))
            .collect();
        let mut checks = Vec::new();
        for (i, &a) in values.iter().enumerate() {
            for step in $steps {
                let b = values[(i + step) % values.len()];
                let (x, y) = (literal(a), literal(b));
                let quotient = if b == 0.0 { a * b } else { a / b };
                checks.push(same(format!("sum({x}, {y})"), a + b));
                checks.push(same(format!("difference({x}, {y})"), a - b));
                checks.push(same(format!("product({x}, {y})"), a * b));
                checks.push(same(format!("quotient({x}, {y})"), quotient));
                let order = [a == b, a != b, a < b, a <= b, a > b, a >= b];
                let mask: i32 = order.iter().enumerate().map(|(k, &holds)| i32::from(holds) << k).sum();
                checks.push(format!("order({x}, {y}) == {mask}"));
            }
        }
        let mut source = String::from("use monad::float;\n");
        for (name, op) in [("sum", "+"), ("difference", "-"), ("product", "*"), ("quotient", "/")] {
            source += &format!("fn {name}(a: T, b: T) -> T {{ float NativeFast {{ a {op} b }} }}\n");
        }
        source += "fn huge() -> T { float NativeFast { let x: T = 1e38; let y = x * x; y * y * y * y * y } }
fn nan(x: T) -> Bool { float NativeFast { x != x && !(x == x) && !(x <= x) } }
fn bit(holds: Bool, weight: Int) -> Int { if holds { weight } else { 0 } }
fn order(a: T, b: T) -> Int {
    float NativeFast { bit(a == b, 1) + bit(a != b, 2) + bit(a < b, 4) + bit(a <= b, 8) + bit(a > b, 16) + bit(a >= b, 32) }
}\n";
        let groups: Vec<_> = checks.chunks(40).collect();
        for (i, group) in groups.iter().enumerate() {
            source += &format!("fn group{i}() -> Int {{ float NativeFast {{\n    let mut wrong = 0;\n");
            for check in *group {
                source += &format!("    if !({check}) {{ wrong = wrong + 1; }}\n");
            }
            source += "    wrong\n} }\n";
        }
        source += "fn main() -> Int {\n    let mut wrong = 0;\n";
        for i in 0..groups.len() {
            source += &format!("    wrong = wrong + group{i}();\n");
        }
        source += "    println!(wrong);\n    if wrong == 0 { 0 } else { 1 }\n}\n";
        (checks.len(), source.replace("T)", &format!("{})", $name)).replace("T,", &format!("{},", $name))
            .replace("-> T ", &format!("-> {} ", $name)).replace("x: T ", &format!("x: {} ", $name)))
    }};
}

fn agrees_with_the_host((checks, source): (usize, String)) {
    assert!(checks > 700, "{checks}");
    let output = project(&source).build_and_run(MANIFEST);
    let expected = common::Run {
        stdout: "0\n".into(),
        ..exits(0)
    };
    assert_eq!(output, expected);
}

#[test]
fn binary64_operations_equal_the_host_on_every_sampled_pair() {
    agrees_with_the_host(differential!(f64, "F64<RR>", 64, 52, [0, 1, 7]));
    agrees_with_the_host(differential!(f64, "F64<RR>", 64, 52, [19, 24, 31]));
}

#[test]
fn binary32_operations_equal_the_host_on_every_sampled_pair() {
    agrees_with_the_host(differential!(f32, "F32<RR>", 32, 23, [0, 1, 7]));
    agrees_with_the_host(differential!(f32, "F32<RR>", 32, 23, [19, 24, 31]));
}

/// Each function of the program in the executable, with its instructions.
fn machine_code(program: &std::path::Path) -> Vec<String> {
    let output = Command::new("objdump").arg("-d").arg(program).output();
    let text =
        String::from_utf8(output.expect("objdump disassembles the executable").stdout).unwrap();
    let mut functions: Vec<String> = Vec::new();
    let mut inside = false;
    for line in text.lines() {
        if line.ends_with(">:") {
            inside = line.contains("vq_f");
            if inside {
                functions.push(String::new());
            }
        } else if inside {
            functions.last_mut().unwrap().push_str(line);
            functions.last_mut().unwrap().push('\n');
        }
    }
    functions
}

/// `a * x + b` with a product whose exact value lies below the last place. A
/// fused operation would return that part.
#[test]
fn a_product_is_rounded_before_the_sum() {
    let s = project(
        "use monad::float;
fn wide(a: F64<RR>, x: F64<RR>, b: F64<RR>) -> F64<RR> { float NativeFast { a * x + b } }
fn narrow(a: F32<RR>, x: F32<RR>, b: F32<RR>) -> F32<RR> { float NativeFast { b - a * x } }
fn main() -> Int {
    float NativeFast {
        let a = 0x1.0000002p0;
        let b: F32<RR> = 0x1.0008p0;
        if wide(a, a, -0x1.0000004p0) == 0.0 && narrow(b, b, 0x1.001p0) == 0.0 { 0 } else { 1 }
    }
}",
    );
    let a = f64::from_bits(0x3ff0_0000_0200_0000);
    assert_eq!(a * a - (1.0 + 2f64.powi(-26)), 0.0);
    assert_ne!(a.mul_add(a, -(1.0 + 2f64.powi(-26))), 0.0);
    let output = s
        .command("build", MANIFEST)
        .args(["-o", "program"])
        .output()
        .unwrap();
    common::success(&output);
    let program = s.0.join("program");
    assert_eq!(ran(&Command::new(&program).output().unwrap()), exits(0));
    let functions = machine_code(&program);
    let count = |names: &[&str]| {
        let mut found = 0;
        for function in &functions {
            found += function
                .split_whitespace()
                .filter(|word| names.contains(word))
                .count();
        }
        found
    };
    // One product, one sum or difference, in each of the two functions.
    assert!(
        count(&["fmul", "mulsd", "mulss", "vmulsd", "vmulss"]) >= 2,
        "{functions:?}"
    );
    let fused = ["fmadd", "fmsub", "fnmadd", "fnmsub", "fmla", "fmls"];
    for function in &functions {
        assert!(
            !fused.iter().any(|name| function.contains(name)),
            "{function}"
        );
    }
}

/// The modeled module has the five instructions of the ADR and no flag,
/// intrinsic or attribute on them.
#[test]
fn the_module_holds_only_the_admitted_floating_instructions() {
    let manifest = common::root().join("examples/packages/float/Vastitas.toml");
    let output = common::manifest_command("check", &manifest)
        .args(["--llvm-preview", "--target-triple", "aarch64-apple-darwin"])
        .args(["--data-layout", "e-m:o-i64:64-n32:64-S128"])
        .output()
        .unwrap();
    common::success(&output);
    let text = String::from_utf8(output.stdout).unwrap();
    let mut seen = std::collections::BTreeSet::new();
    for line in text
        .lines()
        .filter(|l| l.contains("float") || l.contains("double"))
    {
        let operation = line
            .split_once(" = ")
            .map_or(line, |(_, right)| right)
            .trim();
        let mut words = operation.split(' ');
        let name = words.next().unwrap();
        let next = words.next().unwrap_or("");
        match name {
            "fadd" | "fsub" | "fmul" | "fdiv" => {
                assert!(matches!(next, "float" | "double"), "{line}");
                seen.insert(name);
            }
            "fcmp" => {
                assert!(
                    matches!(next, "oeq" | "une" | "olt" | "ole" | "ogt" | "oge"),
                    "{line}"
                );
                assert!(matches!(words.next(), Some("float" | "double")), "{line}");
                seen.insert(name);
            }
            "bitcast" | "select" | "phi" | "ret" | "define" => {}
            "call" => assert!(operation.contains(" @vq_f"), "{line}"),
            _ => panic!("{line}"),
        }
    }
    assert_eq!(seen.len(), 5, "{seen:?}");
    for word in [
        "fast",
        "contract",
        "llvm.",
        "denormal",
        "strictfp",
        "unsafe-fp-math",
        "fneg",
        "frem",
    ] {
        assert!(!text.contains(word), "{word}");
    }
}

#[test]
fn operators_need_the_block_and_operands_of_one_type() {
    let outside = "write `float NativeFast { … }` around the expression";
    let cases: &[(&str, &str, &str)] = &[
        (
            "fn f(a: F64<RR>) -> F64<RR> { a + a }",
            "E_OPERATOR",
            outside,
        ),
        ("fn f(a: F32<RR>) -> Bool { a < a }", "E_OPERATOR", outside),
        ("fn f(a: F64<RR>) -> F64<RR> { -a }", "E_TYPE", outside),
        (
            "fn f(a: F64<RR>) -> F64<RR> { float NativeFast { float::bind(a, fn(x: F64<RR>) -> F64<RR> { x + x }) } }",
            "E_OPERATOR",
            outside,
        ),
        (
            "fn f(a: F64<RR>) -> F64<RR> { float NativeFast { std::operator::add(a, a) } }",
            "E_OPERATOR",
            "`std::operator::add` is an operator of `Nat` and `Int`",
        ),
        (
            "fn f(a: F64<RR>, b: F32<RR>) -> F64<RR> { float NativeFast { a + b } }",
            "E_TYPE",
            "expected F64<RR>, found F32<RR>",
        ),
        (
            "fn f(a: F64<RR>, n: Int) -> F64<RR> { float NativeFast { a * n } }",
            "E_TYPE",
            "expected F64<RR>, found Int",
        ),
        (
            "fn f(a: F64<RR>) -> Bool { float NativeFast { a == 0 } }",
            "E_TYPE",
            "a floating-point literal has a point or an exponent",
        ),
        (
            "fn f() -> Int { 1.5 }",
            "E_TYPE",
            "expected Int, found F64<RR>",
        ),
        (
            "fn f() -> F32<RR> { 1e39 }",
            "E_LITERAL",
            "too large for F32<RR>",
        ),
        (
            "fn f() -> F64<RR> { 1.5f64 }",
            "E_LITERAL",
            "without a type suffix",
        ),
        ("fn f() -> F64<RR> { .5 }", "E_LITERAL", "write `0.5`"),
        (
            "fn f(a: F64<CC>) -> Int { 0 }",
            "E_UNSUPPORTED",
            "only in a resource buffer",
        ),
        (
            "fn f(a: F64<QQ>) -> Int { 0 }",
            "E_TYPE",
            "must be RR or CC",
        ),
        (
            "fn f(a: F64<RR>) -> F64<RR> { float Strict { a } }",
            "E_UNSUPPORTED",
            "not an executable profile",
        ),
        (
            "use monad::newmath;\nfn f(a: F64<RR>) -> F64<RR> { float NativeFast { newmath 3 { a } } }",
            "E_UNSUPPORTED",
            "do not nest",
        ),
        (
            "use monad::newmath;\nfn f(a: F64<RR>) -> F64<RR> { newmath 3 { float NativeFast { a } } }",
            "E_UNSUPPORTED",
            "do not nest",
        ),
        (
            "fn f(a: F64<RR>) -> Int { let p = pair(a, a); 0 }",
            "E_TYPE",
            "Nat or Int",
        ),
    ];
    let s = project("");
    for (function, code, text) in cases {
        s.write(
            "app/main.vast",
            &format!("use monad::float;\n{function}\nfn main() -> Int {{ 0 }}\n"),
        );
        let message = expect_code(&s.check_manifest(MANIFEST), code);
        assert!(message.contains(text), "{function}: {message}");
    }
    s.write("app/main.vast", "fn main() -> Int { println!(1.5); 0 }");
    let message = expect_code(&s.check_manifest(MANIFEST), "E_TYPE");
    assert!(
        message.contains("cannot display a value of type F64<RR>"),
        "{message}"
    );
}

/// The kernel reads the literals and the block again from the source text.
#[test]
fn a_changed_literal_operator_or_block_does_not_match_its_source() {
    let s = project(
        "use monad::float; fn unused(operand: F64<RR>) -> Int { 0 } fn kept(value: F64<RR>) -> F64<RR> { float NativeFast { value } } fn main() -> Int { let x: F64<RR> = float NativeFast { 1.5 + 2.5 }; 0 }",
    );
    let original = s.captured(MANIFEST, CURRENT_PROTOCOL);
    assert_eq!(kernel(&original, "check")["ok"], true);
    let text = original.to_string();
    assert!(text.contains(r#""kind":"float""#), "{text}");
    for (found, fields, code) in [
        (
            json!({"kind": "float"}),
            json!({"value": "1.25"}),
            "E_FUNCTION_SOURCE",
        ),
        (
            json!({"kind": "float"}),
            json!({"value": "1.50"}),
            "E_FUNCTION_SOURCE",
        ),
        (
            json!({"kind": "float"}),
            json!({"kind": "integer", "value": "15"}),
            "E_TYPE",
        ),
        (
            json!({"kind": "binary", "op": "+"}),
            json!({"op": "-"}),
            "E_FUNCTION_SOURCE",
        ),
        (
            json!({"kind": "representation"}),
            json!({"format": "F16"}),
            "E_PROTOCOL",
        ),
        (
            json!({"kind": "representation"}),
            json!({"target": "CC"}),
            "E_PROTOCOL",
        ),
        (
            json!({"name": "operand"}),
            json!({"ty": {"kind": "representation", "format": "F32", "target": "RR"}}),
            "E_FUNCTION_SOURCE",
        ),
    ] {
        let mut bad = original.clone();
        assert!(change(&mut bad, &found, &fields), "{fields}");
        for mode in ["check", "check-entry", "function-revision"] {
            assert_wire_rejected(&kernel(&bad, mode), code);
        }
    }
    // The marker of a block decides whether its operators have a meaning. It
    // must stand in the request exactly where the source has a block.
    for (operator, code) in [
        (Some("binary"), "E_OPERATOR"),
        (Some("unary"), "E_TYPE"),
        (None, "E_FUNCTION_SOURCE"),
    ] {
        let mut bad = original.clone();
        let marker = drop_marker(&mut bad, operator).unwrap();
        assert_wire_rejected(&kernel(&bad, "check"), code);
        let mut bad = original.clone();
        assert!(add_marker(&mut bad, &marker));
        assert_wire_rejected(&kernel(&bad, "check"), "E_NAME");
    }
}

/// An integer of the source that a request calls a floating-point literal would
/// be rounded, and here change the result of a comparison.
#[test]
fn an_integer_of_the_source_is_no_floating_point_literal() {
    let s = project(
        "use monad::float; fn main() -> Int { let same: Bool = float NativeFast { 9007199254740993 == 9007199254740992 }; if same { 1 } else { 0 } }",
    );
    let original = s.captured(MANIFEST, CURRENT_PROTOCOL);
    assert_eq!(kernel(&original, "check")["ok"], true);
    let mut bad = original.clone();
    for value in ["9007199254740993", "9007199254740992"] {
        let integer = json!({"kind": "integer", "value": value});
        assert!(change(&mut bad, &integer, &json!({"kind": "float"})));
    }
    for mode in ["check", "check-entry", "function-revision"] {
        assert_wire_rejected(&kernel(&bad, mode), "E_LITERAL");
    }
}

/// Set the fields of the first record that has the fields `found`.
fn change(value: &mut Value, found: &Value, fields: &Value) -> bool {
    let found_here = |value: &Value| {
        let mut expected = found.as_object().unwrap().iter();
        expected.all(|(field, old)| value.get(field) == Some(old))
    };
    if found_here(value) {
        for (field, new) in fields.as_object().unwrap() {
            value[field] = new.clone();
        }
        return true;
    }
    match value {
        Value::Array(items) => items.iter_mut().any(|v| change(v, found, fields)),
        Value::Object(items) => items.values_mut().any(|v| change(v, found, fields)),
        _ => false,
    }
}

/// Remove the statement that marks the first `float` block whose only operators
/// are of the kind, or the first one without an operator.
fn drop_marker(value: &mut Value, operator: Option<&str>) -> Option<Value> {
    let text = value.to_string();
    let operators = ["binary", "unary"].map(|kind| text.contains(&format!(r#""kind":"{kind}""#)));
    if let Some(statements) = value.get_mut("statements").and_then(Value::as_array_mut)
        && let Some(at) = statements
            .iter()
            .position(|s| s["name"].as_str().is_some_and(|n| n.starts_with("$float_")))
        && operators == ["binary", "unary"].map(|kind| operator == Some(kind))
    {
        return Some(statements.remove(at));
    }
    match value {
        Value::Array(items) => items.iter_mut().find_map(|v| drop_marker(v, operator)),
        Value::Object(items) => items.values_mut().find_map(|v| drop_marker(v, operator)),
        _ => None,
    }
}

/// Put the statement at the start of the first block that has none.
fn add_marker(value: &mut Value, marker: &Value) -> bool {
    if let Some(statements) = value.get_mut("statements").and_then(Value::as_array_mut)
        && statements.is_empty()
    {
        statements.push(marker.clone());
        return true;
    }
    match value {
        Value::Array(items) => items.iter_mut().any(|v| add_marker(v, marker)),
        Value::Object(items) => items.values_mut().any(|v| add_marker(v, marker)),
        _ => false,
    }
}
