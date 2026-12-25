mod common;

use common::{Scratch, kernel, success};
use serde_json::{Value, json};

const FUNCTIONS: &str = r#"
resource fn choose(flag: Bool, n: Nat, delta: Int, token: Unit)
    returns (data: Owned<F64<RR>, 1> initialized [layout(0, 1, 1, 1, false)]) -> Bool {
    allocate data: F64<RR>[1];
    borrow output = write(data, layout(0, 1, 1, 1, false));
    if flag {
        fill(output, f64_bits(4607182418800017408));
    } else {
        fill(output, f64_bits(4611686018427387904));
    }
    release(output);
    let remainder: Nat = value { n - 123456789012345678901234567890 };
    let selected: Bool = value { if remainder == 0 { flag } else { false } };
    value { selected }
}
resource fn finish(input: Owned<F64<RR>, 1>, seed: Int) -> Int {
    drop(input);
    let next: Int = value { seed + 1 };
    value { next }
}
resource fn identity_unit(token: Unit) -> Unit { value { token } }
"#;

fn source(flag: bool) -> String {
    format!(
        "{FUNCTIONS}
resource fn main() -> Int {{
    let flag: Bool = value {{ {flag} }};
    let n: Nat = value {{ 123456789012345678901234567889 }};
    let seed: Int = value {{ 40 }};
    let token: Unit = value {{ () }};
    let selected: Bool = call choose(flag, n, seed, token) -> (data);
    borrow input = read(data, layout(0, 1, 1, 1, false));
    if selected {{
        expect(input, 0, 0, f64_bits(4607182418800017408));
    }} else {{
        expect(input, 0, 0, f64_bits(4611686018427387904));
    }}
    release(input);
    let answer: Int = call finish(data, seed) -> ();
    let done: Unit = call identity_unit(token) -> ();
    value {{ answer + 1 }}
}}
"
    )
}

fn fixture(source: &str) -> Scratch {
    let scratch = Scratch::empty("resource value flow");
    scratch.write(
        "Vastitas.toml",
        "[package]\nedition = \"2026\"\nname = \"resource_values\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n",
    );
    scratch.write("main.vast", source);
    scratch
}

fn check(scratch: &Scratch) -> std::process::Output {
    common::manifest_command("check", scratch.0.join("Vastitas.toml"))
        .output()
        .unwrap()
}

fn request(scratch: &Scratch) -> Value {
    common::captured_wire(
        common::manifest_command("check", scratch.0.join("Vastitas.toml")),
        common::CURRENT_PROTOCOL,
    )
}

fn functions(raw: &Value) -> &Value {
    &raw["packages"][0]["modules"][0]["resource_functions"]
}

#[track_caller]
fn rejected(source: &str, code: &str) {
    let output = check(&fixture(source));
    assert!(
        !output.status.success(),
        "accepted invalid source: {source}"
    );
    common::expect_code(&output, code);
}

#[test]
fn parser_preserves_scalar_names_types_both_branches_and_old_literal_form() {
    let source = source(false).replace(
        "let answer: Int = call finish",
        "if true {} else {}\nlet answer: Int = call finish",
    );
    let raw = request(&fixture(&source));
    assert_eq!(raw["version"], common::CURRENT_PROTOCOL);
    let functions = functions(&raw);
    for (index, ty) in ["Bool", "Nat", "Int", "Unit"].iter().enumerate() {
        assert_eq!(functions[0]["parameters"][index]["kind"], "value");
        assert_eq!(functions[0]["parameters"][index]["type"]["name"], *ty);
    }
    assert_eq!(functions[0]["body"][2]["kind"], "branch_value");
    assert_eq!(functions[0]["body"][2]["condition"], "flag");
    assert_eq!(functions[0]["body"][2]["yes"].as_array().unwrap().len(), 1);
    assert_eq!(functions[0]["body"][2]["no"].as_array().unwrap().len(), 1);
    let main = &functions[3];
    assert_eq!(main["body"][0]["kind"], "value");
    assert_eq!(main["body"][4]["kind"], "call_value");
    assert_eq!(main["body"][4]["value"], "selected");
    assert_eq!(main["body"][4]["callee"], "choose");
    assert_eq!(
        main["body"][4]["arguments"],
        json!(["flag", "n", "seed", "token"])
    );
    assert_eq!(main["body"][4]["results"], json!(["data"]));
    assert_eq!(main["body"][8]["kind"], "branch");
    assert_eq!(main["body"][8]["condition"], true);
    let span = &main["body"][4]["span"];
    let line = span["line"].as_u64().unwrap() as usize;
    let column = span["column"].as_u64().unwrap() as usize;
    let start = source
        .split_inclusive('\n')
        .take(line - 1)
        .map(str::len)
        .sum::<usize>()
        + column
        - 1;
    // Byte offsets are global across the manifest and module inputs, whereas
    // line/column remain local to this source file.
    let length = (span["end"].as_u64().unwrap() - span["start"].as_u64().unwrap()) as usize;
    assert_eq!(
        &source[start..start + length],
        "let selected: Bool = call choose(flag, n, seed, token) -> (data);"
    );
}

#[test]
fn discarded_legacy_pair_result_remains_valid_but_cannot_be_captured() {
    let source = "resource fn pair_result() -> Pair<Int> { value { pair(20, 22) } }
resource fn main() -> Int {
    call pair_result() -> ();
    value { 42 }
}";
    success(&check(&fixture(source)));
    rejected(
        &source.replace(
            "call pair_result() -> ();",
            "let result: Pair<Int> = call pair_result() -> ();",
        ),
        "E_RESOURCE_VALUE",
    );
}

#[test]
fn scalar_fragments_preserve_cross_module_calls_and_capture_free_lambdas() {
    let main = "mod helpers;
use helpers::compute;
use helpers::natural;
resource fn main() -> Int {
    let initial: Nat = value { 123456789012345678901234567890 };
    let n: Nat = call natural(initial) -> ();
    let flag: Bool = value { false };
    let result: Int = call compute(n, flag) -> ();
    value { result }
}";
    let helpers = "fn increment(input: Int) -> Int { input + 1 }
pub resource fn natural(input: Nat) -> Nat {
    value { input - 123456789012345678901234567849 }
}
pub resource fn compute(n: Nat, flag: Bool) -> Int {
    let converted: Int = value { int(n) };
    if flag {
        let local: Int = value { increment(converted) };
    } else {
        let local: Int = value { converted };
    }
    value {
        let identity: Fn<Int, Int> = fn(x: Int) -> Int { x };
        identity(increment(converted))
    }
}";
    let scratch = fixture(main);
    scratch.write("helpers.vast", helpers);
    success(&check(&scratch));
    let raw = request(&scratch);
    let emitted = kernel(raw, "check-entry");
    assert_eq!(emitted["ok"], true, "{emitted}");
    // increment(int(123456789012345678901234567890 - 123456789012345678901234567849))
    assert_eq!(scratch.build_and_run("Vastitas.toml"), common::exits(42));
    for invalid in [
        helpers.replace("pub resource fn", "resource fn"),
        helpers.replace("increment(converted)", "missing(converted)"),
        helpers.replace("fn(x: Int) -> Int { x }", "fn(x: Int) -> Int { converted }"),
        helpers.replace("value { increment(converted) }", "value { true }"),
    ] {
        scratch.write("helpers.vast", &invalid);
        let output = check(&scratch);
        assert!(!output.status.success(), "accepted {invalid}");
    }
}

#[test]
fn scalar_calls_and_runtime_bool_branches_execute_with_owned_results() {
    for flag in [false, true] {
        let scratch = fixture(&source(flag));
        success(&check(&scratch));
        let raw = request(&scratch);
        let emitted = common::renderer_model(&raw);
        assert_eq!(emitted["ok"], true, "{emitted}");
        let emitted_source = emitted["lean_source"].as_str().unwrap();
        assert_eq!(emitted_source.matches("allocate arena").count(), 1);
        assert_eq!(emitted_source.matches("fill arena").count(), 2);
        assert!(!emitted_source.contains("copy arena"));
        assert_eq!(scratch.build_and_run("Vastitas.toml"), common::exits(42));
    }
    // A demanded scalar result cannot report success after its actual callee
    // has failed, even though that result's pure Core fragment is well typed.
    let failing = source(false).replace(
        "release(output);",
        "release(output);\nborrow inspect = read(data, layout(0, 1, 1, 1, false));\nexpect(inspect, 0, 0, f64_bits(0));\nrelease(inspect);",
    );
    let run = fixture(&failing).check_build_and_run("Vastitas.toml");
    assert_eq!((run.status, run.stdout.as_str()), (1, ""));
    assert!(run.stderr.contains("E_NATIVE_EXPECT"), "{}", run.stderr);
}

#[test]
fn scalar_value_flow_rejects_captures_types_scope_leaks_and_untaken_errors() {
    let valid = source(false);
    for (from, to, code) in [
        (
            "let seed: Int = value { 40 };",
            "let seed: Int = value { true };",
            "E_TYPE",
        ),
        (
            "let selected: Bool = call choose",
            "let selected: Int = call choose",
            // The later Bool branch is diagnosed first; the binding is also rejected.
            "E_RESOURCE_VALUE",
        ),
        (
            "choose(flag, n, seed, token)",
            "choose(seed, n, seed, token)",
            "E_RESOURCE_VALUE",
        ),
        ("if selected {", "if seed {", "E_RESOURCE_VALUE"),
        ("value { answer + 1 }", "value { data }", "E_NAME"),
        (
            "let seed: Int = value { 40 };",
            "let seed: Int = value { let f: Fn<Int, Int> = fn(x: Int) -> Int { if flag { x } else { 0 } }; f(40) };",
            "E_CAPTURE",
        ),
        (
            "if selected {",
            "if selected { let local: Int = value { 1 };",
            "E_NAME",
        ),
    ] {
        let mut changed = common::checked_replace(&valid, from, to);
        if to.contains("let local") {
            changed = common::checked_replace(&changed, "value { answer + 1 }", "value { local }");
        }
        rejected(&changed, code);
    }
    // The condition is false at run time; its true arm still needs independent
    // scalar and resource acceptance, including an unused local pure fragment.
    rejected(
        &valid.replace(
            "if selected {",
            "if selected { let invalid: Int = value { true };",
        ),
        "E_TYPE",
    );
    rejected(
        &valid.replace("fill(output, f64_bits(4607182418800017408));", ""),
        "E_RESOURCE_TYPE",
    );
    rejected(
        &valid.replace("let seed: Int", "let flag: Int"),
        "E_DUPLICATE",
    );
}

/// Asserts that `source` is rejected and that its first diagnostic line is
/// `expected` (`CODE: message prefix`) at the first occurrence of `marker` in
/// `main.vast`, with no wire error and no manifest position.
#[track_caller]
fn rejected_at(source: &str, marker: &str, expected: &str) {
    let output = check(&fixture(source));
    let stderr = common::expect_code(&output, expected.split(':').next().unwrap());
    let before = &source[..source.find(marker).expect("marker")];
    let line = before.matches('\n').count() + 1;
    let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
    let first = stderr.lines().next().unwrap();
    assert!(
        first.contains(&format!("main.vast:{line}:{column}: {expected}")),
        "expected {expected} at {line}:{column}\n{stderr}"
    );
    assert!(!stderr.contains("E_PROTOCOL"), "{stderr}");
    assert!(!stderr.contains("Vastitas.toml:"), "{stderr}");
}

/// The wire carries only `Nat`, `Int`, `Bool`, `Unit`, `Pair<Nat>` and
/// `Pair<Int>` in the scalar positions of a resource function. Another type
/// there is a diagnostic at the type (#702). It used to reach the kernel's
/// decoder and come back as `E_PROTOCOL` at the first character of the
/// manifest.
#[test]
fn scalar_positions_report_other_types_at_the_type() {
    const VALUE: &str = "E_RESOURCE_VALUE: resource values require Nat, Int, Bool or Unit";
    const RESULT: &str =
        "E_TYPE: resource result types require Nat, Int, Bool, Unit, Pair<Nat>, or Pair<Int>";
    const PARAMETER: &str = "E_TYPE: resource parameters require Nat/Int/Bool/Unit values";
    for ty in [
        "Fn<Int, Int>",
        "Fn<(Int, Bool), Fn<Int, Int>>",
        "Scheme",
        "CInfScheme",
        "Point<X, Base(QQ)>",
        "Morphism<X, Y>",
        "Pointed<Scheme, QQ>",
        "Object<Domain, Marker>",
        "Family<X>",
        "profile::Family<X, 2>",
    ] {
        let binding = format!(
            "resource fn main() -> Int {{\n    let bound: {ty} = value {{ 1 }};\n    value {{ 42 }}\n}}\n"
        );
        rejected_at(&binding, ty, VALUE);
        let call = format!(
            "resource fn callee() -> Int {{ value {{ 1 }} }}\nresource fn main() -> Int {{\n    let bound: {ty} = call callee() -> ();\n    value {{ 42 }}\n}}\n"
        );
        rejected_at(&call, ty, VALUE);
        let result = format!(
            "resource fn helper() -> {ty} {{\n    value {{ 1 }}\n}}\nfn main() -> Int {{ 42 }}\n"
        );
        rejected_at(&result, ty, RESULT);
    }
    // A type closer may touch the `=` of the binding.
    rejected_at(
        "resource fn main() -> Int {\n    let bound: Fn<Int, Int>= value { 1 };\n    value { 42 }\n}\n",
        "Fn<Int, Int>",
        VALUE,
    );
    // A scalar name can begin an indexed path, in a parameter too.
    for ty in ["Nat::Family<X>", "Unit::Family<X>"] {
        let parameter = format!(
            "resource fn helper(x: {ty}) -> Int {{ value {{ 1 }} }}\nfn main() -> Int {{ 42 }}\n"
        );
        rejected_at(&parameter, ty, PARAMETER);
        let binding = format!(
            "resource fn main() -> Int {{\n    let bound: {ty} = value {{ 1 }};\n    value {{ 42 }}\n}}\n"
        );
        rejected_at(&binding, ty, VALUE);
    }
    // Every type that the decoder admits still checks through the kernel.
    for (ty, value) in [
        ("Nat", "1"),
        ("Int", "1"),
        ("Bool", "true"),
        ("Unit", "()"),
        ("Pair<Nat>", "let a: Nat = 1; let b: Nat = 2; pair(a, b)"),
        ("Pair<Int>", "pair(1, 2)"),
    ] {
        let result = format!(
            "resource fn helper() -> {ty} {{ value {{ {value} }} }}\nresource fn main() -> Int {{\n    call helper() -> ();\n    value {{ 42 }}\n}}\n"
        );
        success(&check(&fixture(&result)));
        let binding = format!(
            "resource fn main() -> Int {{\n    let bound: {ty} = value {{ {value} }};\n    value {{ 42 }}\n}}\n"
        );
        if ty.starts_with("Pair") {
            // The kernel decides where a pair is valid: not in a binding.
            rejected_at(&binding, "let bound", VALUE);
        } else {
            success(&check(&fixture(&binding)));
        }
    }
}

#[test]
fn forged_value_wire_cannot_bypass_scalar_audits() {
    let raw = request(&fixture(&source(false)));
    let accepted = kernel(&raw, "check");
    assert_eq!(accepted["ok"], true, "{accepted}");
    let base = "/packages/0/modules/0/resource_functions";
    for (path, value, code) in [
        (
            "/0/parameters/0/type",
            json!({"kind":"pair","element":"Int"}),
            "E_RESOURCE_VALUE",
        ),
        (
            "/0/parameters/0/type",
            json!({"kind":"function","params":[],"return_type":{"kind":"named","name":"Bool"}}),
            "E_PROTOCOL",
        ),
        (
            "/3/body/4/type",
            json!({"kind":"named","name":"Int"}),
            "E_RESOURCE_VALUE",
        ),
        // The frontend sends no other type in a scalar position (#702); the
        // decoder still refuses one in a binding, a call binding and a result.
        (
            "/3/body/0/type",
            json!({"kind":"function","params":[],"return_type":{"kind":"named","name":"Bool"}}),
            "E_PROTOCOL",
        ),
        (
            "/3/body/4/type",
            json!({"kind":"named","name":"Scheme"}),
            "E_PROTOCOL",
        ),
        (
            "/3/value_type",
            json!({"kind":"function","params":[],"return_type":{"kind":"named","name":"Int"}}),
            "E_PROTOCOL",
        ),
        ("/3/body/6/condition", json!("seed"), "E_RESOURCE_VALUE"),
        (
            "/3/body/0/body/result",
            json!({"kind":"variable","name":"data","span":functions(&raw)[3]["body"][0]["body"]["result"]["span"]}),
            "E_NAME",
        ),
        ("/0/body/2/yes", json!([]), "E_RESOURCE_TYPE"),
    ] {
        let mut forged = raw.clone();
        *forged.pointer_mut(&format!("{base}{path}")).unwrap() = value;
        let response = kernel(forged, "check-entry");
        common::assert_wire_rejected(&response, code);
    }
    for (path, key, value) in [
        ("/3/body/0", "checked", json!(true)),
        ("/3/body/4", "target", json!(0)),
        ("/3/body/6", "condition", json!(false)),
    ] {
        let mut forged = raw.clone();
        forged.pointer_mut(&format!("{base}{path}")).unwrap()[key] = value;
        let response = kernel(forged, "check-entry");
        assert_eq!(response["ok"], false, "accepted {path}/{key}: {response}");
        common::assert_wire_rejected(&response, "E_PROTOCOL");
    }
    let mut deep = raw.clone();
    let mut expression = functions(&raw)[3]["body"][0]["body"]["result"].clone();
    let span = expression["span"].clone();
    let limits: Value =
        serde_json::from_str(include_str!("../lean-kernel/compiler-limits.json")).unwrap();
    for _ in 0..limits["sourceNesting"].as_u64().unwrap() {
        expression = json!({"kind":"unary", "op":"!", "operand":expression, "span":span});
    }
    *deep
        .pointer_mut(&format!("{base}/3/body/0/body/result"))
        .unwrap() = expression;
    let response = kernel(deep, "check-entry");
    common::assert_wire_rejected(&response, "E_PROTOCOL");
    assert!(
        response["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("IR nesting exceeds"),
        "{response}"
    );
    assert!(response.get("lean_source").is_none());
}

const RECURSION: &str = "resource fn leaf(n: Nat) -> Nat { value { n } }
resource fn ping(n: Nat) -> Nat {
    let m: Nat = call pong(n) -> ();
    value { m }
}
resource fn pong(n: Nat) -> Nat {
    let m: Nat = call leaf(n) -> ();
    value { m }
}
resource fn main() -> Int {
    let n: Nat = value { 1 };
    let m: Nat = call ping(n) -> ();
    value { 42 }
}";

// #557: E_RESOURCE_RECURSION on the public CLI and v8 wire paths, not only in
// the internal FunctionRegression fixture.
#[test]
fn public_resource_function_recursion_is_rejected_directly_mutually_and_unused() {
    success(&check(&fixture(RECURSION)));
    let mutual = common::checked_replace(RECURSION, "call leaf(n)", "call ping(n)");
    let direct = common::checked_replace(RECURSION, "call pong(n)", "call ping(n)");
    // An uncalled body is still audited.
    let unused = format!(
        "{RECURSION}\nresource fn unused(n: Nat) -> Nat {{\n    let m: Nat = call unused(n) -> ();\n    value {{ m }}\n}}"
    );
    for source in [&mutual, &direct, &unused] {
        let output = check(&fixture(source));
        let error = common::expect_code(&output, "E_RESOURCE_RECURSION");
        assert!(
            error.contains("resource functions cannot recurse"),
            "{error}"
        );
    }
    let raw = request(&fixture(RECURSION));
    assert_eq!(raw["version"], common::CURRENT_PROTOCOL);
    assert_eq!(kernel(&raw, "check")["ok"], true);
    for (caller, callee) in [("ping", "ping"), ("pong", "ping")] {
        let mut forged = raw.clone();
        let call = forged["packages"][0]["modules"][0]["resource_functions"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|function| function["name"] == caller)
            .unwrap()["body"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|statement| statement["kind"] == "call_value")
            .unwrap();
        call["callee"] = json!(callee);
        common::assert_wire_rejected(&kernel(forged, "check-entry"), "E_RESOURCE_RECURSION");
    }
}

/// The generated signature of pure fragment `index` and the arguments of its
/// one call in `main`.
fn fragment(lean: &str, index: usize) -> (usize, Vec<String>) {
    let name = format!("f_{index}");
    let signature = lean
        .lines()
        .find(|line| line.starts_with(&format!("def {name} ")))
        .unwrap_or_else(|| panic!("no fragment {name}:\n{lean}"));
    let call = format!("VastitasGenerated.{name}");
    // The call of `f_5` is not a prefix of a call of `f_51`.
    let rest = lean
        .lines()
        .find_map(|line| {
            let (_, rest) = line.split_once(&call)?;
            (!rest.starts_with(|c: char| c.is_ascii_digit())).then_some(rest)
        })
        .unwrap_or_else(|| panic!("no call of {name}:\n{lean}"));
    // The terminal call stands inside the exit status (#836), so its
    // arguments end at the first `)`.
    let arguments = rest
        .split(')')
        .next()
        .unwrap()
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    (signature.matches("(v_").count(), arguments)
}

/// A `value` block becomes a function of the scalar bindings that it names,
/// in binding order, and its call passes exactly those (#797). Every visible
/// scalar binding used to be a parameter of every fragment, so independent
/// constants grew the generated source quadratically.
#[test]
fn value_fragments_take_only_the_scalar_bindings_they_name() {
    let source = "resource fn main() -> Int {
    let a: Int = value { 1 };
    let b: Int = value { 2 };
    let unused: Int = value { 3 };
    let c: Int = value { if a == 1 { b } else { 0 } };
    let d: Int = value { let local: Int = b; local + a };
    value { c + d }
}
";
    let scratch = fixture(source);
    let emitted = common::renderer_model(request(&scratch));
    assert_eq!(emitted["ok"], true, "{emitted}");
    let lean = emitted["lean_source"].as_str().unwrap();
    let value = |index: usize| format!("resourceValue_{index}");
    for index in 0..3 {
        assert_eq!(fragment(lean, index), (0, vec![]), "{lean}");
    }
    // The branch and the block name `a` and `b`, in binding order; the
    // terminal block names `c` and `d`. `unused` is passed to nothing.
    assert_eq!(fragment(lean, 3), (2, vec![value(0), value(1)]), "{lean}");
    assert_eq!(fragment(lean, 4), (2, vec![value(0), value(1)]), "{lean}");
    assert_eq!(fragment(lean, 5), (2, vec![value(3), value(4)]), "{lean}");
    assert_eq!(scratch.build_and_run("Vastitas.toml"), common::exits(5));

    // Independent constants: no fragment takes a parameter, and the source
    // grows linearly. 512 of them generated 4,477,420 bytes before, and 1,600
    // exceeded the elaboration budget.
    let constants = |count: usize| {
        let body: String = (0..count)
            .map(|i| format!("    let s{i}: Int = value {{ {i} }};\n"))
            .collect();
        format!("resource fn main() -> Int {{\n{body}    value {{ 42 }}\n}}\n")
    };
    let emitted = common::renderer_model(request(&fixture(&constants(512))));
    assert_eq!(emitted["ok"], true, "{emitted}");
    let lean = emitted["lean_source"].as_str().unwrap();
    for index in [0, 255, 511, 512] {
        assert_eq!(fragment(lean, index), (0, vec![]));
    }
    assert!(lean.len() < 100_000, "{} bytes", lean.len());
    success(&check(&fixture(&constants(1600))));
}

#[test]
fn resource_values_calls_and_final_blocks_replay_in_their_owning_function() {
    let source = source(true);
    let wire = request(&fixture(&source));
    let original = kernel(&wire, "check");
    assert_eq!(original["ok"], true, "{original}");
    for (written, changed) in [
        ("seed + 1", "seed - 1"),
        ("let next: Int", "let next: Nat"),
        ("let next: Int", "let seed: Int"),
        ("value { next }", "value { seed }"),
        ("seed: Int = value { 40 }", "seed: Int = value { 41 }"),
        ("call choose(", "call finish("),
        ("call finish(data, seed)", "call finish(seed, data)"),
        ("token) -> (data)", "token) -> (seed)"),
        ("value { answer + 1 }", "value { answer + 2 }"),
    ] {
        let replacement = source.replacen(written, changed, 1);
        assert_ne!(source, replacement);
        assert_eq!(source.len(), replacement.len());
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(replacement);
        for mode in ["check", "check-entry", "function-revision"] {
            let rejected = kernel(&stale, mode);
            common::assert_wire_rejected(&rejected, "E_RESOURCE_SOURCE");
            let line = rejected["diagnostics"][0]["span"]["line"].as_u64().unwrap() as usize;
            assert!(replacement.lines().nth(line - 1).unwrap().contains(changed));
        }
    }

    let source = source.replace("call finish(data, seed)", "call finish(data, seed,)");
    let genuine = kernel(request(&fixture(&source)), "check");
    assert_eq!(genuine["ok"], true, "{genuine}");
}

#[test]
fn changing_the_storage_entry_result_requires_new_checked_bytes() {
    let package = common::example_package(
        "physical storage result",
        "examples/packages/numerical/gemm-coefficients",
        &[],
    );
    let source = include_str!("../examples/packages/numerical/gemm-coefficients/main.vast");
    let changed = source.replace("value { 0 }", "value { 7 }");
    assert_ne!(source, changed);
    let original = package.captured("Vastitas.toml", common::CURRENT_PROTOCOL);
    let checked = |input: &Value, mode| {
        common::kernel_with_args(input, &[mode, "x86_64-unknown-linux-gnu", "e-p:64:64"])
    };
    let before = checked(&original, "llvm-check");
    assert_eq!(before["ok"], true, "{before}");
    for physical in [
        source.replace("main() -> Int", "main() -> Nat"),
        changed.clone(),
    ] {
        assert_ne!(physical, source);
        let mut stale = original.clone();
        stale["root_source"]["text"] = json!(physical);
        for mode in ["llvm-check", "llvm-build"] {
            let rejected = checked(&stale, mode);
            common::assert_wire_rejected(&rejected, "E_RESOURCE_SOURCE");
            assert!(rejected.get("llvm").is_none());
        }
    }
    package.write("main.vast", &changed);
    let after = checked(
        &package.captured("Vastitas.toml", common::CURRENT_PROTOCOL),
        "llvm-check",
    );
    assert_eq!(after["ok"], true, "{after}");
    let bytes = before["llvm"]["ir"].as_str().unwrap();
    let result = |n: u8| format!(" = sub i32 {n}, 0 ; status {n}\n");
    assert_eq!(bytes.matches(&result(0)).count(), 1);
    assert_eq!(
        after["llvm"]["ir"].as_str().unwrap(),
        bytes.replace(&result(0), &result(7))
    );
}

#[test]
fn resource_signatures_match_the_physical_parameters_and_return_ports() {
    let source = source(true).replace(
        "resource fn main()",
        "resource fn unused(input: Owned<F32<CC>, 0001> initialized [],) returns() -> Unit { drop(input); value { () } }\nresource fn main()",
    );
    let wire = request(&fixture(&source));
    let genuine = kernel(&wire, "check");
    assert_eq!(genuine["ok"], true, "{genuine}");
    for (written, changed) in [
        ("main() -> Int", "main() -> Nat"),
        ("n: Nat, delta: Int", "n: Int, delta: Nat"),
        ("returns (data:", "returns (date:"),
        ("1> initialized [layout(0,", "1> initialized [layout(8,"),
        ("unused(input:", "unused(other:"),
        ("Owned<F32<CC>, 0001>", "Owned<F32<RR>, 0001>"),
        ("Owned<F32<CC>, 0001>", "Owned<F32<CC>, 0010>"),
    ] {
        let replacement = source.replacen(written, changed, 1);
        assert_ne!(source, replacement);
        assert_eq!(source.len(), replacement.len());
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(replacement);
        for args in [
            vec!["check"],
            vec!["check-entry"],
            vec!["function-revision"],
            vec!["llvm-check", "x86_64-unknown-linux-gnu", "e-p:64:64"],
            vec!["llvm-build", "x86_64-unknown-linux-gnu", "e-p:64:64"],
        ] {
            let response = common::kernel_with_args(&stale, &args);
            common::assert_wire_rejected(&response, "E_RESOURCE_SOURCE");
            let line = response["diagnostics"][0]["span"]["line"].as_u64().unwrap() as usize;
            assert!(replacement.lines().nth(line - 1).unwrap().contains(changed));
            assert!(response.get("llvm").is_none());
        }
    }

    let mut misplaced = wire;
    let span = &mut misplaced["packages"][0]["modules"][0]["resource_functions"][0]["parameters"]
        [0]["span"];
    span["end"] = json!(span["end"].as_u64().unwrap() - 1);
    common::assert_wire_rejected(&kernel(misplaced, "check"), "E_RESOURCE_SOURCE");
}

#[test]
fn even_empty_resource_branches_replay_their_guard_and_position() {
    let text = "resource fn main() -> Int {\n    let flag: Bool = value { true };\n    if flag { if true {} else {} } else {}\n    value { 0 }\n}\n";
    let wire = request(&fixture(text));
    assert_eq!(kernel(&wire, "check")["ok"], true);
    for (written, changed) in [("if flag", "if true"), ("if true", "if flag")] {
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(text.replacen(written, changed, 1));
        let response = kernel(&stale, "check");
        common::assert_wire_rejected(&response, "E_RESOURCE_SOURCE");
        assert_eq!(response["diagnostics"][0]["span"]["line"], 3);
    }
    let mut omitted = wire;
    omitted["packages"][0]["modules"][0]["resource_functions"][0]["body"][1]["yes"] = json!([]);
    common::assert_wire_rejected(&kernel(omitted, "check"), "E_RESOURCE_SOURCE");
}

#[test]
fn resource_branch_lengths_include_trailing_source_statements_in_each_arm() {
    let text = "resource fn main() -> Int {
    let flag: Bool = value { true };
    if flag {
        if true { //AAA
        } else { //BBB
        }
        //CCC
    } else { //DDD
    }
    value { 0 }
}";
    let wire = request(&fixture(text));
    assert_eq!(kernel(&wire, "check")["ok"], true);
    for (comment, guard_line) in [("//AAA", 4), ("//BBB", 4), ("//CCC", 3), ("//DDD", 3)] {
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(text.replace(comment, "oops;"));
        for args in [
            vec!["check"],
            vec!["check-entry"],
            vec!["function-revision"],
            vec!["llvm-check", "x86_64-unknown-linux-gnu", "e-p:64:64"],
            vec!["llvm-build", "x86_64-unknown-linux-gnu", "e-p:64:64"],
        ] {
            let response = common::kernel_with_args(&stale, &args);
            common::assert_wire_rejected(&response, "E_RESOURCE_SOURCE");
            assert_eq!(response["diagnostics"][0]["span"]["line"], guard_line);
            assert!(response.get("llvm").is_none());
        }
    }
}

/// The wire of `examples/packages/storage/resource-values`.
/// `VastitasOracle.StageValidationRegression` runs it through the public LLVM
/// check and validates each stage of its entry against the storage calls.
const EXAMPLE: &str = "examples/packages/storage/resource-values/Vastitas.toml";
const EXAMPLE_WIRE: &str = "tests/fixtures/resource-values.wire.json";

#[test]
fn the_stage_validation_wire_fixture_is_current() {
    let request = common::captured_wire(
        common::manifest_command("check", common::root().join(EXAMPLE)),
        common::CURRENT_PROTOCOL,
    );
    // The request names its files by package labels, so it holds no trace of
    // the checkout's location (#1046).
    let text = format!("{}\n", serde_json::to_string_pretty(&request).unwrap());
    assert!(!text.contains(common::root().to_str().unwrap()));
    let path = common::root().join(EXAMPLE_WIRE);
    if common::regenerate_fixture("VASTITAS_UPDATE_EMIT_FIXTURES") {
        std::fs::write(&path, &text).unwrap();
    }
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        text,
        "regenerate with VASTITAS_UPDATE_EMIT_FIXTURES=1 cargo test --test resource_value_source"
    );
}
