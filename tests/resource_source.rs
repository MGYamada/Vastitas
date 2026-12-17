mod common;
use common::{Scratch, cli, kernel, success};
use serde_json::{Value, json};
use std::process::Command;

const MAIN: &str = include_str!("../examples/packages/storage/storage/app/src/main.vast");
const OPERATIONS: &str =
    include_str!("../examples/packages/storage/storage/buffers/src/operations/mod.vast");

fn fixture(main: &str, operations: &str) -> Scratch {
    let s = Scratch::empty("resource source");
    s.write(
        "app/Vastitas.toml",
        include_str!("../examples/packages/storage/storage/app/Vastitas.toml"),
    );
    s.write("app/src/main.vast", main);
    s.write(
        "buffers/Vastitas.toml",
        include_str!("../examples/packages/storage/storage/buffers/Vastitas.toml"),
    );
    s.write(
        "buffers/src/lib.vast",
        include_str!("../examples/packages/storage/storage/buffers/src/lib.vast"),
    );
    s.write("buffers/src/operations/mod.vast", operations);
    s
}
fn check(s: &Scratch) -> std::process::Output {
    common::manifest_command("check", s.0.join("app/Vastitas.toml"))
        .output()
        .unwrap()
}
fn request(s: &Scratch) -> Value {
    common::captured_wire(
        common::manifest_command("check", s.0.join("app/Vastitas.toml")),
        common::CURRENT_PROTOCOL,
    )
}
fn module(raw: &Value, name: &str, path: Value) -> String {
    let package = raw["packages"]
        .as_array()
        .unwrap()
        .iter()
        .position(|p| p["name"] == name)
        .unwrap();
    let index = raw["packages"][package]["modules"]
        .as_array()
        .unwrap()
        .iter()
        .position(|m| m["path"] == path)
        .unwrap();
    format!("/packages/{package}/modules/{index}")
}
fn rejected(main: &str, operations: &str, code: &str) {
    let output = check(&fixture(main, operations));
    assert!(!output.status.success(), "accepted {main}\n{operations}");
    common::expect_code(&output, code);
}

const SELF_COPY: &str = "resource fn main() -> Int {
    allocate data: F64<RR>[12];
    borrow w = write(data, layout(8, 2, 3, 4, false));
    fill(w, f64_bits(4607182418800017408));
    release(w);
    borrow l = read_write(data, layout(8, 2, 3, 4, true));
    copy(l, l);
    expect(l, 2, 1, f64_bits(4607182418800017408));
    release(l);
    drop(data);
    value { 0 }
}";

#[test]
fn edition_2026_storage_requires_an_explicit_supported_representation() {
    for (element, marker, code) in [
        ("F64", "F64", "E_TYPE"),
        ("Complex<F64>", "Complex", "E_TYPE"),
        ("F32<QQ>", "QQ", "E_TYPE"),
        ("F32<X>", "X", "E_TYPE"),
        ("F64<QQ>", "QQ", "E_TYPE"),
        ("F64<X>", "X", "E_TYPE"),
    ] {
        let line = format!("  allocate buf: {element}[1];");
        let source =
            format!("resource fn main() -> Int {{\n{line}\n  drop(buf); value {{ 42 }}\n}}");
        let fixture = fixture(&source, OPERATIONS);
        let message = common::expect_code(&check(&fixture), code);
        assert!(
            message.contains(&format!(
                "main.vast:2:{}: {code}",
                line.find(marker).unwrap() + 1
            )),
            "{message}"
        );
        let output = fixture.write("kept", "previous artifact");
        let build = cli()
            .args(["build", "--manifest-path"])
            .arg(fixture.0.join("app/Vastitas.toml"))
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap();
        common::expect_code(&build, code);
        assert_eq!(
            std::fs::read_to_string(output).unwrap(),
            "previous artifact"
        );
    }
    // A caller cannot reinterpret complex storage as a real view.
    let source = "resource fn consume(buf: Read<F64<RR>, 1, 1>) -> Unit { value { () } }
      resource fn main() -> Int { allocate x: F64<CC>[1];
        borrow w = write(x, layout(0,1,1,1,false)); fill(w, complex(1.0,2.0)); release(w);
        borrow r = read(x, layout(0,1,1,1,false)); call consume(r) -> (); release(r); drop(x); value { 0 } }";
    rejected(source, OPERATIONS, "E_RESOURCE_TYPE");
}

#[test]
fn exact_payload_spellings_emit_identical_bits_and_execute_without_blas() {
    let source = r#"resource fn main() -> Int {
    allocate data: F64<RR>[6];
    borrow w = write(data, layout(0, 6, 1, 6, false));
    fill(w, f64(1.5));
    store(w, 1, 0, f64(-0.25));
    store(w, 2, 0, f64(0x1p-1074));
    store(w, 3, 0, f64(0x1.fffffffffffffp1023));
    store(w, 4, 0, f64_bits(9223372036854775808));
    store(w, 5, 0, f64_bits(9221120237041090626));
    release(w);
    borrow r = read(data, layout(0, 6, 1, 6, false));
    expect(r, 0, 0, f64_bits(4609434218613702656));
    expect(r, 1, 0, f64_bits(13821547256400052224));
    expect(r, 2, 0, f64_bits(1));
    expect(r, 3, 0, f64_bits(9218868437227405311));
    expect(r, 4, 0, f64_bits(9223372036854775808));
    expect(r, 5, 0, f64_bits(9221120237041090626));
    release(r); drop(data);
    allocate complex_data: F64<CC>[1];
    borrow init = write(complex_data, layout(0, 1, 1, 1, false));
    fill(init, complex(0X1P+0, -2.0)); release(init);
    borrow result = read(complex_data, layout(0, 1, 1, 1, false));
    expect(result, 0, 0, complex(1., -0x1p1)); release(result); drop(complex_data);
    let extent: Nat = value { 1 };
    runtime_allocate dynamic_data: F64<RR>[extent] runtime_layout(extent, extent, extent, false);
    runtime_borrow dynamic_init = write(dynamic_data);
    runtime_fill(dynamic_init, f64(0.5)); runtime_release(dynamic_init);
    runtime_borrow dynamic_read = read(dynamic_data);
    runtime_expect(dynamic_read, 0, 0, f64_bits(4602678819172646912));
    runtime_release(dynamic_read); runtime_drop(dynamic_data);
    value { 42 }
}"#;
    let s = fixture(source, OPERATIONS);
    success(&check(&s));
    let mut raw = request(&s);
    assert_eq!(raw["version"], common::CURRENT_PROTOCOL);
    for (written, altered) in [
        ("f64(-0.25)", "f64(-0.50)"),
        ("f64(0x1p-1074)", "f64(0x1p-1073)"),
        ("complex(1., -0x1p1)", "complex(1., +0x1p1)"),
        (
            "runtime_fill(dynamic_init, f64(0.5))",
            "runtime_fill(dynamic_init, f64(0.1))",
        ),
        (
            "runtime_expect(dynamic_read, 0, 0,",
            "runtime_expect(dynamic_read, 0, 1,",
        ),
    ] {
        let mut changed = raw.clone();
        changed["root_source"]["text"] = json!(common::checked_replace(source, written, altered));
        for mode in ["check", "emit"] {
            common::assert_wire_rejected(&kernel(&changed, mode), "E_RESOURCE_SOURCE");
        }
    }
    let emitted = kernel(&raw, "emit");
    assert_eq!(emitted["ok"], true, "{emitted}");
    assert_eq!(emitted["numerical_runtime"], false);
    let root = module(&raw, "storage_example", json!([]));
    let body = raw
        .pointer(&format!("{root}/resource_functions/0/body"))
        .unwrap()
        .as_array()
        .unwrap();
    let allocations: Vec<_> = body
        .iter()
        .filter(|statement| statement["action"]["op"] == "allocate")
        .map(|statement| &statement["action"]["scalar"])
        .collect();
    assert_eq!(
        allocations,
        [&json!("f64"), &json!("complex_f64"), &json!("f64")]
    );
    for (fabricated, code) in [
        ("f16", "E_PROTOCOL"),
        ("complex_f128", "E_PROTOCOL"),
        ("f32", "E_RESOURCE_TYPE"),
        ("complex_f32", "E_RESOURCE_TYPE"),
    ] {
        let mut changed = raw.clone();
        *changed
            .pointer_mut(&format!("{root}/resource_functions/0/body/0/action/scalar"))
            .unwrap() = json!(fabricated);
        for mode in ["check", "emit"] {
            common::assert_wire_rejected(&kernel(&changed, mode), code);
        }
    }
    success(
        &cli()
            .args(["build", "--manifest-path"])
            .arg(s.0.join("app/Vastitas.toml"))
            .arg("-o")
            .arg(s.0.join("program"))
            .output()
            .unwrap(),
    );
    let result = Command::new(s.0.join("program")).output().unwrap();
    assert_eq!(common::ran(&result), common::exits(42));
    let explicit = source
        .replace("f64(1.5)", "f64_bits(4609434218613702656)")
        .replace("f64(0.5)", "f64_bits(4602678819172646912)")
        .replace("f64(-0.25)", "f64_bits(13821547256400052224)")
        .replace("f64(0x1p-1074)", "f64_bits(1)")
        .replace(
            "f64(0x1.fffffffffffffp1023)",
            "f64_bits(9218868437227405311)",
        )
        .replace(
            "complex(0X1P+0, -2.0)",
            "complex_bits(4607182418800017408, 13835058055282163712)",
        )
        .replace(
            "complex(1., -0x1p1)",
            "complex_bits(4607182418800017408, 13835058055282163712)",
        );
    s.write("app/src/main.vast", &explicit);
    let mut bits = request(&s);
    assert_eq!(raw["root_source"]["text"].take(), source);
    assert_eq!(bits["root_source"]["text"].take(), explicit);
    common::remove_spans(&mut raw);
    common::remove_spans(&mut bits);
    assert_eq!(raw, bits, "both spellings must lower to the same payload");
}

#[test]
fn binary32_payloads_preserve_bits_and_use_the_selected_element_width() {
    let source = r#"resource fn main() -> Int {
        allocate x: F32<RR>[4];
        borrow w = write(x, layout(4, 2, 1, 2, false));
        fill(w, f32(0x1p-149)); store(w, 1, 0, f32_bits(2147483648)); release(w);
        borrow r = read(x, layout(4, 2, 1, 2, false));
        expect(r, 0, 0, f32_bits(1)); expect(r, 1, 0, f32_bits(2147483648)); release(r);
        drop(x);
        allocate z: F32<CC>[3];
        borrow a = write(z, layout(8, 2, 1, 2, false));
        fill(a, complex32(-1.5, 0.25)); store(a, 1, 0, complex32_bits(2139095106, 1)); release(a);
        borrow b = read(z, layout(8, 2, 1, 2, false));
        expect(b, 0, 0, complex32_bits(3217031168, 1048576000));
        expect(b, 1, 0, complex32_bits(2139095106, 1)); release(b); drop(z);
        value { 42 }
    }"#;
    let s = fixture(source, OPERATIONS);
    assert_eq!(
        s.check_build_and_run("app/Vastitas.toml"),
        common::exits(42)
    );
    let raw = request(&s);
    let root = module(&raw, "storage_example", json!([]));
    for (kind, field) in [("f32", "bits"), ("complex_f32", "imaginary")] {
        let mut forged = raw.clone();
        let value = forged
            .pointer_mut(&format!("{root}/resource_functions/0/body"))
            .unwrap()
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .filter_map(|statement| statement.get_mut("action")?.get_mut("value"))
            .find(|v| v["kind"] == kind)
            .unwrap();
        value[field] = json!(1u64 << 32);
        for mode in ["check", "emit"] {
            common::assert_wire_rejected(&kernel(&forged, mode), "E_PROTOCOL");
        }
    }
    for spelling in [
        "f32(16777217)",
        "f32(0x1p-150)",
        "f32(-0)",
        "f32_bits(4294967296)",
    ] {
        s.write(
            "app/src/main.vast",
            &source.replace("f32(0x1p-149)", spelling),
        );
        common::expect_code(&check(&s), "E_RESOURCE_LITERAL");
    }
    s.write(
        "app/src/main.vast",
        &source.replace("allocate z: F32<CC>", "allocate z: F64<RR>"),
    );
    common::expect_code(&check(&s), "E_RESOURCE_TYPE");
}

#[test]
fn binary32_diagnostics_name_usable_payloads_of_the_requested_precision() {
    for (scalar, literal, expected, replacement) in [
        (
            "RR",
            "f32(-0)",
            "f32_bits(2147483648)",
            "f32_bits(2147483648)",
        ),
        (
            "CC",
            "complex32(-0, 1)",
            "complex32_bits",
            "complex32_bits(2147483648, 1065353216)",
        ),
        (
            "CC",
            "complex32(1, -0.0)",
            "complex32_bits",
            "complex32_bits(1065353216, 2147483648)",
        ),
        (
            "RR",
            "f32(0.1)",
            "f32(0x1.999998p-4) and f32(0x1.99999ap-4)",
            "f32(0x1.99999ap-4)",
        ),
        (
            "CC",
            "complex32(1, -0.1)",
            "-0x1.99999ap-4 and -0x1.999998p-4",
            "complex32(1, -0x1.999998p-4)",
        ),
        ("RR", "f32(0x1p-1075)", "binary32", "f32(0x1p-149)"),
        (
            "RR",
            "f32(1e1000)",
            "finite binary32",
            "f32(0x1.fffffep127)",
        ),
    ] {
        let program = format!(
            "resource fn main() -> Int {{
            allocate x: F32<{scalar}>[1];
            borrow w = write(x, layout(0, 1, 1, 1, false));
            fill(w, {literal}); release(w); drop(x); value {{ 0 }} }}"
        );
        let s = fixture(&program, OPERATIONS);
        let output = check(&s);
        common::expect_code(&output, "E_RESOURCE_LITERAL");
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            error.contains(expected) && !error.contains("binary64"),
            "{error}"
        );
        if literal.contains("-0") && !literal.contains("-0.1") {
            assert!(error.contains("2147483648"), "{error}");
        }
        s.write("app/src/main.vast", &program.replace(literal, replacement));
        success(&check(&s));
    }
}

#[test]
fn inexact_payloads_report_the_literal_and_preserve_existing_outputs() {
    for (payload, fragment, message) in [
        (
            "f64(0.1)",
            "0.1",
            "adjacent values are f64(0x1.9999999999999p-4) and f64(0x1.999999999999ap-4)",
        ),
        ("f64(-0.0)", "-0.0", "signed zero"),
        ("f64(0x1p-1075)", "0x1p-1075", "subnormal precision"),
        ("f64(0x1p1024)", "0x1p1024", "finite binary64"),
        (
            "f64(9007199254740993)",
            "9007199254740993",
            "not exactly representable",
        ),
        ("complex(1.0, 0.1)", "0.1", "not exactly representable"),
        ("f64(NaN)", "NaN", "explicit bits"),
        ("f64(1.5f64)", "1.5f64", "without suffixes"),
    ] {
        let line = format!("    fill(w, {payload});");
        let source = format!(
            "resource fn main() -> Int {{\n    // 日本語\n    allocate data: F64<RR>[1];\n    borrow w = write(data, layout(0, 1, 1, 1, false));\n{line}\n    release(w); drop(data); value {{ 0 }}\n}}"
        );
        let s = fixture(&source, OPERATIONS);
        s.write("program", "preserve this output");
        let location = format!(
            "main.vast:5:{}: E_RESOURCE_LITERAL:",
            line.find(fragment).unwrap() + 1
        );
        for mode in ["check", "build"] {
            let mut c = cli();
            c.args([mode, "--manifest-path"])
                .arg(s.0.join("app/Vastitas.toml"));
            if mode == "build" {
                c.arg("-o").arg(s.0.join("program"));
            }
            let output = c.output().unwrap();
            assert!(!output.status.success());
            let error = String::from_utf8_lossy(&output.stderr);
            assert!(
                error.contains(&location) && error.contains(message),
                "{payload}: {error}"
            );
            assert_eq!(
                std::fs::read(s.0.join("program")).unwrap(),
                b"preserve this output"
            );
        }
    }
    // Payload syntax does not add pure floating values, sizes or a new IR tag.
    rejected(
        "resource fn main() -> Int { value { f64(1.5) } }",
        OPERATIONS,
        "E_UNSUPPORTED",
    );
    rejected(
        "resource fn main() -> Int { allocate x: F64<RR>[1.0]; drop(x); value { 0 } }",
        OPERATIONS,
        "E_PARSE",
    );
    let s = fixture(
        &SELF_COPY.replace("f64_bits(4607182418800017408)", "f64(1.0)"),
        OPERATIONS,
    );
    let mut raw = request(&s);
    let root = module(&raw, "storage_example", json!([]));
    raw.pointer_mut(&format!("{root}/resource_functions/0/body/2/action/value"))
        .unwrap()["bits"] = json!("0x1p0");
    common::assert_rejected(raw, "E_PROTOCOL");
}

const COMPLEX_BOUNDARIES: &str = "resource fn main() -> Int {
    allocate data: F64<CC>[8];
    borrow init = write(data, layout(0, 8, 1, 8, false));
    fill(init, complex_bits(4607182418800017408, 4611686018427387904));
    store(init, 1, 0, complex_bits(4613937818241073152, 4616189618054758400));
    release(init);
    borrow parent = read_write(data, layout(0, 8, 1, 8, false));
    borrow first = read(parent, layout(0, 1, 1, 1, false));
    expect(first, 0, 0, complex_bits(4607182418800017408, 4611686018427387904));
    release(first);
    borrow padded = read(parent, layout(16, 1, 2, 3, true));
    expect(padded, 0, 0, complex_bits(4613937818241073152, 4616189618054758400));
    expect(padded, 1, 0, complex_bits(4607182418800017408, 4611686018427387904));
    release(padded);
    borrow empty = read(parent, layout(8, 0, 1, 1, false));
    release(empty);
    release(parent);
    drop(data);
    allocate real: F64<RR>[2];
    borrow real_write = write(real, layout(8, 1, 1, 1, false));
    fill(real_write, f64_bits(4607182418800017408));
    release(real_write);
    borrow real_read = read(real, layout(8, 1, 1, 1, false));
    expect(real_read, 0, 0, f64_bits(4607182418800017408));
    release(real_read);
    drop(real);
    value { 42 }
}";

#[test]
fn complex_views_preserve_elements_through_source_wire_and_native_execution() {
    let s = fixture(COMPLEX_BOUNDARIES, OPERATIONS);
    success(&check(&s));
    let raw = request(&s);
    assert_eq!(kernel(&raw, "emit")["ok"], true);
    success(
        &cli()
            .args(["build", "--manifest-path"])
            .arg(s.0.join("app/Vastitas.toml"))
            .arg("-o")
            .arg(s.0.join("program"))
            .output()
            .unwrap(),
    );
    let result = Command::new(s.0.join("program")).output().unwrap();
    assert_eq!(common::ran(&result), common::exits(42));
    for layout in ["layout(0, 1, 1, 1, false)", "layout(16, 1, 2, 3, true)"] {
        let invalid = COMPLEX_BOUNDARIES.replace(
            layout,
            &layout.replacen(
                if layout.starts_with("layout(16,") {
                    "16"
                } else {
                    "0"
                },
                "8",
                1,
            ),
        );
        rejected(&invalid, OPERATIONS, "E_RESOURCE_REGION");
    }
    rejected(
        &COMPLEX_BOUNDARIES.replace(
            "read(parent, layout(0, 1, 1, 1, false))",
            "read(data, layout(8, 1, 1, 1, false))",
        ),
        OPERATIONS,
        "E_RESOURCE_LAYOUT",
    );
    // The original allocation is already fully initialized. Neither source nor
    // forged wire input may reinterpret an imaginary component as a new real one.
    let root = module(&raw, "storage_example", json!([]));
    let mut changed = raw.clone();
    let body = changed
        .pointer_mut(&format!("{root}/resource_functions/0/body"))
        .unwrap()
        .as_array_mut()
        .unwrap();
    let padded = body
        .iter_mut()
        .find(|statement| statement["action"]["layout"]["offset"] == 16)
        .unwrap();
    padded["action"]["layout"]["offset"] = json!(8);
    for operation in ["check", "emit"] {
        let rejected = kernel(&changed, operation);
        common::assert_wire_rejected(&rejected, "E_RESOURCE_REGION");
    }
}

#[test]
fn initialized_self_copy_is_checked_and_erased_before_native_generation() {
    let s = fixture(SELF_COPY, OPERATIONS);
    success(&check(&s));
    let raw = request(&s);
    let accepted = kernel(&raw, "emit");
    assert_eq!(accepted["ok"], true, "{accepted}");
    let source = accepted["lean_source"].as_str().unwrap();
    assert!(!source.contains("copy arena"), "{source}");
    let output = s.0.join("self-copy");
    success(
        &cli()
            .args(["build", "--manifest-path"])
            .arg(s.0.join("app/Vastitas.toml"))
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap(),
    );
    let result = Command::new(output).output().unwrap();
    assert_eq!(common::ran(&result), common::exits(0));

    // The kernel must reject a forged returned source even though a self-copy
    // would disappear from native instructions after successful checking.
    let mut changed = raw;
    let root = module(&changed, "storage_example", json!([]));
    let action = changed
        .pointer_mut(&format!("{root}/resource_functions/0/body/5/action"))
        .unwrap();
    assert_eq!(action["op"], "copy");
    action["source"] = json!("w");
    action["target"] = json!("w");
    common::assert_wire_rejected(&kernel(changed, "emit"), "E_RESOURCE_LOAN");
}

#[test]
fn self_copy_does_not_bypass_access_initialization_or_suspension() {
    for mode in ["read", "write"] {
        rejected(
            &SELF_COPY.replace("read_write(data", &format!("{mode}(data")),
            OPERATIONS,
            "E_RESOURCE_ACCESS",
        );
    }
    rejected(
        &SELF_COPY.replace("fill(w, f64_bits(4607182418800017408));", ""),
        OPERATIONS,
        "E_RESOURCE_INIT",
    );
    rejected(
        &SELF_COPY.replace(
            "copy(l, l);",
            "borrow child = read(l, layout(8, 1, 1, 1, false)); copy(l, l); release(child);",
        ),
        OPERATIONS,
        "E_RESOURCE_LOAN",
    );
    rejected(
        &SELF_COPY.replace("copy(l, l);", "copy(w, w);"),
        OPERATIONS,
        "E_RESOURCE_LOAN",
    );
}

#[test]
fn sequential_branch_writes_preserve_only_common_initialization() {
    let branches = (0..64)
        .map(|i| {
            format!(
                "if flag {{ store(output, 0, {}, f64_bits(0)); }} \
                 else {{ store(output, 0, {}, f64_bits(0)); }}",
                2 * i,
                2 * i + 1
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let main = format!(
        "resource fn main() -> Int {{
            let flag: Bool = value {{ true }};
            allocate data: F64<RR>[129];
            borrow output = write(data, layout(0, 1, 129, 1, false));
            store(output, 0, 128, f64_bits(0));
            {branches}
            release(output);
            borrow shared = read(data, layout(1024, 1, 1, 1, false));
            expect(shared, 0, 0, f64_bits(0));
            release(shared);
            drop(data);
            value {{ 42 }}
        }}"
    );
    for source in [
        main.clone(),
        main.replace("value { true }", "value { false }"),
    ] {
        let s = fixture(&source, OPERATIONS);
        success(&check(&s));
        success(
            &cli()
                .args(["build", "--manifest-path"])
                .arg(s.0.join("app/Vastitas.toml"))
                .arg("-o")
                .arg(s.0.join("program"))
                .output()
                .unwrap(),
        );
        let output = Command::new(s.0.join("program")).output().unwrap();
        assert_eq!(common::ran(&output), common::exits(42));
    }
    for offset in [0, 8] {
        rejected(
            &main.replace("layout(1024,", &format!("layout({offset},")),
            OPERATIONS,
            "E_RESOURCE_INIT",
        );
    }
    rejected(
        &main.replace("store(output, 0, 127,", "store(output, 0, 129,"),
        OPERATIONS,
        "E_RESOURCE_BOUNDS",
    );
    let mut raw = request(&fixture(&main, OPERATIONS));
    let root = module(&raw, "storage_example", json!([]));
    let body = raw
        .pointer_mut(&format!("{root}/resource_functions/0/body"))
        .unwrap()
        .as_array_mut()
        .unwrap();
    // The common store is required by the independently checked raw program.
    body.remove(3);
    let response = kernel(raw, "emit");
    common::assert_wire_rejected(&response, "E_RESOURCE_INIT");
}

#[test]
fn cell_writes_initialize_padded_call_outputs_without_prefill() {
    let stores: Vec<_> = (0..2)
        .flat_map(|row| {
            (0..3).map(move |column| {
                format!(
                    "store(output, {row}, {column}, f64_bits({}));",
                    ((row * 3 + column + 1) as f64).to_bits()
                )
            })
        })
        .collect();
    let expected = (0..2)
        .flat_map(|row| {
            (0..3).map(move |column| {
                format!(
                    "expect(input, {column}, {row}, f64_bits({}));",
                    ((row * 3 + column + 1) as f64).to_bits()
                )
            })
        })
        .collect::<Vec<_>>()
        .join("\n");
    let main = format!(
        "resource fn initialize(output: Write<F64<RR>, 2, 3> initializes) -> Unit {{
            if false {{ {} }} else {{ {} }}
            value {{ () }}
        }}
        resource fn main() -> Int {{
            allocate data: F64<RR>[12];
            borrow output = write(data, layout(8, 2, 3, 4, false));
            call initialize(output) -> ();
            release(output);
            borrow input = read(data, layout(8, 2, 3, 4, true));
            {expected}
            release(input);
            drop(data);
            value {{ 42 }}
        }}",
        stores.join("\n"),
        stores.iter().rev().cloned().collect::<Vec<_>>().join("\n")
    );
    let s = fixture(&main, OPERATIONS);
    success(&check(&s));
    let raw = request(&s);
    let response = kernel(&raw, "emit");
    assert_eq!(response["ok"], true, "{response}");
    assert!(
        !response["lean_source"]
            .as_str()
            .unwrap()
            .contains("fill arena")
    );
    success(
        &cli()
            .args(["build", "--manifest-path"])
            .arg(s.0.join("app/Vastitas.toml"))
            .arg("-o")
            .arg(s.0.join("program"))
            .output()
            .unwrap(),
    );
    let result = Command::new(s.0.join("program")).output().unwrap();
    assert_eq!(common::ran(&result), common::exits(42));
    rejected(&main.replace(&stores[5], ""), OPERATIONS, "E_RESOURCE_INIT");
    // The untaken arm also needs a complete initialization guarantee. Tampered
    // raw IR cannot reuse acceptance of the valid original source.
    let root = module(&raw, "storage_example", json!([]));
    let mut changed = raw;
    changed
        .pointer_mut(&format!("{root}/resource_functions/0/body/0/yes"))
        .unwrap()
        .as_array_mut()
        .unwrap()
        .pop();
    let response = kernel(changed, "emit");
    common::assert_wire_rejected(&response, "E_RESOURCE_INIT");
}

#[test]
fn internal_gemm_cannot_supply_public_mathematical_authority() {
    let raw = request(&fixture(MAIN, OPERATIONS));
    let root = module(&raw, "storage_example", json!([]));
    let mut changed = raw;
    let span = changed
        .pointer(&format!("{root}/resource_functions/0/body/0/span"))
        .unwrap()
        .clone();
    *changed
        .pointer_mut(&format!("{root}/resource_functions/0/body/0"))
        .unwrap() = json!({
        "span": span,
        "kind": "action", "action": {"op": "gemm", "left": "a", "right": "b", "output": "c",
            "conjugate_left": false, "conjugate_right": false, "mode": "overwrite", "policy": "native_fast"}
    });
    let response = kernel(changed, "emit");
    common::assert_wire_rejected(&response, "E_PROTOCOL");
    // A missing span used to fail before the action decoder was reached,
    // leaving the resource-only GEMM bypass untested.
    assert!(
        response["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("unknown resource source operation"),
        "{response}"
    );
    assert!(response.get("lean_source").is_none());
}

#[test]
fn package_resource_entry_builds_owned_returns_and_pure_fn_dispatch_together() {
    let s = fixture(MAIN, OPERATIONS);
    success(&check(&s));
    let output = s.0.join("program");
    success(
        &cli()
            .args(["build", "--manifest-path"])
            .arg(s.0.join("app/Vastitas.toml"))
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap(),
    );
    let result = Command::new(output).output().unwrap();
    // The example's entry point returns 0 (#836).
    assert_eq!(common::ran(&result), common::exits(0));
    // Runtime failure occurs before the pure return expression is evaluated.
    s.write(
        "buffers/src/operations/mod.vast",
        &OPERATIONS.replace(
            "expect(input, 0, 0, f64_bits(4613937818241073152))",
            "expect(input, 0, 0, f64_bits(0))",
        ),
    );
    let failed = s.0.join("fails");
    success(
        &cli()
            .args(["build", "--manifest-path"])
            .arg(s.0.join("app/Vastitas.toml"))
            .arg("-o")
            .arg(&failed)
            .output()
            .unwrap(),
    );
    let result = Command::new(failed).output().unwrap();
    assert!(!result.status.success());
    common::expect_code(&result, "E_NATIVE_EXPECT");
    assert!(result.stdout.is_empty());
}

#[test]
fn resource_wire_preserves_unresolved_names_and_rejects_misplaced_resource_functions() {
    let raw = request(&fixture(MAIN, OPERATIONS));
    assert_eq!(raw["version"], common::CURRENT_PROTOCOL);
    let root = module(&raw, "storage_example", json!([]));
    assert_eq!(
        raw.pointer(&format!("{root}/resource_functions/0/body/0/callee"))
            .unwrap(),
        "make"
    );
    let accepted = kernel(&raw, "emit");
    assert_eq!(accepted["ok"], true, "{accepted}");
    assert_eq!(accepted["storage_runtime"], true);
    // Resource functions belong to a module, not to the envelope.
    let mut flat = common::request("fn main() -> Int { 42 }", "flat.vast");
    flat["resource_functions"] = json!([]);
    common::assert_wire_rejected(&kernel(flat, "check"), "E_PROTOCOL");
}

#[test]
fn raw_resource_wire_cannot_supply_checked_owners_targets_or_alias_evidence() {
    let raw = request(&fixture(MAIN, OPERATIONS));
    let root = module(&raw, "storage_example", json!([]));
    let operations = module(&raw, "storage_buffers", json!(["operations"]));
    for (pointer, key, value) in [
        ("".to_string(), "checked", json!(true)),
        ("".to_string(), "namespace_receipt", json!({"units":0})),
        (root.clone(), "resource_headers", json!([])),
        (
            format!("{root}/resource_functions/0"),
            "owner",
            json!("trusted"),
        ),
        (
            format!("{root}/resource_functions/0/body/0"),
            "callee",
            json!(0),
        ),
        (
            format!("{root}/resource_functions/0/body/1/action"),
            "disjoint",
            json!(true),
        ),
        (
            format!("{operations}/resource_functions/0/body/0/action"),
            "initialized",
            json!(true),
        ),
        (
            format!("{operations}/resource_functions/0/body/0/action"),
            "allocation",
            json!(1),
        ),
        (
            format!("{root}/resource_functions/0/value_body/result"),
            "checked",
            json!(true),
        ),
    ] {
        let mut changed = raw.clone();
        changed.pointer_mut(&pointer).unwrap()[key] = value;
        let response = kernel(changed, "emit");
        assert_eq!(response["ok"], false, "{pointer}/{key}: {response}");
        common::assert_wire_rejected(&response, "E_PROTOCOL");
    }
    for field in ["arguments", "results"] {
        let mut changed = raw.clone();
        changed
            .pointer_mut(&format!("{root}/resource_functions/0/body/0"))
            .unwrap()[field] = json!(vec!["name"; 65]);
        let response = kernel(changed, "emit");
        common::assert_wire_rejected(&response, "E_RESOURCE_LIMIT");
    }
    let mut changed = raw.clone();
    let first = changed
        .pointer(&format!("{root}/resource_functions/0/body/0"))
        .unwrap()
        .clone();
    changed
        .pointer_mut(&format!("{root}/resource_functions/0"))
        .unwrap()["body"] = json!(vec![first.clone(); 4097]);
    // A single oversized body is rejected by the wire decoder first.
    let response = kernel(&changed, "check");
    common::assert_wire_rejected(&response, "E_PROTOCOL");
    // Individually decodable bodies must still share one global source budget.
    changed
        .pointer_mut(&format!("{root}/resource_functions/0"))
        .unwrap()["body"] = json!(vec![first; 4096]);
    let response = kernel(changed, "check");
    common::assert_wire_rejected(&response, "E_RESOURCE_LIMIT");
}

const FILL: &str = "    fill(w, f64_bits(0));\n";

/// A resource function with exactly `statements` statements: an allocation,
/// a loan, fills, the release and the drop.
fn filled(name: &str, statements: usize) -> String {
    format!(
        "resource fn {name}() -> Int {{\n    allocate d: F64<RR>[1];\n    borrow w = write(d, layout(0, 1, 1, 1, false));\n{}    release(w);\n    drop(d);\n    value {{ 42 }}\n}}\n",
        FILL.repeat(statements - 4)
    )
}

/// A resource function with `before` statements and then an `if` with `arm`
/// statements in its first arm and one in its second.
fn branching(before: usize, arm: usize) -> String {
    format!(
        "resource fn main() -> Int {{\n    let flag: Bool = value {{ true }};\n    allocate d: F64<RR>[1];\n    borrow w = write(d, layout(0, 1, 1, 1, false));\n{}    if flag {{\n{}    }} else {{\n{FILL}    }}\n    release(w);\n    drop(d);\n    value {{ 42 }}\n}}\n",
        FILL.repeat(before - 3),
        FILL.repeat(arm)
    )
}

/// A resource function whose statements are `values` `value` statements.
fn valued(name: &str, values: usize) -> String {
    let statements: String = (0..values)
        .map(|index| format!("    let k{index}: Int = value {{ {index} }};\n"))
        .collect();
    format!("resource fn {name}() -> Int {{\n{statements}    value {{ 42 }}\n}}\n")
}

fn packages(library: Option<&str>, main: &str) -> Scratch {
    let s = Scratch::empty("resource limits");
    if let Some(library) = library {
        s.write_package("library", library, "");
    }
    let dependencies = if library.is_some() {
        "library={path='../library'}"
    } else {
        ""
    };
    s.write_package("app", main, dependencies);
    s
}

/// The whole rendered rejection of `app`, which must be one diagnostic line.
#[track_caller]
fn limit(s: &Scratch) -> String {
    let error = common::expect_code(&check(s), "E_RESOURCE_LIMIT");
    assert_eq!(error.lines().count(), 1, "{error}");
    error
}

/// The kernel's decoder refuses a function body beyond its bound, and the
/// checker refuses a program with more than 4096 `value` blocks, each without
/// a place in the source. The frontend measures both and reports each at the
/// function, as a limit of resource programs (#704).
#[test]
fn statement_and_value_block_limits_are_reported_at_the_function() {
    const STATEMENTS: &str =
        "E_RESOURCE_LIMIT: resource function exceeds the limit of 4096 statements\n";
    const VALUES: &str = "E_RESOURCE_LIMIT: the resource functions of the program exceed the limit of 4096 `value` blocks\n";
    let preamble = "fn helper() -> Int { 1 }\n\n";

    // One statement more than the decoder reads.
    let error = limit(&packages(
        None,
        &format!("{preamble}{}", filled("main", 4097)),
    ));
    assert!(
        error.ends_with(&format!("app/main.vast:3:1: {STATEMENTS}")),
        "{error}"
    );
    // The decoder reads 4096 statements. The checker then refuses the work
    // of the function, at the function.
    let error = limit(&packages(
        None,
        &format!("{preamble}{}", filled("main", 4096)),
    ));
    assert!(
        error.contains("app/main.vast:3:1: E_RESOURCE_LIMIT: ") && error.contains("expanded steps"),
        "{error}"
    );
    // The statements of an arm count with the statements up to its `if`:
    // 2000 statements, the `if`, and 2096 statements of its arm.
    let error = limit(&packages(None, &branching(2000, 2096)));
    assert!(
        error.ends_with(&format!("app/main.vast:1:1: {STATEMENTS}")),
        "{error}"
    );
    let error = limit(&packages(None, &branching(2000, 2095)));
    assert!(
        error.contains("app/main.vast:1:1: E_RESOURCE_LIMIT: ") && !error.ends_with(STATEMENTS),
        "{error}"
    );

    // 4096 `value` statements and the `value` block of the function.
    let error = limit(&packages(
        None,
        &format!("{preamble}{}", valued("main", 4096)),
    ));
    assert!(
        error.ends_with(&format!("app/main.vast:3:1: {VALUES}")),
        "{error}"
    );
    // The limit holds for the program: 2049 blocks in a dependency and 2048
    // in the root package. The function that passes the limit is reported.
    let library = format!("pub {}", valued("helper", 2048));
    let error = limit(&packages(
        Some(&library),
        &format!("{preamble}{}", valued("main", 2047)),
    ));
    assert!(
        error.ends_with(&format!("app/main.vast:3:1: {VALUES}")),
        "{error}"
    );
    // 4096 blocks are within the limit, in one function and in two.
    for s in [
        packages(None, &valued("main", 4095)),
        packages(Some(&library), &valued("main", 2046)),
    ] {
        let output = check(&s);
        assert!(!output.status.success());
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            !error.contains("`value` blocks") && !error.contains("Vastitas.toml:1:1"),
            "{error}"
        );
    }
}

/// The kernel keeps both bounds for a request that the frontend did not
/// write, and the frontend measures what the kernel measures.
#[test]
fn raw_resource_wire_keeps_the_statement_and_value_block_bounds() {
    let body = "/packages/0/modules/0/resource_functions/0/body";
    let decodes = |raw: &Value| {
        let response = kernel(raw, "check");
        assert_eq!(response["ok"], false, "{response}");
        response["diagnostics"][0]["code"] != "E_PROTOCOL"
    };
    // The decoder's bound on one body, with and without a branch.
    let mut raw = request(&packages(None, &filled("main", 4096)));
    assert!(decodes(&raw));
    let statements = raw.pointer_mut(body).unwrap().as_array_mut().unwrap();
    statements.push(statements[2].clone());
    let response = kernel(&raw, "check");
    common::assert_wire_rejected(&response, "E_PROTOCOL");
    assert_eq!(
        response["diagnostics"][0]["message"],
        "resource source exceeds decoding depth bound"
    );
    let mut raw = request(&packages(None, &branching(2000, 2095)));
    assert!(decodes(&raw));
    let branch = raw.pointer_mut(&format!("{body}/2000")).unwrap();
    assert_eq!(branch["kind"], "branch_value");
    let arm = branch["yes"].as_array_mut().unwrap();
    assert_eq!(arm.len(), 2095);
    arm.push(arm[0].clone());
    assert!(!decodes(&raw));

    // 4096 `value` blocks pass the bound of the checker, and 4097 do not.
    let mut raw = request(&packages(None, &valued("main", 4095)));
    let response = kernel(&raw, "check");
    assert_eq!(response["ok"], false, "{response}");
    assert_ne!(
        response["diagnostics"][0]["code"], "E_CAPTURE",
        "{response}"
    );
    let statements = raw.pointer_mut(body).unwrap().as_array_mut().unwrap();
    let mut extra = statements[0].clone();
    extra["name"] = json!("extra");
    statements.push(extra);
    let response = kernel(&raw, "check");
    common::assert_wire_rejected(&response, "E_CAPTURE");
    assert!(
        response["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("pure-fragment"),
        "{response}"
    );
}

#[test]
fn resource_source_enforces_move_borrow_initialization_and_name_scopes() {
    rejected(
        &MAIN.replace("drop(returned);", "drop(data); drop(returned);"),
        OPERATIONS,
        "E_RESOURCE_MOVE",
    );
    rejected(
        MAIN,
        &OPERATIONS.replace("fill(output, f64_bits(4613937818241073152));", ""),
        "E_RESOURCE_TYPE",
    );
    rejected(
        MAIN,
        &OPERATIONS.replace("pub resource fn inspect", "resource fn inspect"),
        "E_VISIBILITY",
    );
    rejected(
        MAIN,
        &format!("{OPERATIONS}\nresource fn invalid() -> Unit {{ drop(missing); value {{ () }} }}"),
        "E_RESOURCE_NAME",
    );
    rejected(
        MAIN,
        &OPERATIONS.replace(
            "expect(input, 0, 0, f64_bits(4613937818241073152));",
            "fill(input, f64_bits(0));",
        ),
        "E_RESOURCE_ACCESS",
    );
    rejected(
        &common::checked_replace(
            MAIN,
            "if increment(answer(40)) == 42 { 0 } else { 1 }",
            "let data: Int = 1; data",
        ),
        OPERATIONS,
        "E_SHADOW",
    );
    rejected(
        &MAIN.replace(
            "fn(x: Int) -> Int { x + 1 }",
            "fn(data: Int) -> Int { data + 1 }",
        ),
        OPERATIONS,
        "E_CAPTURE",
    );
    rejected(
        &common::checked_replace(
            MAIN,
            "if increment(answer(40)) == 42 { 0 } else { 1 }",
            "make()",
        ),
        OPERATIONS,
        "E_TYPE",
    );
    rejected(
        &MAIN.replace("call make() -> (data);", "call answer() -> (data);"),
        OPERATIONS,
        "E_TYPE",
    );
    rejected(
        MAIN,
        &OPERATIONS.replace("F64<RR>[8]", "F64<RR>[18446744073709551616]"),
        "E_RESOURCE_LIMIT",
    );
    rejected(
        MAIN,
        &OPERATIONS.replace("value { () }", "value { true }"),
        "E_TYPE",
    );
}

#[test]
fn resource_source_keeps_nonwinning_pure_bodies_and_library_entry_rules() {
    rejected(
        &MAIN.replace(
            "fn answer(x: Number) -> Int { 0 }",
            "fn answer(x: Number) -> Int { true }",
        ),
        OPERATIONS,
        "E_TYPE",
    );
    let s = fixture("use buffers::make; fn main() -> Int { 42 }", OPERATIONS);
    success(&check(&s));
    let raw = request(&s);
    let response = kernel(raw, "emit");
    assert_eq!(response["ok"], true, "{response}");
    assert_eq!(response["storage_runtime"], false);
    assert!(
        !response["lean_source"]
            .as_str()
            .unwrap()
            .contains("VastitasStorageNative")
    );
    // Only the checked pure runtime is present in this isolated build root.
    // The request still contains all unused resource definitions.
    let runtime = s.0.join("pure-kernel");
    s.write(
        "pure-kernel/lean-toolchain",
        include_str!("../lean-kernel/lean-toolchain"),
    );
    common::copy_runtime_inputs(&runtime, false, false);
    assert!(!runtime.join("native").exists());
    let executable = s.0.join("pure-program");
    success(
        &cli()
            .env("VASTITAS_KERNEL", common::kernel_path())
            .env("VASTITAS_KERNEL_ROOT", &runtime)
            .args(["build", "--manifest-path"])
            .arg(s.0.join("app/Vastitas.toml"))
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap(),
    );
    let result = Command::new(executable).output().unwrap();
    assert_eq!(common::ran(&result), common::exits(42));
    s.write("app/src/main.vast", "use buffers::make;");
    success(&check(&s));
    let response = kernel(request(&s), "emit");
    common::assert_wire_rejected(&response, "E_MAIN");
}

#[test]
fn moves_and_borrowed_views_replay_in_both_resource_branches() {
    let source = SELF_COPY
        .replace(
            "copy(l, l);",
            "if true { transpose(l); transpose(l); copy(l, l); } else { copy(l, l); }",
        )
        .replace("drop(data);", "move data -> next; drop(next);");
    let wire = request(&fixture(&source, OPERATIONS));
    let good = kernel(&wire, "check");
    assert_eq!(good["ok"], true, "{good}");
    for (old, new) in [
        ("if true {", "if false{"),
        ("transpose(l);", "transpose(w);"),
        ("else { copy(l, l);", "else { copy(w, l);"),
        ("move data -> next", "move next -> data"),
        ("drop(next)", "drop(data)"),
    ] {
        let changed = source.replacen(old, new, 1);
        assert_ne!(source, changed);
        assert_eq!(source.len(), changed.len());
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(changed);
        let rejected = kernel(&stale, "check");
        common::assert_wire_rejected(&rejected, "E_RESOURCE_SOURCE");
    }
}
