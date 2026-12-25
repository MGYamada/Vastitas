mod common;
use common::{Scratch, assert_rejected, kernel, success};
use serde_json::{Value, json};
use std::os::unix::fs::{PermissionsExt, symlink};
use std::process::Command;

const MAIN: &str = include_str!("../examples/packages/numerical/numerical/src/main.vast");
const REAL: &str = include_str!("../examples/packages/numerical/numerical/src/real/mod.vast");
const COMPLEX: &str = include_str!("../examples/packages/numerical/numerical/src/complex/mod.vast");
const PROFILES: &str =
    include_str!("../examples/packages/numerical/numerical/src/profiles/mod.vast");

fn fixture(real: &str) -> Scratch {
    common::example_package(
        "public numerical",
        "examples/packages/numerical/numerical",
        &[("src/real/mod.vast", real)],
    )
}
fn four_products() -> Scratch {
    // The two precisions call exactly the same forwarding and multiply functions.
    fn both(module: &str, profile: &str) -> String {
        let narrow = common::binary32_fixture(module).replace("fn product()", "fn product32()");
        with_interfaces(&format!("{module}\n{narrow}"), profile)
    }
    let s = fixture(&both(REAL, "RealSmooth"));
    s.write("src/complex/mod.vast", &both(COMPLEX, "ComplexSmooth"));
    s.write(
        "src/main.vast",
        &MAIN.replace(
            "value { 0 }",
            "call real::product32() -> (); call complex::product32() -> (); value { 0 }",
        ),
    );
    s
}
fn command(s: &Scratch, mode: &str) -> Command {
    s.command(mode, "Vastitas.toml")
}
fn captured(s: &Scratch) -> Value {
    s.captured("Vastitas.toml", common::CURRENT_PROTOCOL)
}
fn rejection(s: &Scratch, code: &str) {
    let output = command(s, "check").output().unwrap();
    assert!(!output.status.success(), "unexpected acceptance");
    common::expect_code(&output, code);
}
fn module<'a>(raw: &'a mut Value, name: &str) -> &'a mut Value {
    raw["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|m| m["path"] == json!([name]))
        .unwrap()
}
fn numerical_body<'a>(raw: &'a mut Value, name: &str) -> &'a mut Vec<Value> {
    module(raw, name)["resource_functions"][0]["body"]
        .as_array_mut()
        .unwrap()
}
fn local_operation<'a>(body: &'a mut [Value], name: &str) -> &'a mut Value {
    &mut body
        .iter_mut()
        .find(|statement| statement["operation"]["name"] == name)
        .unwrap()["operation"]
}

// Exercise two activation levels and both destination modes using the same
// real/complex numerical payloads as the direct-call fixture.
fn with_interfaces(source: &str, profile: &str) -> String {
    let header = format!(
        "u: Space<super::profiles::{profile}, 2>, v: Space<super::profiles::{profile}, 3>, \
         w: Space<super::profiles::{profile}, 2>, bu: Basis<u>, bv: Basis<v>, bw: Basis<w>, \
         left: ReadMap<bv, bw>, right: ReadMap<bu, bv>"
    );
    let source = source
        .replace(
            "gemm(left, right, destination, overwrite, NativeFast);",
            "call forward(u, v, w, bu, bv, bw, left, right, destination) -> ();",
        )
        .replace(
            "gemm(left, right, accumulated, accumulate, NativeFast);",
            "call add_product(u, v, w, bu, bv, bw, left, right, accumulated) -> ();",
        );
    format!(
        "{source}\nresource fn forward({header}, destination: WriteMap<bu, bw> initializes) -> Unit {{
            call multiply_into(u, v, w, bu, bv, bw, left, right, destination) -> ();
            value {{ () }}
        }}
        resource fn multiply_into({header}, destination: WriteMap<bu, bw> initializes) -> Unit {{
            gemm(left, right, destination, overwrite, NativeFast);
            value {{ () }}
        }}
        resource fn add_product({header}, accumulated: ReadWriteMap<bu, bw>) -> Unit {{
            gemm(left, right, accumulated, accumulate, NativeFast);
            value {{ () }}
        }}"
    )
}

fn owned_result_source(complex: bool) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let width = if complex { 16 } else { 8 };
    let literal = |real: f64, imaginary: f64| {
        if complex {
            format!("complex_bits({}, {})", real.to_bits(), imaginary.to_bits())
        } else {
            format!("f64_bits({})", real.to_bits())
        }
    };
    let initial = literal(2.0, 3.0);
    let changed = literal(4.0, 5.0);
    let one = literal(1.0, 0.0);
    let header = format!(
        "u: Space<super::profiles::{profile}, 1>, bu: Basis<u>, w: Space<super::profiles::{profile}, 1>, bw: Basis<w>"
    );
    format!(
        "pub resource fn product() -> Unit {{
            space u = linear(super::profiles::{profile}, 1); basis bu = basis(u);
            space w = linear(super::profiles::{profile}, 1); basis bw = basis(w);
            call create(u, bu, w, bw) -> (created);
            call relay(u, bu, w, bw, created) -> (updated);
            move updated -> moved;
            borrow result = read(moved, layout({width}, 1, 1, 3, false));
            expect(result, 0, 0, {changed}); map left = view(result, moved);
            allocate identity: {scalar}[1];
            borrow initialize = write(identity, layout(0, 1, 1, 1, false));
            fill(initialize, {one}); release(initialize);
            borrow input = read(identity, layout(0, 1, 1, 1, false));
            map right = view(input, bu, bu);
            allocate output: {scalar}[1]; borrow destination = write(output, layout(0, 1, 1, 1, false));
            map target = view(destination, bu, bw);
            gemm(left, right, target, overwrite, NativeFast);
            release(destination); release(input); release(result); drop(moved); drop(identity);
            borrow final = read(output, layout(0, 1, 1, 1, false));
            expect(final, 0, 0, {changed}); release(final); drop(output); value {{ () }}
        }}
        resource fn create({header}) returns (result: OwnedMap<bu, bw>) -> Unit {{
            allocate buffer: {scalar}[5];
            borrow write = write(buffer, layout({width}, 1, 1, 3, false));
            fill(write, {initial}); release(write);
            map result = owned(buffer, layout({width}, 1, 1, 3, false), bu, bw);
            value {{ () }}
        }}
        resource fn relay({header}, input: OwnedMap<bu, bw>) returns (result: OwnedMap<bu, bw>) -> Unit {{
            call update(u, bu, w, bw, input) -> (result); value {{ () }}
        }}
        resource fn update({header}, input: OwnedMap<bu, bw>) returns (input: OwnedMap<bu, bw>) -> Unit {{
            borrow change = read_write(input);
            map coordinates = view(change, input);
            fill(change, {changed}); release(change); value {{ () }}
        }}"
    )
}

#[test]
fn owned_numerical_results_preserve_identity_storage_and_reject_forged_contracts() {
    let source = owned_result_source(false);
    let s = fixture(&source);
    s.write("src/complex/mod.vast", &owned_result_source(true));
    success(&command(&s, "check").output().unwrap());
    let raw = captured(&s);
    let response = common::renderer_model(&raw);
    assert_eq!(response["ok"], true, "{response}");
    let generated = response["lean_source"].as_str().unwrap();
    assert_eq!(generated.matches("allocate arena").count(), 6);
    assert_eq!(
        generated.matches("VastitasGemmNative.gemm arena").count(),
        2
    );
    assert!(!generated.contains("copy arena"));
    for (before, after, code) in [
        (
            "returns (result: OwnedMap<bu, bw>)",
            "returns (result: OwnedMap<bw, bu>)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "fill(write, f64_bits(4611686018427387904));",
            "",
            "E_RESOURCE_INIT",
        ),
        (
            "fill(write, f64_bits(4611686018427387904)); release(write);",
            "fill(write, f64_bits(4611686018427387904));",
            "E_RESOURCE_LOAN",
        ),
        (
            "call relay(u, bu, w, bw, created)",
            "call relay(w, bw, u, bu, created)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "move updated -> moved;",
            "drop(created); move updated -> moved;",
            "E_RESOURCE_MOVE",
        ),
        (
            "layout(8, 1, 1, 3, false));\n            expect(result",
            "layout(0, 1, 1, 3, false));\n            expect(result",
            "E_RESOURCE_INIT",
        ),
        (
            "map left = view(result, moved);",
            "transpose(result); map left = view(result, moved);",
            "E_NUMERICAL_TYPE",
        ),
        (
            "value { () }\n        }\n        resource fn relay",
            "drop(buffer); value { () }\n        }\n        resource fn relay",
            "E_RESOURCE_MOVE",
        ),
        (
            "returns (input: OwnedMap<bu, bw>)",
            "returns (input: OwnedMap<bu, bw>, input: OwnedMap<bu, bw>)",
            "E_RESOURCE_TYPE",
        ),
        (
            "fill(change, f64_bits(4616189618054758400)); release(change);",
            "fill(change, f64_bits(4616189618054758400));",
            "E_RESOURCE_ESCAPE",
        ),
    ] {
        assert!(source.contains(before), "ineffective mutation: {before}");
        rejection(&fixture(&source.replace(before, after)), code);
    }
    for (replacement, code) in [
        (
            json!({"kind":"owned_map", "source":"bu", "target":"bw", "checked":true}),
            "E_PROTOCOL",
        ),
        (
            json!({"kind":"owned_map", "source":"bu", "target":"input"}),
            "E_NUMERICAL_TYPE",
        ),
        (
            json!({"kind":"owned_map", "source":"bu", "target":"missing"}),
            "E_RESOURCE_NAME",
        ),
        (
            json!({"kind":"owned_map", "source":"bu", "target":"bw", "allocation":0}),
            "E_PROTOCOL",
        ),
    ] {
        let mut altered = raw.clone();
        module(&mut altered, "real")["resource_functions"][3]["results"][0]["type"] = replacement;
        common::assert_wire_rejected(&kernel(&altered, "check-entry"), code);
    }
    let local_basis = source.replace(
        "map result = owned(buffer, layout(8, 1, 1, 3, false), bu, bw);",
        "basis local = basis(w); map result = owned(buffer, layout(8, 1, 1, 3, false), bu, local);",
    );
    rejection(&fixture(&local_basis), "E_NUMERICAL_TYPE");
    rejection(
        &fixture(&local_basis.replace(
            "returns (result: OwnedMap<bu, bw>)",
            "returns (result: OwnedMap<bu, local>)",
        )),
        "E_RESOURCE_NAME",
    );
    let duplicate_input = source.replace(
        "call relay(u, bu, w, bw, created)",
        "call duplicated(u, bu, w, bw, created, created)",
    )
        + "\nresource fn duplicated(u: Space<super::profiles::RealSmooth, 1>, bu: Basis<u>,
         w: Space<super::profiles::RealSmooth, 1>, bw: Basis<w>,
         input: OwnedMap<bu, bw>, other: OwnedMap<bu, bw>) -> Unit {
            drop(input); drop(other); value { () }
         }";
    rejection(&fixture(&duplicate_input), "E_RESOURCE_MOVE");
}

#[test]
fn owned_numerical_results_build_without_openblas() {
    let without_gemm = |complex| {
        owned_result_source(complex).replace(
            "gemm(left, right, target, overwrite, NativeFast);",
            "copy(result, destination);",
        )
    };
    let s = fixture(&without_gemm(false));
    s.write("src/complex/mod.vast", &without_gemm(true));
    let response = common::renderer_model(captured(&s));
    assert_eq!(response["ok"], true, "{response}");
    assert!(
        !response["lean_source"]
            .as_str()
            .unwrap()
            .contains("VastitasGemmNative")
    );
    success(
        &command(&s, "build")
            .args(["-o", "program"])
            .output()
            .unwrap(),
    );
    let output = Command::new(s.0.join("program")).output().unwrap();
    // The example's entry point returns 0 (#836).
    assert_eq!(common::ran(&output), common::exits(0));
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn owned_numerical_results_build_execute_real_complex_transfers() {
    let options = common::numerical_build_options(None);
    let s = fixture(&owned_result_source(false));
    s.write("src/complex/mod.vast", &owned_result_source(true));
    let mut build = command(&s, "build");
    build.args(["-o", "program"]).args(&options);
    success(&build.output().unwrap());
    let output = Command::new(s.0.join("program")).output().unwrap();
    // The example's entry point returns 0 (#836).
    assert_eq!(common::ran(&output), common::exits(0));
}

fn coefficient_source(complex: bool) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let literal = |real: f64, imaginary: f64| {
        if complex {
            format!("complex_bits({}, {})", real.to_bits(), imaginary.to_bits())
        } else {
            format!("f64_bits({})", real.to_bits())
        }
    };
    let a = literal(if complex { 1.0 } else { 2.0 }, 1.0);
    let b = literal(if complex { 2.0 } else { 0.25 }, 0.0);
    let two = literal(2.0, 0.0);
    let half = literal(0.5, 0.0);
    let changed = literal(if complex { 0.0 } else { 2.0 }, 1.0);
    let first = literal(if complex { 2.0 } else { 0.75 }, 10.0);
    let second = literal(if complex { -1.0 } else { 1.375 }, 7.0);
    format!(
        "pub resource fn product() -> Unit {{
            space u = linear(super::profiles::{profile}, 1); basis bu = basis(u);
            allocate a: {scalar}[1]; allocate b: {scalar}[1];
            allocate c: {scalar}[1]; allocate factor: {scalar}[1];
            borrow wa = write(a, layout(0, 1, 1, 1, false)); fill(wa, {a}); release(wa);
            borrow wb = write(b, layout(0, 1, 1, 1, false)); fill(wb, {b}); release(wb);
            borrow ra = read(a, layout(0, 1, 1, 1, false));
            borrow rb = read(b, layout(0, 1, 1, 1, false));
            map left = view(ra, bu, bu); map right = view(rb, bu, bu);
            borrow wf = write(factor, layout(0, 1, 1, 1, false));
            map computed = view(wf, bu, bu);
            gemm(left, right, computed, overwrite, NativeFast); release(wf);
            borrow wc = write(c, layout(0, 1, 1, 1, false));
            map destination = view(wc, bu, bu);
            gemm(left, right, destination, overwrite, NativeFast, alpha={two}); release(wc);
            borrow rf = read(factor, layout(0, 1, 1, 1, false));
            borrow updated = read_write(c, layout(0, 1, 1, 1, false));
            map accumulator = view(updated, bu, bu);
            call update(u, bu, left, right, accumulator, rf) -> ();
            expect(updated, 0, 0, {first}); release(rf);
            borrow change = write(factor, layout(0, 1, 1, 1, false));
            fill(change, {changed}); release(change);
            borrow rf_again = read(factor, layout(0, 1, 1, 1, false));
            call update(u, bu, left, right, accumulator, rf_again) -> ();
            expect(updated, 0, 0, {second});
            release(rf_again); release(updated); release(rb); release(ra);
            drop(factor); drop(c); drop(b); drop(a); value {{ () }}
        }}
        resource fn update(u: Space<super::profiles::{profile}, 1>, bu: Basis<u>,
            left: ReadMap<bu, bu>, right: ReadMap<bu, bu>, output: ReadWriteMap<bu, bu>,
            factor: Read<{scalar}, 1, 1>) -> Unit {{
            gemm(left, right, output, accumulate, NativeFast, alpha=coefficient(factor), beta={half});
            value {{ () }}
        }}"
    )
}

fn exact_coefficient_source(complex: bool) -> String {
    coefficient_source(complex)
        .replace("f64_bits(4611686018427387904)", "f64(0x1p1)")
        .replace("f64_bits(4602678819172646912)", "f64(0.5)")
        .replace("complex_bits(4611686018427387904, 0)", "complex(0x1p1, 0)")
        .replace(
            "complex_bits(4602678819172646912, 0)",
            "complex(0.5, 0x0p0)",
        )
}

#[test]
fn exact_gemm_coefficients_keep_the_existing_real_and_complex_wire() {
    let s = fixture(&exact_coefficient_source(false));
    s.write("src/complex/mod.vast", &exact_coefficient_source(true));
    success(&command(&s, "check").output().unwrap());
    let payload = || {
        let mut wire = captured(&s);
        assert_eq!(kernel(&wire, "check-entry")["ok"], true);
        let source = &mut wire["root_source"];
        let mut paths = Vec::new();
        let mut offset = 0;
        for row in source["files"].as_array().unwrap() {
            // A label names the file's path in the package (#1046).
            let path = row["path"].as_str().unwrap();
            let relative = path.strip_prefix("numerical_example@0.1.0/").unwrap();
            let text = std::fs::read_to_string(s.0.join(relative)).unwrap();
            assert_eq!(row["offset"], offset);
            let expected = if row["offset"] == source["offset"] {
                &source["text"]
            } else {
                &row["text"]
            };
            assert_eq!(expected.as_str(), Some(text.as_str()));
            offset += text.len() + 1;
            paths.push(path.to_owned());
        }
        // The two spellings have different physical texts and byte offsets.
        // Keep every file name and the complete decoded numerical payload.
        source["files"] = json!(paths);
        common::remove_spans(&mut wire);
        wire
    };
    let exact = payload();
    s.write("src/real/mod.vast", &coefficient_source(false));
    s.write("src/complex/mod.vast", &coefficient_source(true));
    assert_eq!(exact, payload());
}

fn half_accumulated(source: &str, complex: bool) -> String {
    let literal = |real: f64, imaginary: f64| {
        if complex {
            format!("complex_bits({}, {})", real.to_bits(), imaginary.to_bits())
        } else {
            format!("f64_bits({})", real.to_bits())
        }
    };
    let mut result = source.replace(
        "gemm(left, right, accumulated, accumulate, NativeFast);",
        &format!(
            "gemm(left, right, accumulated, accumulate, NativeFast, beta={});",
            literal(0.5, 0.0)
        ),
    );
    let products = if complex {
        [[(1.0, 2.0), (0.0, 3.0)], [(2.0, 0.0), (2.0, 0.0)]]
    } else {
        [[(58.0, 0.0), (64.0, 0.0)], [(139.0, 0.0), (154.0, 0.0)]]
    };
    for (i, row) in products.iter().enumerate() {
        for (j, &(real, imaginary)) in row.iter().enumerate() {
            let old = format!(
                "expect(updated, {i}, {j}, {});",
                literal(2.0 * real, 2.0 * imaginary)
            );
            assert!(result.contains(&old));
            result = result.replace(
                &old,
                &format!(
                    "expect(updated, {i}, {j}, {});",
                    literal(1.5 * real, 1.5 * imaginary)
                ),
            );
        }
    }
    result
}

#[test]
fn numerical_coefficients_check_actual_computed_scalar_loans_and_strict_wire() {
    let s = fixture(&coefficient_source(false));
    s.write("src/complex/mod.vast", &coefficient_source(true));
    success(&command(&s, "check").output().unwrap());
    let raw = captured(&s);
    let response = common::renderer_model(&raw);
    assert_eq!(response["ok"], true, "{response}");
    let generated = response["lean_source"].as_str().unwrap();
    assert_eq!(generated.matches("gemmScaled arena").count(), 6);
    assert_eq!(generated.matches("allocate arena").count(), 8);
    assert!(!generated.contains("copy arena"));
    for (value, code) in [
        (json!(null), "E_PROTOCOL"),
        (json!({"kind":"loan", "loan":"output"}), "E_RESOURCE_LOAN"),
        (
            json!({"kind":"literal", "value":{"kind":"complex_f64", "real":0, "imaginary":0}}),
            "E_RESOURCE_COEFFICIENT",
        ),
        (
            json!({"kind":"loan", "loan":"factor", "checked":true}),
            "E_PROTOCOL",
        ),
    ] {
        let mut altered = raw.clone();
        module(&mut altered, "real")["resource_functions"][1]["body"][0]["operation"]["alpha"] =
            value;
        common::assert_wire_rejected(&kernel(altered, "check-entry"), code);
    }
    let source = coefficient_source(false);
    for (before, after, code) in [
        (
            "alpha=coefficient(factor)",
            "alpha=coefficient(output)",
            "E_RESOURCE_LOAN",
        ),
        (
            "alpha=coefficient(factor)",
            "alpha=complex_bits(0, 0)",
            "E_RESOURCE_COEFFICIENT",
        ),
        (
            "NativeFast, alpha=f64_bits",
            "NativeFast, beta=f64_bits",
            "E_RESOURCE_COEFFICIENT",
        ),
        (
            "alpha=coefficient(factor)",
            "alpha=f64_bits(0), alpha=f64_bits(0)",
            "E_DUPLICATE",
        ),
        (
            "call update(u, bu, left, right, accumulator, rf)",
            "gemm(left, right, accumulator, accumulate, NativeFast, alpha=coefficient(updated)); call update(u, bu, left, right, accumulator, rf)",
            "E_RESOURCE_COEFFICIENT",
        ),
    ] {
        assert!(source.contains(before));
        rejection(&fixture(&source.replace(before, after)), code);
    }
}

#[test]
fn numerical_inputs_preserve_nominal_contracts_and_emit_without_extra_storage() {
    let s = fixture(&with_interfaces(REAL, "RealSmooth"));
    s.write(
        "src/complex/mod.vast",
        &with_interfaces(COMPLEX, "ComplexSmooth"),
    );
    success(&command(&s, "check").output().unwrap());
    let response = common::renderer_model(captured(&s));
    assert_eq!(response["ok"], true, "{response}");
    let generated = response["lean_source"].as_str().unwrap();
    assert_eq!(
        generated.matches("VastitasGemmNative.gemm arena").count(),
        4
    );
    assert_eq!(generated.matches("allocate arena").count(), 6);
    assert!(!generated.contains("copy arena"));
    // Even a library/pure entry checks each original numerical contract/body.
    s.write(
        "src/main.vast",
        "mod profiles; mod real; mod complex; fn main() -> Int { 42 }",
    );
    let response = common::renderer_model(captured(&s));
    assert_eq!(response["ok"], true, "{response}");
    assert_eq!(response["numerical_runtime"], false);
    assert_eq!(response["storage_runtime"], false);
}

#[test]
fn numerical_input_source_rejects_wrong_dependencies_permissions_and_postconditions() {
    let source = with_interfaces(REAL, "RealSmooth");
    for (before, after, code) in [
        (
            "call forward(u, v, w",
            "call forward(w, v, w",
            "E_NUMERICAL_TYPE",
        ),
        ("bu: Basis<u>", "bu: Basis<w>", "E_NUMERICAL_TYPE"),
        ("bu: Basis<u>", "bu: Basis<bu>", "E_RESOURCE_NAME"),
        (
            "u: Space<super::profiles::RealSmooth, 2>",
            "u: Space<super::profiles::RealSmooth, 3>",
            "E_NUMERICAL_TYPE",
        ),
        (
            "v: Space<super::profiles::RealSmooth, 3>",
            "v: Basis<u>",
            "E_NUMERICAL_TYPE",
        ),
        (
            "right: ReadMap<bu, bv>",
            "right: ReadMap<bv, bu>",
            "E_NUMERICAL_TYPE",
        ),
        (
            "left: ReadMap<bv, bw>",
            "left: WriteMap<bv, bw>",
            "E_RESOURCE_ACCESS",
        ),
        (
            "gemm(left, right, destination, overwrite, NativeFast);",
            "",
            "E_RESOURCE_INIT",
        ),
        (
            "gemm(left, right, destination, overwrite, NativeFast);",
            "fill(destination, f64_bits(0));",
            "E_RESOURCE_LOAN",
        ),
        (
            "call forward(u, v, w",
            "transpose(output); call forward(u, v, w",
            "E_NUMERICAL_TYPE",
        ),
    ] {
        assert!(source.contains(before), "missing mutation {before}");
        let s = fixture(&source.replace(before, after));
        rejection(&s, code);
    }
}

#[test]
fn numerical_input_wire_rechecks_headers_and_rejects_forged_metadata() {
    let s = fixture(&with_interfaces(REAL, "RealSmooth"));
    let raw = captured(&s);
    assert_eq!(kernel(&raw, "check")["ok"], true);
    for unused in [false, true] {
        let mut raw = raw.clone();
        if unused {
            s.write(
                "src/main.vast",
                "mod profiles; mod real; mod complex; fn main() -> Int { 42 }",
            );
            raw = captured(&s);
        }
        for (index, key, value, code) in [
            (0, "dimension", json!(3), "E_NUMERICAL_TYPE"),
            (3, "space", json!("w"), "E_NUMERICAL_TYPE"),
            (3, "space", json!("bu"), "E_RESOURCE_NAME"),
            (6, "source", json!("bu"), "E_NUMERICAL_TYPE"),
            (6, "access", json!("write"), "E_RESOURCE_ACCESS"),
            (6, "checked_id", json!(7), "E_PROTOCOL"),
            (8, "proof", json!(true), "E_PROTOCOL"),
        ] {
            let mut altered = raw.clone();
            module(&mut altered, "real")["resource_functions"][2]["parameters"][index][key] = value;
            assert_rejected(altered, code);
        }
        let mut altered = raw.clone();
        module(&mut altered, "real")["resource_functions"][2]["parameters"][0]["implementation"]
            ["checked_id"] = json!(12);
        assert_rejected(altered, "E_PROTOCOL");
    }
}

#[test]
fn public_numerical_check_and_emit_do_not_require_openblas() {
    let s = fixture(REAL);
    success(&command(&s, "check").output().unwrap());
    let raw = captured(&s);
    let response = common::renderer_model(&raw);
    assert_eq!(response["ok"], true, "{response}");
    assert_eq!(response["storage_runtime"], true);
    assert_eq!(response["numerical_runtime"], true);
    let generated = response["lean_source"].as_str().unwrap();
    assert_eq!(
        generated.matches("VastitasGemmNative.gemm arena").count(),
        4
    );
    let artifact = s.write("program", "existing artifact");
    let output = command(&s, "build")
        .args(["-o", "program"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("--openblas-prefix"),
        "{output:?}"
    );
    assert_eq!(std::fs::read(artifact).unwrap(), b"existing artifact");
    // Unused numerical bodies are still checked, but do not force a native
    // numerical dependency into a pure executable.
    s.write(
        "src/main.vast",
        "mod profiles; mod real; mod complex; fn main() -> Int { 42 }",
    );
    let response = common::renderer_model(captured(&s));
    assert_eq!(response["ok"], true, "{response}");
    assert_eq!(response["numerical_runtime"], false);
    assert_eq!(s.check_build_and_run("Vastitas.toml"), common::exits(42));
    s.write(
        "src/real/mod.vast",
        &REAL.replace(
            "map destination = view(output, bu, bw)",
            "map destination = view(output, bw, bw)",
        ),
    );
    rejection(&s, "E_NUMERICAL_TYPE");
}

#[test]
fn public_products_reject_nominal_resource_and_scope_errors() {
    for (before, after, code) in [
        (
            "map destination = view(output, bu, bw)",
            "map destination = view(output, bw, bw)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "map right = view(input_b, bu, bv)",
            "basis another = basis(v); map right = view(input_b, bu, another)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "map right = view(input_b, bu, bv)",
            "space other = linear(super::profiles::RealSmooth, 3); basis another = basis(other); map right = view(input_b, bu, another)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "super::profiles::RealSmooth",
            "super::profiles::ComplexSmooth",
            "E_NUMERICAL_TYPE",
        ),
        (
            "super::profiles::RealSmooth",
            "super::profiles::RealCoefficients",
            "E_NUMERICAL_TYPE",
        ),
        (
            "map left = view(input_a, bv, bw)",
            "map left = view(input_a, bu, bw)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "gemm(left, right, destination, overwrite",
            "transpose(input_a); gemm(left, right, destination, overwrite",
            "E_NUMERICAL_TYPE",
        ),
        (
            "gemm(left, right, destination, overwrite",
            "transpose(output); gemm(left, right, destination, overwrite",
            "E_NUMERICAL_TYPE",
        ),
        (
            "gemm(left, right, destination, overwrite",
            "release(input_a); gemm(left, right, destination, overwrite",
            "E_NUMERICAL_TYPE",
        ),
        (
            "gemm(left, right, destination, overwrite",
            "borrow child = read(input_a, layout(0, 2, 3, 2, false)); gemm(left, right, destination, overwrite",
            "E_NUMERICAL_TYPE",
        ),
        (
            "gemm(left, right, destination, overwrite",
            "gemm(left, right, destination, accumulate",
            "E_RESOURCE_GEMM",
        ),
        (
            "gemm(left, right, destination, overwrite",
            "gemm(input_a, right, destination, overwrite",
            "E_NUMERICAL_TYPE",
        ),
        (
            "basis bu = basis(u);",
            "if true { basis bu = basis(u); } else {}",
            "E_RESOURCE_NAME",
        ),
        ("basis bu = basis(u);", "basis u = basis(u);", "E_DUPLICATE"),
        (
            "value { () }",
            "value { let f = fn(x: Int) -> Int { u }; () }",
            "E_CAPTURE",
        ),
        (
            "gemm(left, right, destination, overwrite, NativeFast);",
            "if false { gemm(right, left, destination, overwrite, NativeFast); } else {}",
            "E_NUMERICAL_TYPE",
        ),
    ] {
        rejection(&fixture(&REAL.replace(before, after)), code);
    }
    // Exact object/basis composition does not prove physical separation, even
    // when one read/write loan is explicitly interpreted in both map roles.
    let alias = "pub resource fn product() -> Unit {
        space u = linear(super::profiles::RealSmooth, 2);
        basis b = basis(u);
        allocate a: F64<RR>[4];
        borrow init = write(a, layout(0, 2, 2, 2, false));
        fill(init, f64_bits(0));
        release(init);
        borrow both = read_write(a, layout(0, 2, 2, 2, false));
        map m = view(both, b, b);
        gemm(m, m, m, overwrite, NativeFast);
        release(both);
        drop(a);
        value { () }
    }";
    rejection(&fixture(alias), "E_RESOURCE_GEMM");
    let s = fixture(REAL);
    s.write(
        "src/main.vast",
        &format!("{MAIN}\nfn unused() -> Int {{ true }}"),
    );
    rejection(&s, "E_TYPE");
}

#[test]
fn numerical_paths_are_resolved_with_actual_visibility_and_alias_identity() {
    let s = fixture(&REAL.replace("super::profiles::RealSmooth", "super::profiles::Chosen"));
    s.write(
        "src/profiles/mod.vast",
        &format!("{PROFILES}\npub use RealSmooth as Chosen;"),
    );
    success(&command(&s, "check").output().unwrap());
    s.write(
        "src/profiles/mod.vast",
        &PROFILES.replace(
            "pub indexed implementation RealSmooth",
            "indexed implementation RealSmooth",
        ),
    );
    s.write("src/real/mod.vast", REAL);
    rejection(&s, "E_VISIBILITY");
    s.write("src/profiles/mod.vast", PROFILES);
    let mut raw = captured(&s);
    raw["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .reverse();
    assert_eq!(kernel(raw, "check")["ok"], true);
}

#[test]
fn raw_numerical_bodies_recheck_nominal_identity_and_live_loans_even_when_unused() {
    // Mutate an accepted frontend request, then call Lean directly. Source-only
    // rejections cannot demonstrate that the independent checker enforces these
    // contracts. Exercise both coefficients and the separate all-body probes.
    let s = fixture(REAL);
    for main in [
        MAIN,
        "mod profiles; mod real; mod complex; fn main() -> Int { 42 }",
    ] {
        s.write("src/main.vast", main);
        let raw = captured(&s);
        let response = common::renderer_model(&raw);
        assert_eq!(response["ok"], true, "{response}");
        assert_eq!(response["numerical_runtime"], main == MAIN);
        for name in ["real", "complex"] {
            // u and w both have dimension two but different object identities.
            let mut changed = raw.clone();
            local_operation(numerical_body(&mut changed, name), "destination")["source"] =
                json!("bw");
            assert_rejected(changed, "E_NUMERICAL_TYPE");

            for distinct_space in [false, true] {
                let mut changed = raw.clone();
                let body = numerical_body(&mut changed, name);
                let basis_index = body
                    .iter()
                    .position(|statement| statement["operation"]["name"] == "bv")
                    .unwrap();
                let mut basis = body[basis_index].clone();
                basis["operation"]["name"] = json!("other_basis");
                if distinct_space {
                    let mut space = body
                        .iter()
                        .find(|statement| statement["operation"]["name"] == "v")
                        .unwrap()
                        .clone();
                    space["operation"]["name"] = json!("other_space");
                    basis["operation"]["space"] = json!("other_space");
                    body.insert(basis_index, space);
                }
                body.insert(basis_index + 1, basis);
                local_operation(body, "right")["target"] = json!("other_basis");
                assert_rejected(changed, "E_NUMERICAL_TYPE");
            }

            for action in [
                // Square output: dimensions still agree, but the exact layout
                // snapshot does not. A shape-only stale-view check would pass.
                json!({"op": "transpose", "loan": "output"}),
                json!({"op": "release", "loan": "input_a"}),
                json!({"op": "borrow", "name": "child", "source": "input_a",
                    "layout": {"offset": 0, "rows": 2, "columns": 3,
                        "leading": 2, "transposed": false}, "access": "read"}),
            ] {
                let mut changed = raw.clone();
                let body = numerical_body(&mut changed, name);
                let gemm = body
                    .iter()
                    .position(|statement| statement["operation"]["op"] == "gemm")
                    .unwrap();
                let span = body[gemm]["span"].clone();
                body.insert(
                    gemm,
                    json!({"kind": "action", "action": action, "span": span}),
                );
                assert_rejected(changed, "E_NUMERICAL_TYPE");
            }
        }
    }
}

#[test]
fn raw_numerical_profiles_resolve_against_the_actual_declarations() {
    let raw = captured(&fixture(REAL));
    assert_eq!(kernel(&raw, "check")["ok"], true);
    for (name, profile, marker) in [
        ("real", "RealSmooth", "RealCoefficients"),
        ("complex", "ComplexSmooth", "ComplexCoefficients"),
    ] {
        let mut changed = raw.clone();
        let declaration = module(&mut changed, "profiles")["indexed_declarations"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|declaration| declaration["name"] == profile)
            .unwrap();
        declaration["public"] = json!(false);
        assert_rejected(changed, "E_VISIBILITY");

        // The declaration is valid and public, but it is not a linear profile.
        let mut changed = raw.clone();
        local_operation(numerical_body(&mut changed, name), "u")["implementation"]["path"] =
            json!(["super", "profiles", marker]);
        assert_rejected(changed, "E_NUMERICAL_TYPE");

        // A malformed declaration cannot be hidden behind an otherwise valid
        // numerical body or an old frontend acceptance of this same path.
        let mut changed = raw.clone();
        let declaration = module(&mut changed, "profiles")["indexed_declarations"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|declaration| declaration["name"] == profile)
            .unwrap();
        declaration["representation"]["linear_descriptor"]["base"]["path"] = json!([marker]);
        assert_rejected(changed, "E_TYPE");
    }
}

#[test]
fn raw_numerical_wire_rejects_forged_ids_and_flags() {
    let raw = captured(&fixture(REAL));
    for (op, key, value) in [
        ("space", "implementation", json!(0)),
        ("space", "owner", json!("trusted")),
        ("space", "dimension", json!(-1)),
        ("space", "checked", json!(true)),
        ("basis", "brand", json!(0)),
        ("map", "allocation", json!(0)),
        ("map", "source", json!(0)),
        ("gemm", "certificate", json!({"checked": true})),
        ("gemm", "conjugate_left", json!(true)),
        ("gemm", "policy", json!("exact")),
        ("gemm", "mode", json!("unknown")),
    ] {
        let mut changed = raw.clone();
        let operation = &mut numerical_body(&mut changed, "real")
            .iter_mut()
            .find(|s| s["operation"]["op"] == op)
            .unwrap()["operation"];
        operation[key] = value;
        let response = kernel(changed, "check-entry");
        assert_eq!(response["ok"], false, "{op}/{key}: {response}");
        common::assert_wire_rejected(&response, "E_PROTOCOL");
    }
    // Nested paths have their own strict decoder. A checked ID or proof tag
    // cannot be smuggled beside the otherwise valid unresolved path.
    for key in ["checked_id", "proof"] {
        let mut changed = raw.clone();
        local_operation(numerical_body(&mut changed, "real"), "u")["implementation"][key] =
            json!("trusted");
        assert_rejected(changed, "E_PROTOCOL");
    }
    let mut changed = raw;
    let operation = &mut numerical_body(&mut changed, "real")
        .iter_mut()
        .find(|s| s["operation"]["op"] == "gemm")
        .unwrap()["operation"];
    operation["left"] = json!("input_a");
    common::assert_wire_rejected(&kernel(changed, "check"), "E_NUMERICAL_TYPE");
}

#[test]
fn numerical_build_flags_are_explicit_and_failure_preserves_existing_output() {
    let s = fixture(REAL);
    s.write("program", "existing artifact");
    for args in [
        vec!["--openblas-prefix"],
        vec!["--native-cc"],
        vec![
            "--openblas-prefix",
            "missing",
            "--openblas-prefix",
            "missing",
        ],
        vec!["--native-cc", "cc", "--native-cc", "cc"],
        vec!["--openblas-prefix", "missing"],
    ] {
        let output = command(&s, "build")
            .args(["-o", "program"])
            .args(args)
            .output()
            .unwrap();
        assert!(!output.status.success(), "{output:?}");
        assert_eq!(
            std::fs::read(s.0.join("program")).unwrap(),
            b"existing artifact"
        );
    }
    assert!(
        !command(&s, "check")
            .args(["--openblas-prefix", "missing"])
            .output()
            .unwrap()
            .status
            .success()
    );
    let stub = s.write("backend", "#!/bin/sh\ncat >/dev/null\ncat \"$RESPONSE\"\n");
    std::fs::set_permissions(&stub, std::fs::Permissions::from_mode(0o755)).unwrap();
    for (storage, numerical) in [(json!(false), json!(true)), (json!(true), json!("yes"))] {
        let response = s.write("response.json", &json!({"version":common::CURRENT_PROTOCOL,"ok":true,"kernel":serde_json::from_str::<serde_json::Value>(&common::kernel_identity()).unwrap(),"lean_source":"", "storage_runtime":storage, "numerical_runtime":numerical}).to_string());
        let output = command(&s, "build")
            .env("VASTITAS_KERNEL", &stub)
            .env("RESPONSE", response)
            .args(["-o", "program"])
            .output()
            .unwrap();
        assert!(!output.status.success());
        common::expect_code(&output, "E_PROTOCOL");
        assert_eq!(
            std::fs::read(s.0.join("program")).unwrap(),
            b"existing artifact"
        );
    }
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn scalar_accumulation_keeps_the_fixed_order_negative_zero_bits() {
    // The dot starts at +0. Both scaling operations produce -0 (#890).
    let options = common::numerical_build_options(None);
    let negative = (-0.0_f64).to_bits();
    for expected in [negative, 0] {
        let source = format!(
            "pub resource fn product() -> Unit {{
                space u = linear(super::profiles::RealSmooth, 1); basis bu = basis(u);
                space v = linear(super::profiles::RealSmooth, 2); basis bv = basis(v);
                allocate a: F64<RR>[2]; allocate b: F64<RR>[2]; allocate c: F64<RR>[1];
                borrow wa = write(a, layout(0, 1, 2, 1, false));
                fill(wa, f64_bits(0)); release(wa);
                borrow wb = write(b, layout(0, 2, 1, 2, false));
                store(wb, 0, 0, f64_bits(0)); store(wb, 1, 0, f64_bits({negative})); release(wb);
                borrow wc = write(c, layout(0, 1, 1, 1, false));
                fill(wc, f64_bits(0)); release(wc);
                borrow ra = read(a, layout(0, 1, 2, 1, false));
                borrow rb = read(b, layout(0, 2, 1, 2, false));
                borrow rc = read_write(c, layout(0, 1, 1, 1, false));
                map left = view(ra, bv, bu); map right = view(rb, bu, bv);
                map destination = view(rc, bu, bu);
                gemm(left, right, destination, accumulate, NativeFast,
                     alpha=f64_bits({minus_one}), beta=f64_bits({minus_one}));
                expect(rc, 0, 0, f64_bits({expected}));
                release(rc); release(rb); release(ra); drop(c); drop(b); drop(a);
                value {{ () }}
            }}",
            minus_one = (-1.0_f64).to_bits()
        );
        let s = fixture(&source);
        s.write("src/main.vast", "mod profiles; mod real; resource fn main() -> Int { call real::product() -> (); value { 0 } }");
        success(
            &command(&s, "build")
                .args(["-o", "program"])
                .args(&options)
                .output()
                .unwrap(),
        );
        let output = Command::new(s.0.join("program")).output().unwrap();
        if expected == negative {
            assert_eq!(common::ran(&output), common::exits(0));
        } else {
            let error = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(1), "{error}");
            assert!(error.contains("E_NATIVE_EXPECT"), "{error}");
            assert!(
                error.contains(&format!("holds f64_bits({negative}); expected f64_bits(0)")),
                "{error}"
            );
        }
    }
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn numerical_coefficients_build_execute_computed_real_complex_scalars() {
    let options = common::numerical_build_options(None);
    for (real, complex) in [
        (coefficient_source(false), coefficient_source(true)),
        (
            exact_coefficient_source(false),
            exact_coefficient_source(true),
        ),
        (
            half_accumulated(REAL, false),
            half_accumulated(COMPLEX, true),
        ),
    ] {
        let s = fixture(&real);
        s.write("src/complex/mod.vast", &complex);
        let mut build = command(&s, "build");
        build.args(["-o", "program"]).args(&options);
        success(&build.output().unwrap());
        let output = Command::new(s.0.join("program")).output().unwrap();
        // The example's entry point returns 0 (#836).
        assert_eq!(common::ran(&output), common::exits(0));
    }
}

// #863: Lake runs `LEAN_CC` from the generated project, so the driver
// resolves a relative `--native-cc` against the directory where it runs. The
// wrapper records its use and runs the compiler of the CI job (or `cc`).
#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn relative_native_compiler_resolves_from_the_invocation_directory() {
    let s = fixture(REAL);
    std::fs::create_dir(s.0.join("tools")).unwrap();
    let wrapper = s.0.join("tools/localcc");
    std::fs::write(
        &wrapper,
        "#!/bin/sh\ntouch \"$(dirname \"$0\")/used\"\nexec \"${VASTITAS_TEST_NATIVE_CC:-cc}\" \"$@\"\n",
    )
    .unwrap();
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    let mut build = command(&s, "build");
    build.args([
        "-o",
        "program",
        "--openblas-prefix",
        &common::openblas_prefix(),
        "--native-cc",
        "./tools/localcc",
    ]);
    success(&build.output().unwrap());
    assert!(s.0.join("tools/used").exists(), "the wrapper was not run");
    let output = Command::new(s.0.join("program")).output().unwrap();
    // The example's entry point returns 0 (#836).
    assert_eq!(common::ran(&output), common::exits(0));
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn four_representations_execute_through_forwarded_public_maps() {
    let s = four_products();
    let mut build = command(&s, "build");
    build
        .args(["-o", "program"])
        .args(common::numerical_build_options(None));
    success(&build.output().unwrap());
    let reference = Command::new(s.0.join("program")).output().unwrap();
    assert_eq!(reference.status.code(), Some(0));
    assert!(reference.stdout.is_empty() && reference.stderr.is_empty());
    #[cfg(feature = "llvm-native")]
    check_forwarded_llvm(&s, &reference);
}

#[cfg(feature = "llvm-native")]
fn check_forwarded_llvm(s: &Scratch, reference: &std::process::Output) {
    let build = |output: &str, options: &[String]| {
        command(s, "build")
            .args(["--llvm-preview", "-o", output])
            .args(options)
            .output()
            .unwrap()
    };
    let options = common::numerical_build_options(None);
    success(&build("program", &options));
    let actual = Command::new(s.0.join("program")).output().unwrap();
    assert_eq!(actual.status, reference.status);
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.stderr, reference.stderr);
    let installed = std::fs::read(s.0.join("program")).unwrap();
    common::expect_code(&build("program", &[]), "E_BUILD");
    common::expect_code(
        &build("program", &["--openblas-prefix".into(), "missing".into()]),
        "E_BUILD",
    );
    assert_eq!(std::fs::read(s.0.join("program")).unwrap(), installed);
    let header = std::path::Path::new(&common::openblas_prefix()).join("include/cblas.h");
    symlink(&header, s.0.join("header-alias")).unwrap();
    common::expect_code(&build("header-alias", &options), "E_OUTPUT");
}

#[test]
fn public_maps_check_domain_and_precision_before_emitting_gemm() {
    let s = four_products();
    success(&command(&s, "check").output().unwrap());
    let preview = command(&s, "check")
        .args([
            "--llvm-preview",
            "--target-triple",
            "aarch64-apple-darwin",
            "--data-layout",
            "e-m:o-i64:64-n32:64-S128",
        ])
        .output()
        .unwrap();
    success(&preview);
    let module_text = std::str::from_utf8(&preview.stdout).unwrap();
    let calls: Vec<_> = module_text
        .lines()
        .filter_map(|line| {
            let (_, operands) = line.split_once("call i32 @vq_storage_gemm(ptr %arena, i64 ")?;
            operands.split_once(',').map(|(tag, _)| tag)
        })
        .collect();
    assert_eq!(calls, ["0", "0", "1", "1", "2", "2", "3", "3"]);
    assert!(!module_text.contains("fadd ") && !module_text.contains("fmul "));
    let wire = captured(&s);
    for (module_name, wrong_scalar, code) in [
        ("real", "f64", "E_RESOURCE_GEMM"),
        ("complex", "f64", "E_NUMERICAL_TYPE"),
    ] {
        let mut forged = wire.clone();
        let body = module(&mut forged, module_name)["resource_functions"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|f| f["name"] == "product32")
            .unwrap()
            .get_mut("body")
            .unwrap()
            .as_array_mut()
            .unwrap();
        let allocation = body
            .iter_mut()
            .filter_map(|stmt| stmt.get_mut("action"))
            .find(|a| a["op"] == "allocate" && a["owner"] == "c")
            .unwrap();
        allocation["scalar"] = json!(wrong_scalar);
        for mode in ["check", "check-entry"] {
            common::assert_wire_rejected(&kernel(&forged, mode), code);
        }
    }
}

#[test]
fn rank_two_tensor_and_explicit_map_share_cells_without_sharing_map_authority() {
    let source = common::checked_replace(
        REAL,
        "    map left = view(input_a, bv, bw);",
        "    tensor entries = view2(input_a, bw, bv);\n    map left = view(input_a, bv, bw);",
    );
    let example = fixture(&source);
    success(&command(&example, "check").output().unwrap());

    let invalid = common::checked_replace(
        &source,
        "gemm(left, right, destination, overwrite, NativeFast);",
        "gemm(entries, right, destination, overwrite, NativeFast);",
    );
    example.write("src/real/mod.vast", &invalid);
    let error = common::expect_code(
        &command(&example, "check").output().unwrap(),
        "E_NUMERICAL_TYPE",
    );
    assert!(error.contains("GEMM operands must be explicit typed map views"));
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn numerical_inputs_build_execute_nested_real_complex_products() {
    let options = common::numerical_build_options(None);
    let s = fixture(&with_interfaces(REAL, "RealSmooth"));
    s.write(
        "src/complex/mod.vast",
        &with_interfaces(COMPLEX, "ComplexSmooth"),
    );
    let mut build = command(&s, "build");
    build.args(["-o", "program"]).args(&options);
    success(&build.output().unwrap());
    let output = Command::new(s.0.join("program")).output().unwrap();
    // The example's entry point returns 0 (#836).
    assert_eq!(common::ran(&output), common::exits(0));
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn public_real_complex_products_build_execute_and_keep_output_protection() {
    let prefix = common::openblas_prefix();
    let s = fixture(REAL);
    // Spaces and quotes in the dependency path exercise generated Lake data
    // escaping, not shell evaluation.
    let linked = s.0.join("BLAS \"quoted\" prefix");
    std::fs::create_dir(&linked).unwrap();
    let prefix = std::fs::canonicalize(prefix).unwrap();
    symlink(prefix.join("include"), linked.join("include")).unwrap();
    symlink(prefix.join("lib"), linked.join("lib")).unwrap();
    let build = |output: &str| {
        let mut command = command(&s, "build");
        command
            .args(["-o", output, "--openblas-prefix"])
            .arg(&linked)
            .args(common::native_cc_options(None));
        command.output().unwrap()
    };
    success(&build("program"));
    let result = Command::new(s.0.join("program")).output().unwrap();
    // The example's entry point returns 0 (#836).
    assert_eq!(common::ran(&result), common::exits(0));
    s.write(
        "src/real/mod.vast",
        &REAL.replace(
            "expect(updated, 0, 0, f64_bits(4633359591634108416))",
            "expect(updated, 0, 0, f64_bits(0))",
        ),
    );
    success(&build("failure"));
    let result = Command::new(s.0.join("failure")).output().unwrap();
    assert!(!result.status.success());
    common::expect_code(&result, "E_NATIVE_EXPECT");
    assert!(result.stdout.is_empty());
    let existing = std::fs::read(s.0.join("program")).unwrap();
    s.write(
        "src/real/mod.vast",
        &REAL.replace("view(output, bu, bw)", "view(output, bw, bw)"),
    );
    let result = build("program");
    assert!(!result.status.success());
    assert_eq!(std::fs::read(s.0.join("program")).unwrap(), existing);
}

const TRANSFORMS: &str =
    include_str!("../examples/packages/numerical/linear-transforms/src/main.vast");

fn transform_fixture(source: &str) -> Scratch {
    common::example_package(
        "typed linear transforms",
        "examples/packages/numerical/linear-transforms",
        &[("src/main.vast", source)],
    )
}

fn transform_body(raw: &mut Value) -> &mut Vec<Value> {
    raw["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|module| module["path"] == json!([]))
        .unwrap()["resource_functions"][0]["body"]
        .as_array_mut()
        .unwrap()
}

fn real_transforms() -> String {
    TRANSFORMS
        .replace("ComplexSmooth", "RealSmooth")
        .replace("F64<CC>", "F64<RR>")
        .replace(
            "complex_bits(0, 4607182418800017408)",
            "f64_bits(4611686018427387904)",
        )
        .replace(
            "complex_bits(0, 13830554455654793216)",
            "f64_bits(4611686018427387904)",
        )
        .replace(
            "complex_bits(4607182418800017408, 0)",
            "f64_bits(4607182418800017408)",
        )
}

#[test]
fn typed_linear_transforms_check_preserve_views_and_reject_bad_authority() {
    for source in [TRANSFORMS.to_owned(), real_transforms()] {
        let s = transform_fixture(&source);
        success(&command(&s, "check").output().unwrap());
        let response = common::renderer_model(captured(&s));
        assert_eq!(response["ok"], true, "{response}");
        let generated = response["lean_source"].as_str().unwrap();
        assert_eq!(generated.matches("allocate arena").count(), 3);
        assert_eq!(
            generated.matches("VastitasGemmNative.gemm arena").count(),
            3
        );
        assert!(!generated.contains("copy arena"));
    }
    for (old, new, code) in [
        (
            "space vd = dual(v);",
            "space vd = conjugate(v, sigma);",
            "E_NUMERICAL_TYPE",
        ),
        ("derived(bv, vd)", "basis(vd)", "E_NUMERICAL_TYPE"),
        ("derived(bv, vd)", "derived(bw, vd)", "E_NUMERICAL_TYPE"),
        (
            "dual(input, bwd, bvd)",
            "dual(input, bvd, bwd)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "conjugate(input, bvc, bwc, sigma)",
            "dual(input, bvc, bwc)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "adjoint(input, hv, hw)",
            "adjoint(input, hv, input)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "adjoint(input, hv, hw)",
            "adjoint(input, hw, hv)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "orthonormal(bv, sigma)",
            "scaled_identity(bv, sigma, 2)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "orthonormal(bv, sigma)",
            "scaled_identity(bv, sigma, 0)",
            "E_NUMERICAL_TYPE",
        ),
        (
            "diagonal(bw, sigma, [1])",
            "diagonal(bw, sigma, [1, 1])",
            "E_NUMERICAL_TYPE",
        ),
        (
            "diagonal(bw, sigma, [1])",
            "diagonal(bw, sigma, [0])",
            "E_NUMERICAL_TYPE",
        ),
        (
            "hv: OrthonormalMetric<bv, sigma>",
            "hv: Metric<bv, sigma>",
            "E_NUMERICAL_TYPE",
        ),
        (
            "involution sigma = canonical(v);",
            "space real_base = linear(profiles::RealSmooth, 1); involution sigma = canonical(real_base);",
            "E_NUMERICAL_TYPE",
        ),
        (
            "map transformed = dual(input, bwd, bvd);",
            "map transformed = dual(input, bwd, bvd); release(input);",
            "E_RESOURCE_LOAN",
        ),
        (
            "release(transformed);",
            "release(transformed); release(transformed);",
            "E_RESOURCE_LOAN",
        ),
        ("release(transformed);", "", "E_RESOURCE_LOAN"),
    ] {
        let changed = TRANSFORMS.replace(old, new);
        assert_ne!(changed, TRANSFORMS, "ineffective source mutation: {old}");
        rejection(&transform_fixture(&changed), code);
    }
}

#[test]
fn typed_linear_transform_wire_rejects_forged_evidence() {
    let raw = captured(&transform_fixture(TRANSFORMS));
    for (name, key, value, expected) in [
        ("vd", "parent", json!("w"), "E_NUMERICAL_TYPE"),
        ("bvd", "parent", json!("bw"), "E_NUMERICAL_TYPE"),
        ("vc", "involution", json!("v"), "E_NUMERICAL_TYPE"),
        (
            "hv",
            "gram",
            json!({"kind":"scaled_identity", "entry":"2"}),
            "E_NUMERICAL_TYPE",
        ),
        (
            "hv",
            "gram",
            json!({"kind":"scaled_identity", "entry":"NaN"}),
            "E_PROTOCOL",
        ),
        (
            "hv",
            "gram",
            json!({"kind":"identity", "orthonormal":true}),
            "E_PROTOCOL",
        ),
        ("hv", "checked", json!(true), "E_PROTOCOL"),
        ("sigma", "coefficient", json!("complex"), "E_PROTOCOL"),
    ] {
        let mut changed = raw.clone();
        local_operation(transform_body(&mut changed), name)[key] = value;
        let response = kernel(changed, "check-entry");
        assert_eq!(response["ok"], false, "{name}/{key}: {response}");
        common::assert_wire_rejected(&response, expected);
    }
    for field in ["conjugate", "allocation", "origin", "checked"] {
        let mut changed = raw.clone();
        let functions = changed["packages"][0]["modules"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|m| m["path"] == json!([]))
            .unwrap()["resource_functions"]
            .as_array_mut()
            .unwrap();
        let helper = functions
            .iter_mut()
            .find(|f| f["name"] == "adjoint_into")
            .unwrap();
        helper["body"][0]["operation"]["operation"][field] = json!(true);
        let response = kernel(changed, "check-entry");
        common::assert_wire_rejected(&response, "E_PROTOCOL");
    }
}

#[test]
fn typed_transform_metadata_builds_without_openblas_and_checks_unused_helpers() {
    let start = TRANSFORMS.find("    allocate a:").unwrap();
    let end = TRANSFORMS.find("\nresource fn dual_into").unwrap();
    let source = format!(
        "{}    value {{ 42 }}\n}}\n{}",
        &TRANSFORMS[..start],
        &TRANSFORMS[end..]
    );
    let s = transform_fixture(&source);
    assert_eq!(s.check_build_and_run("Vastitas.toml"), common::exits(42));
    // Removing calls does not bypass independent checking of invalid bodies.
    s.write(
        "src/main.vast",
        &source.replace("dual(input, bwd, bvd)", "dual(input, bvd, bwd)"),
    );
    let original = std::fs::read(s.0.join("program")).unwrap();
    let failed = command(&s, "build")
        .args(["-o", "program"])
        .output()
        .unwrap();
    assert!(!failed.status.success());
    assert_eq!(std::fs::read(s.0.join("program")).unwrap(), original);
}

fn rectangular_transform_source(complex: bool, kind: &str) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let width = if complex { 16 } else { 8 };
    let literal = |re: f64, im: f64| {
        if complex {
            format!("complex_bits({}, {})", re.to_bits(), im.to_bits())
        } else {
            format!("f64_bits({})", re.to_bits())
        }
    };
    let transpose = kind != "conjugate";
    let conjugate = kind != "dual";
    let (input_space, output_space, input_basis, output_basis, operation) = match kind {
        "dual" => ("wd", "vd", "bwd", "bvd", "dual(original, bwd, bvd)"),
        "conjugate" => (
            "vc",
            "wc",
            "bvc",
            "bwc",
            "conjugate(original, bvc, bwc, sigma)",
        ),
        "adjoint" => ("w", "v", "bw", "bv", "adjoint(original, hv, hw)"),
        _ => panic!("unknown transform"),
    };
    let (rows, columns) = if transpose { (3, 2) } else { (2, 3) };
    let input = format!("layout({width}, 2, 3, 4, false)");
    let identity = format!(
        "layout({width}, {columns}, {columns}, {}, false)",
        columns + 2
    );
    let output = format!("layout({width}, {rows}, {columns}, {}, false)", rows + 2);
    let mut source = format!("mod profiles; resource fn main() -> Int {{
        space v = linear(profiles::{profile}, 3); space w = linear(profiles::{profile}, 2);
        basis bv = basis(v); basis bw = basis(w); involution sigma = canonical(v);
        space vd = dual(v); space wd = dual(w); basis bvd = derived(bv, vd); basis bwd = derived(bw, wd);
        space vc = conjugate(v, sigma); space wc = conjugate(w, sigma);
        basis bvc = derived(bv, vc); basis bwc = derived(bw, wc);
        metric hv = orthonormal(bv, sigma); metric hw = orthonormal(bw, sigma);
        allocate a: {scalar}[13]; allocate b: {scalar}[{}]; allocate c: {scalar}[{}];
        borrow wa = write(a, {input});", 1+(columns+2)*columns, 1+(rows+2)*columns);
    for i in 0..2 {
        for j in 0..3 {
            let re = (i * 3 + j + 1) as f64;
            source += &format!("store(wa, {i}, {j}, {});", literal(re, re + 6.0));
        }
    }
    source += &format!("release(wa); borrow wb = write(b, {identity});");
    for i in 0..columns {
        for j in 0..columns {
            source += &format!(
                "store(wb, {i}, {j}, {});",
                literal(if i == j { 1.0 } else { 0.0 }, 0.0)
            );
        }
    }
    source += &format!("release(wb); borrow ra = read(a, {input}); borrow rb = read(b, {identity});
        borrow wc_out = write(c, {output}); map original = view(ra, bv, bw); map transformed = {operation};
        map unit = view(rb, {input_basis}, {input_basis}); map destination = view(wc_out, {input_basis}, {output_basis});
        call multiply({input_space}, {output_space}, {input_basis}, {output_basis}, transformed, unit, destination) -> ();
        release(transformed); release(wc_out); borrow result = read(c, {output});");
    for i in 0..rows {
        for j in 0..columns {
            let (r, c) = if transpose { (j, i) } else { (i, j) };
            let re = (r * 3 + c + 1) as f64;
            source += &format!(
                "expect(result, {i}, {j}, {});",
                literal(re, (re + 6.0) * if conjugate { -1.0 } else { 1.0 })
            );
        }
    }
    source += &format!("release(result); release(ra); release(rb); drop(a); drop(b); drop(c); value {{ 42 }} }}
        resource fn multiply(u: Space<profiles::{profile}, {columns}>, z: Space<profiles::{profile}, {rows}>,
            bu: Basis<u>, bz: Basis<z>, left: ReadMap<bu, bz>, right: ReadMap<bu, bu>,
            output: WriteMap<bu, bz> initializes) -> Unit {{
            gemm(left, right, output, overwrite, NativeFast); value {{ () }} }}");
    source
}

#[test]
fn typed_rectangular_transforms_check_all_endpoint_directions() {
    for complex in [false, true] {
        for kind in ["dual", "conjugate", "adjoint"] {
            let source = rectangular_transform_source(complex, kind);
            success(
                &command(&transform_fixture(&source), "check")
                    .output()
                    .unwrap(),
            );
        }
    }
    let owned = owned_transform_source();
    success(
        &command(&transform_fixture(&owned), "check")
            .output()
            .unwrap(),
    );
    rejection(
        &transform_fixture(&owned.replace("made: OwnedMap<bu, bz>", "made: OwnedMap<bz, bu>")),
        "E_NUMERICAL_TYPE",
    );
}

fn owned_transform_source() -> String {
    // Materialize the transformed map in a callee-owned padded destination,
    // then return its exact caller-selected dual bases and allocation.
    let mut source = rectangular_transform_source(true, "dual");
    for (old, new) in [
        ("allocate c: F64<CC>[11];", ""),
        ("borrow wc_out = write(c, layout(16, 3, 2, 5, false));", ""),
        ("map destination = view(wc_out, bwd, bvd);", ""),
        (
            "call multiply(wd, vd, bwd, bvd, transformed, unit, destination) -> ();",
            "call multiply(wd, vd, bwd, bvd, transformed, unit) -> (made);",
        ),
        (
            "release(wc_out); borrow result = read(c, layout(16, 3, 2, 5, false));",
            "borrow result = read(made);",
        ),
        ("drop(c);", "drop(made);"),
        (
            "right: ReadMap<bu, bu>,\n            output: WriteMap<bu, bz> initializes) -> Unit",
            "right: ReadMap<bu, bu>) returns(made: OwnedMap<bu, bz>) -> Unit",
        ),
        (
            "gemm(left, right, output, overwrite, NativeFast);",
            "allocate c: F64<CC>[11]; borrow wc_out = write(c, layout(16, 3, 2, 5, false));
          map output = view(wc_out, bu, bz); gemm(left, right, output, overwrite, NativeFast);
          release(wc_out); map made = owned(c, layout(16, 3, 2, 5, false), bu, bz);",
        ),
    ] {
        assert!(
            source.contains(old),
            "ineffective owned transform source edit: {old}"
        );
        source = source.replace(old, new);
    }
    source
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn typed_linear_transforms_build_execute_real_complex_and_rectangular_calls() {
    let options = common::numerical_build_options(None);
    // The example's entry point returns 0 (#836); the rectangular programs
    // return 42.
    let mut sources = vec![(TRANSFORMS.to_owned(), 0), (real_transforms(), 0)];
    sources.push((owned_transform_source(), 42));
    for complex in [false, true] {
        for kind in ["dual", "conjugate", "adjoint"] {
            sources.push((rectangular_transform_source(complex, kind), 42));
        }
    }
    for (source, status) in sources {
        let s = transform_fixture(&source);
        let mut build = command(&s, "build");
        build.args(["-o", "program"]).args(&options);
        success(&build.output().unwrap());
        let result = Command::new(s.0.join("program")).output().unwrap();
        assert_eq!(common::ran(&result), common::exits(status));
    }
}

const NETWORK_REAL: &str =
    include_str!("../examples/packages/numerical/finite_network/src/real/mod.vast");
const NETWORK_COMPLEX: &str =
    include_str!("../examples/packages/numerical/finite_network/src/complex/mod.vast");

fn network_statement<'a>(raw: &'a mut Value, name: &str) -> &'a mut Value {
    numerical_body(raw, name)
        .iter_mut()
        .find(|s| s["kind"] == "network")
        .unwrap()
}

fn network_reuse(complex: bool) -> String {
    let profile = if complex {
        "ComplexSmooth"
    } else {
        "RealSmooth"
    };
    let scalar = if complex { "F64<CC>" } else { "F64<RR>" };
    let input = if complex {
        format!("complex_bits({}, {})", 2.0_f64.to_bits(), 3.0_f64.to_bits())
    } else {
        format!("f64_bits({})", 2.0_f64.to_bits())
    };
    // (2+3i)^2 = -5+12i, not the Hermitian result 13.
    let expected = if complex {
        format!(
            "complex_bits({}, {})",
            (-5.0_f64).to_bits(),
            12.0_f64.to_bits()
        )
    } else {
        format!("f64_bits({})", 4.0_f64.to_bits())
    };
    format!(
        "pub resource fn product() -> Unit {{
        space v = linear(super::profiles::{profile}, 1); basis bv = basis(v);
        allocate a: {scalar}[1]; allocate c: {scalar}[1];
        borrow init = write(a, layout(0, 1, 1, 1, false)); fill(init, {input}); release(init);
        borrow read = read(a, layout(0, 1, 1, 1, false)); map same = view(read, bv, bv);
        borrow write = write(c, layout(0, 1, 1, 1, false)); map destination = view(write, bv, bv);
        contract(destination, NativeFast) {{
            occurrence a = same; occurrence b = same;
            edge(a.input, b.output); input(b.input); output(a.output);
        }}
        release(write); release(read);
        borrow result = read(c, layout(0, 1, 1, 1, false)); expect(result, 0, 0, {expected});
        release(result); drop(a); drop(c); value {{ () }}
    }}"
    )
}

#[test]
fn finite_network_public_source_has_deterministic_gemm_and_no_port_allocations() {
    let s = fixture(NETWORK_REAL);
    s.write("src/complex/mod.vast", NETWORK_COMPLEX);
    success(&command(&s, "check").output().unwrap());
    let raw = captured(&s);
    let response = common::renderer_model(&raw);
    assert_eq!(response["ok"], true, "{response}");
    let generated = response["lean_source"].as_str().unwrap();
    assert_eq!(generated.matches("allocate arena").count(), 6);
    assert_eq!(
        generated.matches("VastitasGemmNative.gemm arena").count(),
        2
    );
    assert!(!generated.contains("copy arena"));
    let mut reordered = raw.clone();
    network_statement(&mut reordered, "real")["graph"]["occurrences"]
        .as_array_mut()
        .unwrap()
        .reverse();
    assert_eq!(
        common::renderer_model(&reordered)["lean_source"],
        response["lean_source"]
    );
    {
        let (real, complex) = (network_reuse(false), network_reuse(true));
        let reuse = fixture(&real);
        reuse.write("src/complex/mod.vast", &complex);
        success(&command(&reuse, "check").output().unwrap());
        let emission = common::renderer_model(captured(&reuse));
        assert_eq!(emission["ok"], true, "{emission}");
        let code = emission["lean_source"].as_str().unwrap();
        assert_eq!(code.matches("allocate arena").count(), 4);
        assert!(!code.contains("copy arena"));
    }
}

#[test]
fn finite_network_source_rejects_invalid_ports_and_unlicensed_identifications() {
    for (before, after) in [
        ("occurrence b = right;", "occurrence a = right;"),
        ("input(b.input);", "input(a.input);"),
        ("output(a.output);", ""),
        ("output(a.output);", "output(unknown.output);"),
        ("edge(a.input, b.output);", "edge(a.output, b.output);"),
        ("edge(a.input, b.output);", "edge(a.input, b.input);"),
        (
            "input(b.input);\n        output(a.output);",
            "input(a.output); output(b.input);",
        ),
        (
            "map right = view(input_b, bu, bv);",
            "space other = linear(super::profiles::RealSmooth, 3); basis bo = basis(other); map right = view(input_b, bu, bo);",
        ),
        (
            "map right = view(input_b, bu, bv);",
            "basis bo = basis(v); map right = view(input_b, bu, bo);",
        ),
        (
            "map right = view(input_b, bu, bv);",
            "space dv = dual(v); basis bdv = derived(bv, dv); map right = view(input_b, bu, bdv);",
        ),
        (
            "map right = view(input_b, bu, bv);",
            "involution sigma = canonical(v); space cv = conjugate(v, sigma); basis bcv = derived(bv, cv); map right = view(input_b, bu, bcv);",
        ),
    ] {
        assert!(NETWORK_REAL.contains(before));
        rejection(&fixture(&NETWORK_REAL.replace(before, after)), "E_NETWORK");
    }
    // Exact destination endpoints and live storage still use existing checkers.
    rejection(
        &fixture(&NETWORK_REAL.replace(
            "map destination = view(output, bu, bw);",
            "map destination = view(output, bw, bu);",
        )),
        "E_NUMERICAL_TYPE",
    );
    rejection(
        &fixture(&NETWORK_REAL.replace(
            "contract(destination",
            "release(input_a); contract(destination",
        )),
        "E_NUMERICAL_TYPE",
    );
    rejection(
        &fixture(&network_reuse(false).replace("contract(destination", "contract(same")),
        "E_RESOURCE_ACCESS",
    );
    let unused = fixture(&NETWORK_REAL.replace("input(b.input);", "input(a.input);"));
    unused.write(
        "src/main.vast",
        "mod real; mod complex; mod profiles; fn main() -> Int { 42 }",
    );
    rejection(&unused, "E_NETWORK");
    let branch = NETWORK_REAL.replace("    contract(destination, NativeFast) {", "    if true { gemm(left, right, destination, overwrite, NativeFast); } else { contract(destination, NativeFast) {")
        .replace("output(a.output);\n    }", "output(a.output);\n    } }")
        .replace("input(b.input);", "input(a.input);");
    rejection(&fixture(&branch), "E_NETWORK");
}

#[test]
fn finite_network_wire_is_independently_checked_and_fails_closed() {
    let s = fixture(NETWORK_REAL);
    let raw = captured(&s);
    for field in [
        "conjugate",
        "metric",
        "dual_conversion",
        "certificate",
        "schedule",
    ] {
        let mut changed = raw.clone();
        network_statement(&mut changed, "real")[field] = json!(true);
        assert_rejected(changed, "E_PROTOCOL");
    }
    for path in ["graph", "occurrence", "edge", "port"] {
        let mut changed = raw.clone();
        let graph = &mut network_statement(&mut changed, "real")["graph"];
        let target = match path {
            "graph" => graph,
            "occurrence" => &mut graph["occurrences"][0],
            "edge" => &mut graph["edges"][0],
            _ => &mut graph["edges"][0]["dual"],
        };
        target["conjugate"] = json!(true);
        assert_rejected(changed, "E_PROTOCOL");
    }
    for (field, value) in [
        ("inputs", json!([])),
        ("occurrences", json!([])),
        ("edges", json!([])),
    ] {
        let mut changed = raw.clone();
        network_statement(&mut changed, "real")["graph"][field] = value;
        assert_rejected(changed, "E_PROTOCOL");
    }
    for role in ["dual", "conjugate", "adjoint"] {
        let mut changed = raw.clone();
        network_statement(&mut changed, "real")["graph"]["edges"][0]["dual"]["role"] = json!(role);
        assert_rejected(changed, "E_PROTOCOL");
    }
    let mut changed = raw.clone();
    network_statement(&mut changed, "real")["graph"]["inputs"][0]["occurrence"] = json!("a");
    assert_rejected(changed, "E_NETWORK");
    let mut changed = raw.clone();
    local_operation(numerical_body(&mut changed, "real"), "right")["target"] = json!("bw");
    assert_rejected(changed, "E_NUMERICAL_TYPE");
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn finite_network_build_execute_rectangular_complex_reuse_and_calls() {
    let options = common::numerical_build_options(None);
    let nested = |source: &str, profile: &str| {
        with_interfaces(source, profile)
        .replace("gemm(left, right, destination, overwrite, NativeFast);", "contract(destination, NativeFast) { occurrence a = left; occurrence b = right; edge(a.input, b.output); input(b.input); output(a.output); }")
    };
    let branched_real = NETWORK_REAL
        .replace("    contract(destination, NativeFast) {", "    if true { contract(destination, NativeFast) {")
        .replace("output(a.output);\n    }", "output(a.output);\n    } } else { gemm(left, right, destination, overwrite, NativeFast); }");
    let branched_complex = NETWORK_COMPLEX
        .replace("    contract(destination, NativeFast) {", "    if false { gemm(left, right, destination, overwrite, NativeFast); } else { contract(destination, NativeFast) {")
        .replace("output(a.output);\n    }", "output(a.output);\n    } }");
    for (real, complex) in [
        (NETWORK_REAL.to_owned(), NETWORK_COMPLEX.to_owned()),
        (branched_real, branched_complex),
        (network_reuse(false), network_reuse(true)),
        (nested(REAL, "RealSmooth"), nested(COMPLEX, "ComplexSmooth")),
    ] {
        let s = fixture(&real);
        s.write("src/complex/mod.vast", &complex);
        success(&command(&s, "check").output().unwrap());
        let mut build = command(&s, "build");
        build.args(["-o", "program"]).args(&options);
        success(&build.output().unwrap());
        let output = Command::new(s.0.join("program")).output().unwrap();
        // The example's entry point returns 0 (#836).
        assert_eq!(common::ran(&output), common::exits(0));
    }
}

#[test]
fn finite_network_unused_bodies_keep_ordinary_build_independent_of_blas() {
    let s = fixture(NETWORK_REAL);
    s.write("src/complex/mod.vast", NETWORK_COMPLEX);
    s.write(
        "src/main.vast",
        "mod real; mod complex; mod profiles; fn main() -> Int { 42 }",
    );
    success(&command(&s, "check").output().unwrap());
    let emission = common::renderer_model(captured(&s));
    assert_eq!(emission["ok"], true, "{emission}");
    assert_eq!(emission["numerical_runtime"], false);
    assert_eq!(s.check_build_and_run("Vastitas.toml"), common::exits(42));
}

#[test]
fn finite_network_preserves_explicit_transformed_map_authority() {
    for kind in ["dual", "conjugate", "adjoint"] {
        let source = rectangular_transform_source(true, kind).replace(
            "gemm(left, right, output, overwrite, NativeFast);",
            "contract(output, NativeFast) { occurrence a = left; occurrence b = right; edge(a.input, b.output); input(b.input); output(a.output); }",
        );
        success(
            &command(&transform_fixture(&source), "check")
                .output()
                .unwrap(),
        );
    }
}

const EVALUATION: &str =
    include_str!("../examples/packages/numerical/vector-evaluation/src/main.vast");

fn evaluation_fixture(source: &str) -> Scratch {
    common::example_package(
        "bilinear vector evaluation",
        "examples/packages/numerical/vector-evaluation",
        &[("src/main.vast", source)],
    )
}

fn evaluation_source(complex: bool, dimension: usize, transposed: bool) -> String {
    let layout = if transposed {
        format!("layout(16, 1, {dimension}, 2, true)")
    } else {
        format!("layout(16, {dimension}, 1, {}, false)", dimension + 2)
    };
    let mut source = EVALUATION
        .replace("ComplexSmooth, 1)", &format!("ComplexSmooth, {dimension})"))
        .replace("ComplexSmooth, 1>", &format!("ComplexSmooth, {dimension}>"))
        .replace(
            "input: F64<CC>[4]",
            &format!("input: F64<CC>[{}]", 2 * dimension + 2),
        )
        .replace(
            "write(input, layout(16, 1, 1, 3, false))",
            &format!("write(input, {layout})"),
        )
        .replace(
            "read(input, layout(16, 1, 1, 3, false))",
            &format!("read(input, {layout})"),
        );
    let literal = |n: f64| {
        if complex {
            format!("complex_bits({}, 0)", n.to_bits())
        } else {
            format!("f64_bits({})", n.to_bits())
        }
    };
    // The zero-inner convention writes positive zero, including for an empty dual evaluation.
    let dual = if complex && dimension != 0 {
        -(dimension as f64)
    } else {
        4.0 * dimension as f64
    };
    let hermitian = if complex {
        dimension as f64
    } else {
        4.0 * dimension as f64
    };
    source = source
        .replace("complex_bits(13830554455654793216, 0)", &literal(dual))
        .replace("complex_bits(4607182418800017408, 0)", &literal(hermitian));
    if !complex {
        source = source
            .replace("ComplexSmooth", "RealSmooth")
            .replace("F64<CC>", "F64<RR>")
            .replace(
                "complex_bits(0, 4607182418800017408)",
                "f64_bits(4611686018427387904)",
            );
    }
    source
}

fn evaluation_extra_sources() -> [String; 4] {
    let mixed = EVALUATION
        .replace(
            "complex_bits(0, 4607182418800017408)",
            "complex_bits(4607182418800017408, 4611686018427387904)",
        )
        .replace(
            "complex_bits(13830554455654793216, 0)",
            "complex_bits(13837309855095848960, 4616189618054758400)",
        )
        .replace(
            "complex_bits(4607182418800017408, 0)",
            "complex_bits(4617315517961601024, 0)",
        );
    let accumulated = EVALUATION.replace("    call hermitian_value(v, bv", "    evaluate(phi, x, checked_out, accumulate, NativeFast, alpha=complex_bits(0, 4607182418800017408), beta=complex_bits(4611686018427387904, 0));\n    expect(checked_out, 0, 0, complex_bits(13835058055282163712, 13830554455654793216));\n    call hermitian_value(v, bv");
    let combined = |condition| {
        EVALUATION.replace(
            "    call algebraic(v, bv, vd, bvd, phi, x, out) -> ();",
            &format!(
                r#"    map tensor = view(read_input, bv, bv);
    map destination = view(out, bv, bv);
    if {condition} {{
        contract(destination, NativeFast) {{
            occurrence a = tensor; occurrence b = tensor;
            edge(a.input, b.output); input(b.input); output(a.output);
        }}
        call algebraic(v, bv, vd, bvd, phi, x, out) -> ();
    }} else {{
        call algebraic(v, bv, vd, bvd, phi, x, out) -> ();
        contract(destination, NativeFast) {{
            occurrence a = tensor; occurrence b = tensor;
            edge(a.input, b.output); input(b.input); output(a.output);
        }}
    }}"#
            ),
        )
    };
    [mixed, accumulated, combined(true), combined(false)]
}

#[test]
fn vector_evaluation_checks_nominal_roles_loans_and_all_shapes() {
    for complex in [false, true] {
        for dimension in [0, 1, 3] {
            for transposed in [false, true] {
                let s = evaluation_fixture(&evaluation_source(complex, dimension, transposed));
                success(&command(&s, "check").output().unwrap());
                let response = common::renderer_model(captured(&s));
                assert_eq!(response["ok"], true, "{response}");
                let generated = response["lean_source"].as_str().unwrap();
                assert_eq!(generated.matches("allocate arena").count(), 2);
                assert_eq!(
                    generated.matches("VastitasGemmNative.gemm arena").count(),
                    2
                );
                assert!(!generated.contains("copy arena"));
            }
        }
    }
    for (old, new) in [
        (
            "evaluate(phi, x, output, overwrite",
            "evaluate(x, x, output, overwrite",
        ),
        (
            "space vd = dual(v)",
            "space vd = linear(profiles::ComplexSmooth, 1)",
        ),
        ("basis bvd = derived(bv, vd)", "basis bvd = basis(vd)"),
        (
            "vector phi = view(read_input, bvd)",
            "vector phi = view(read_input, bv)",
        ),
        (
            "vector phi = view(read_input, bvd)",
            "vector phi = view(read_input, bvc)",
        ),
        ("conjugate(x, bvc, sigma)", "conjugate(x, bv, sigma)"),
        (
            "hermitian(x, y, output, h, overwrite",
            "evaluate(x, y, output, overwrite",
        ),
        ("h: OrthonormalMetric<bv, sigma>", "h: Metric<bv, sigma>"),
        (
            "metric h = orthonormal(bv, sigma)",
            "metric h = scaled_identity(bv, sigma, 2)",
        ),
        (
            "hermitian(x, y, output, h, overwrite",
            "hermitian(x, y, output, x, overwrite",
        ),
        (
            "evaluate(phi, x, output, overwrite",
            "evaluate(phi, x, output, accumulate",
        ),
        ("release(conjugated);", ""),
        ("release(conjugated);", "release(x); release(conjugated);"),
        ("fill(init, complex_bits(0, 4607182418800017408));", ""),
        ("phi, x, out) -> ()", "phi, x, read_input) -> ()"),
    ] {
        let changed = EVALUATION.replace(old, new);
        assert_ne!(changed, EVALUATION, "ineffective mutation: {old}");
        let result = command(&evaluation_fixture(&changed), "check")
            .output()
            .unwrap();
        assert!(
            !result.status.success(),
            "accepted invalid evaluation: {old} -> {new}"
        );
    }
    for source in evaluation_extra_sources() {
        success(
            &command(&evaluation_fixture(&source), "check")
                .output()
                .unwrap(),
        );
    }
    let aliased_coefficient = evaluation_extra_sources()[1].replace(
        "alpha=complex_bits(0, 4607182418800017408)",
        "alpha=coefficient(checked_out)",
    );
    rejection(
        &evaluation_fixture(&aliased_coefficient),
        "E_RESOURCE_COEFFICIENT",
    );
}

#[test]
fn vector_evaluation_wire_rejects_injected_authority() {
    let raw = captured(&evaluation_fixture(EVALUATION));
    for (name, key, value, code) in [
        ("phi", "basis", json!("bv"), "E_NUMERICAL_TYPE"),
        ("x", "conjugate", json!(true), "E_PROTOCOL"),
        ("x", "origin", json!({"kind":"dual"}), "E_PROTOCOL"),
        ("x", "allocation", json!(0), "E_PROTOCOL"),
        ("x", "checked", json!(true), "E_PROTOCOL"),
    ] {
        let mut changed = raw.clone();
        local_operation(transform_body(&mut changed), name)[key] = value;
        common::assert_wire_rejected(&kernel(changed, "check-entry"), code);
    }
    for field in ["conjugate_left", "loan", "checked", "metric"] {
        let mut changed = raw.clone();
        let root = changed["packages"][0]["modules"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|m| m["path"] == json!([]))
            .unwrap();
        let function = root["resource_functions"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|f| f["name"] == "algebraic")
            .unwrap();
        function["body"][0]["operation"]["operation"][field] = json!(true);
        let response = kernel(changed, "check-entry");
        common::assert_wire_rejected(&response, "E_PROTOCOL");
    }
}

#[test]
fn vector_evaluation_unused_helpers_need_no_blas_but_remain_checked() {
    let start = EVALUATION.find("    allocate input:").unwrap();
    let end = EVALUATION.find("\nresource fn algebraic").unwrap();
    let source = format!(
        "{}    value {{ 42 }}\n}}\n{}",
        &EVALUATION[..start],
        &EVALUATION[end..]
    );
    let s = evaluation_fixture(&source);
    assert_eq!(s.check_build_and_run("Vastitas.toml"), common::exits(42));
    let binary = std::fs::read(s.0.join("program")).unwrap();
    s.write(
        "src/main.vast",
        &source.replace("evaluate(phi, x, output", "evaluate(x, x, output"),
    );
    assert!(
        !command(&s, "build")
            .args(["-o", "program"])
            .output()
            .unwrap()
            .status
            .success()
    );
    assert_eq!(std::fs::read(s.0.join("program")).unwrap(), binary);
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn vector_evaluation_builds_executes_real_complex_empty_and_transposed() {
    let options = common::numerical_build_options(None);
    let mut sources = evaluation_extra_sources().to_vec();
    for complex in [false, true] {
        for dimension in [0, 1, 3] {
            for transposed in [false, true] {
                sources.push(evaluation_source(complex, dimension, transposed));
            }
        }
    }
    for source in sources {
        let s = evaluation_fixture(&source);
        let mut build = command(&s, "build");
        build.args(["-o", "program"]).args(&options);
        success(&build.output().unwrap());
        let result = Command::new(s.0.join("program")).output().unwrap();
        // The example's entry point returns 0 (#836).
        assert_eq!(common::ran(&result), common::exits(0));
    }
}

const CELLS: &str = include_str!("../examples/packages/numerical/vector-cells/src/main.vast");

// The evaluation profiles also declare the complex implementation.
fn cells_fixture(source: &str) -> Scratch {
    common::example_package(
        "vector cells",
        "examples/packages/numerical/vector-cells",
        &[
            ("src/main.vast", source),
            (
                "src/profiles/mod.vast",
                include_str!(
                    "../examples/packages/numerical/vector-evaluation/src/profiles/mod.vast"
                ),
            ),
        ],
    )
}

fn cells_function<'a>(raw: &'a mut Value, name: &str) -> &'a mut Value {
    raw["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|m| m["path"] == json!([]))
        .unwrap()["resource_functions"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|f| f["name"] == name)
        .unwrap()
}

/// `main` holds the `read_write` loan `cells` of two initialized cells, the
/// vector `x` on it, the conjugate basis `bvc` and a second allocation
/// `other`. `body` runs while they are live.
fn cells_source(body: &str, functions: &str) -> String {
    format!(
        "mod profiles;
resource fn main() -> Int {{
    space v = linear(profiles::RealSmooth, 2);
    basis bv = basis(v);
    involution sigma = canonical(v);
    space vc = conjugate(v, sigma);
    basis bvc = derived(bv, vc);
    allocate data: F64<RR>[2];
    allocate other: F64<RR>[2];
    borrow seed = write(data, layout(0, 2, 1, 2, false));
    fill(seed, f64(1));
    release(seed);
    borrow cells = read_write(data, layout(0, 2, 1, 2, false));
    vector x = view(cells, bv);
    {body}
    release(cells);
    drop(data);
    drop(other);
    value {{ 42 }}
}}
{functions}"
    )
}

/// A function with one vector parameter of `access` over a real space of
/// dimension 2, called as `f(v, bv, x)`.
fn cells_callee(access: &str, body: &str) -> String {
    format!(
        "resource fn f(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, out: {access}) -> Unit {{
    {body}
    value {{ () }}
}}"
    )
}

fn cells_run(source: &str) -> std::process::Output {
    let s = cells_fixture(source);
    success(
        &command(&s, "build")
            .args(["-o", "program"])
            .output()
            .unwrap(),
    );
    Command::new(s.0.join("program")).output().unwrap()
}

#[test]
fn vector_cell_statements_write_and_read_stored_cells_and_run_without_openblas() {
    let complex = CELLS
        .replace("RealSmooth", "ComplexSmooth")
        .replace("F64<RR>", "F64<CC>")
        .replace("f64(1)", "complex(0, 1)")
        .replace("f64(0)", "complex(0, 0)");
    assert!(complex.contains("store(out, 1, 0, complex(0, 1));"));
    // The callee sees the caller's offset, padding and transposition.
    let placed = |source: &str, first: &str, second: &str| {
        let changed = source
            .replace("[3];", "[8];")
            .replace(
                "(first, layout(0, 3, 1, 3, false))",
                &format!("(first, {first})"),
            )
            .replace(
                "(second, layout(0, 3, 1, 3, false))",
                &format!("(second, {second})"),
            );
        assert!(!changed.contains("layout(0, 3, 1, 3, false)"));
        changed
    };
    let mut sources = vec![CELLS.to_string(), complex.clone()];
    for source in [CELLS, complex.as_str()] {
        let width = if source == CELLS { 8 } else { 16 };
        sources.push(placed(
            source,
            "layout(0, 1, 3, 1, true)",
            "layout(0, 1, 3, 1, true)",
        ));
        sources.push(placed(
            source,
            &format!("layout({width}, 3, 1, 4, false)"),
            &format!("layout({width}, 1, 3, 2, true)"),
        ));
    }
    for source in &sources {
        let s = cells_fixture(source);
        success(&command(&s, "check").output().unwrap());
        let response = common::renderer_model(captured(&s));
        assert_eq!(response["ok"], true, "{response}");
        // The statements lower to the cell instructions of the loans: no
        // allocation, product or conjugation is added.
        let generated = response["lean_source"].as_str().unwrap();
        assert_eq!(generated.matches("allocate arena").count(), 2);
        assert_eq!(generated.matches("fill arena").count(), 1);
        assert_eq!(generated.matches("store arena").count(), 1);
        assert_eq!(generated.matches("copy arena").count(), 1);
        assert_eq!(generated.matches("expect arena").count(), 6);
        assert!(!generated.contains("VastitasGemmNative"));
        let result = cells_run(source);
        // The example's entry point returns 0 (#836).
        assert_eq!(common::ran(&result), common::exits(0));
    }
    // The wire names the vector in the fields of the existing actions.
    let mut raw = captured(&cells_fixture(CELLS));
    let unit = cells_function(&mut raw, "unit_vector");
    assert_eq!(unit["parameters"][2]["kind"], "vector");
    assert_eq!(
        unit["body"][0]["action"],
        json!({"op": "fill", "loan": "out", "value": {"kind": "f64", "bits": 0}})
    );
    assert_eq!(
        cells_function(&mut raw, "duplicate")["body"][0]["action"],
        json!({"op": "copy", "source": "x", "target": "y"})
    );
    // The caller observes at run time what the callees wrote.
    for (old, new) in [
        ("store(out, 1, 0, f64(1));", "store(out, 2, 0, f64(1));"),
        ("fill(out, f64(0));", "fill(out, f64(2));"),
        ("copy(x, y);", "fill(y, f64(0));"),
        ("expect(x, 1, 0, f64(1));", "expect(x, 1, 0, f64(3));"),
    ] {
        let result = cells_run(&common::checked_replace(CELLS, old, new));
        assert!(result.stdout.is_empty(), "{old} -> {new}");
        common::expect_code(&result, "E_NATIVE_EXPECT");
    }
    // Statements of a caller and of every parameter access.
    for (body, functions) in [
        (
            "store(x, 0, 0, f64(3)); expect(x, 0, 0, f64(3)); expect(cells, 1, 0, f64(1));"
                .to_string(),
            String::new(),
        ),
        (
            "call f(v, bv, x) -> (); expect(x, 0, 0, f64(3)); expect(x, 1, 0, f64(1));".into(),
            cells_callee(
                "ReadWriteVector<bv>",
                "expect(out, 0, 0, f64(1)); store(out, 0, 0, f64(3)); expect(out, 0, 0, f64(3));",
            ),
        ),
        (
            "call f(v, bv, x) -> (); expect(x, 0, 0, f64(5)); expect(x, 1, 0, f64(5));".into(),
            cells_callee("WriteVector<bv>", "fill(out, f64(5));"),
        ),
        (
            "call f(v, bv, x) -> ();".into(),
            cells_callee("ReadVector<bv>", "expect(out, 1, 0, f64(1));"),
        ),
        (
            "borrow t = write(other, layout(0, 2, 1, 2, false)); vector y = view(t, bv);
             copy(x, y); copy(cells, y); copy(x, t); release(t);
             borrow r = read(other, layout(0, 2, 1, 2, false)); expect(r, 1, 0, f64(1)); release(r);"
                .into(),
            String::new(),
        ),
        // A same-vector copy writes nothing; two transpositions restore the view.
        (
            "copy(x, x); transpose(cells); transpose(cells); fill(x, f64(1));".into(),
            String::new(),
        ),
        // Two conjugations read the stored cells; a view in the conjugate
        // basis does too.
        (
            "space vcc = conjugate(vc, sigma); basis bvcc = derived(bvc, vcc);
             vector xc = conjugate(x, bvc, sigma); vector xcc = conjugate(xc, bvcc, sigma);
             expect(xcc, 0, 0, f64(1)); release(xcc); release(xc);
             vector stored = view(cells, bvc); expect(stored, 0, 0, f64(1));"
                .into(),
            String::new(),
        ),
        // Both arms initialize; an arm may use a vector of its own.
        (
            "borrow t = write(other, layout(0, 2, 1, 2, false)); vector y = view(t, bv);
             if true { fill(y, f64(1)); } else { vector z = view(t, bv); store(z, 0, 0, f64(1)); store(z, 1, 0, f64(1)); }
             release(t); borrow r = read(other, layout(0, 2, 1, 2, false)); release(r);"
                .into(),
            String::new(),
        ),
    ] {
        let source = cells_source(&body, &functions);
        let result = cells_run(&source);
        assert_eq!(common::ran(&result), common::exits(42), "{source}");
    }
}

#[test]
fn vector_cell_statements_keep_the_rules_of_loans_vectors_and_promises() {
    let conjugate = "vector xc = conjugate(x, bvc, sigma);";
    let other = "borrow t = write(other, layout(0, 2, 1, 2, false));";
    let call = "call f(v, bv, x) -> ();";
    let initializing = "borrow t = write(other, layout(0, 2, 1, 2, false)); vector y = view(t, bv); \
                        call f(v, bv, y) -> (); release(t);";
    let both = "resource fn g(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, \
                out: WriteVector<bv>, input: ReadVector<bv>) -> Unit { copy(input, out); value { () } }";
    let conjugate_reader = "resource fn g(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, \
                            sigma: Involution<v>, vc: ConjugateSpace<v, sigma>, bvc: DerivedBasis<bv, vc>, \
                            input: ReadVector<bvc>) -> Unit { expect(input, 0, 0, f64(1)); value { () } }";
    let cases: Vec<(String, String, &str)> = vec![
        // The access of the loan of the vector.
        (call.into(), cells_callee("ReadVector<bv>", "fill(out, f64(2));"), "E_RESOURCE_ACCESS"),
        (call.into(), cells_callee("ReadVector<bv>", "store(out, 0, 0, f64(2));"), "E_RESOURCE_ACCESS"),
        (call.into(), cells_callee("ReadVector<bv>", "copy(out, out);"), "E_RESOURCE_ACCESS"),
        (call.into(), cells_callee("WriteVector<bv>", "fill(out, f64(2)); expect(out, 0, 0, f64(2));"), "E_RESOURCE_ACCESS"),
        (format!("{other} vector y = view(t, bv); expect(y, 0, 0, f64(1)); release(t);"), String::new(), "E_RESOURCE_ACCESS"),
        // A conjugate vector is a read child; its stored cells are not its coordinates.
        (format!("{conjugate} fill(xc, f64(2)); release(xc);"), String::new(), "E_RESOURCE_ACCESS"),
        (format!("{conjugate} store(xc, 0, 0, f64(2)); release(xc);"), String::new(), "E_RESOURCE_ACCESS"),
        (format!("{conjugate} {other} fill(t, f64(1)); release(t); borrow s = read(other, layout(0, 2, 1, 2, false)); copy(s, xc); release(s); release(xc);"), String::new(), "E_RESOURCE_ACCESS"),
        (format!("{conjugate} expect(xc, 0, 0, f64(1)); release(xc);"), String::new(), "E_NUMERICAL_TYPE"),
        (format!("{conjugate} {other} copy(xc, t); release(t); release(xc);"), String::new(), "E_NUMERICAL_TYPE"),
        (format!("{conjugate} call g(v, bv, sigma, vc, bvc, xc) -> (); release(xc);"), conjugate_reader.into(), "E_NUMERICAL_TYPE"),
        // A suspended, transposed or released loan gives no access through its vectors.
        (format!("{conjugate} fill(x, f64(2)); release(xc);"), String::new(), "E_NUMERICAL_TYPE"),
        (format!("{conjugate} expect(x, 0, 0, f64(1)); release(xc);"), String::new(), "E_NUMERICAL_TYPE"),
        (format!("vector y = view(cells, bv); {conjugate} store(y, 0, 0, f64(2)); release(xc);"), String::new(), "E_NUMERICAL_TYPE"),
        ("borrow child = read(cells, layout(0, 1, 1, 1, false)); fill(x, f64(2)); release(child);".into(), String::new(), "E_NUMERICAL_TYPE"),
        (call.into(), "resource fn f(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, out: ReadWriteVector<bv>) -> Unit {
            involution sigma = canonical(v); space vc = conjugate(v, sigma); basis bvc = derived(bv, vc);
            vector c = conjugate(out, bvc, sigma); fill(out, f64(2)); release(c); value { () } }".into(), "E_NUMERICAL_TYPE"),
        ("transpose(cells); fill(x, f64(2)); transpose(cells);".into(), String::new(), "E_NUMERICAL_TYPE"),
        (format!("{other} vector y = view(t, bv); release(t); fill(y, f64(1));"), String::new(), "E_NUMERICAL_TYPE"),
        // The rules of the statement on its view.
        ("store(x, 2, 0, f64(2));".into(), String::new(), "E_RESOURCE_BOUNDS"),
        ("expect(x, 0, 1, f64(1));".into(), String::new(), "E_RESOURCE_BOUNDS"),
        ("fill(x, complex(1, 0));".into(), String::new(), "E_RESOURCE_TYPE"),
        ("borrow t = write(other, layout(0, 1, 1, 1, false)); copy(x, t); release(t);".into(), String::new(), "E_RESOURCE_TYPE"),
        // The promise of `initializes`.
        (initializing.into(), cells_callee("WriteVector<bv> initializes", ""), "E_RESOURCE_INIT"),
        (initializing.into(), cells_callee("WriteVector<bv> initializes", "store(out, 0, 0, f64(1));"), "E_RESOURCE_INIT"),
        (initializing.into(), cells_callee("WriteVector<bv> initializes", "if true { fill(out, f64(1)); } else { store(out, 1, 0, f64(1)); }"), "E_RESOURCE_INIT"),
        (format!("{initializing} borrow r = read(other, layout(0, 2, 1, 2, false)); release(r);"), cells_callee("WriteVector<bv>", "store(out, 0, 0, f64(1));"), "E_RESOURCE_INIT"),
        // Overlapping arguments.
        ("call g(v, bv, x, x) -> ();".into(), both.into(), "E_RESOURCE_ALIAS"),
        ("vector y = view(cells, bv); call g(v, bv, x, y) -> ();".into(), both.into(), "E_RESOURCE_ALIAS"),
        ("call g(v, bv, x, cells) -> ();".into(), "resource fn g(v: Space<profiles::RealSmooth, 2>, bv: Basis<v>, out: WriteVector<bv>, raw: Read<F64<RR>, 2, 1>) -> Unit { fill(out, f64(1)); value { () } }".into(), "E_RESOURCE_ALIAS"),
        // A vector is not a loan for the other statements.
        ("transpose(x);".into(), String::new(), "E_RESOURCE_LOAN"),
        ("drop(x);".into(), String::new(), "E_RESOURCE_MOVE"),
        ("move x -> moved;".into(), String::new(), "E_RESOURCE_MOVE"),
        ("borrow child = read(x, layout(0, 1, 1, 1, false)); release(child);".into(), String::new(), "E_RESOURCE_TYPE"),
        ("gemm(x, x, x, overwrite, NativeFast);".into(), String::new(), "E_NUMERICAL_TYPE"),
        ("vector y = view(x, bv);".into(), String::new(), "E_NUMERICAL_TYPE"),
        ("call g(x) -> ();".into(), "resource fn g(out: ReadWrite<F64<RR>, 2, 1>) -> Unit { fill(out, f64(1)); value { () } }".into(), "E_RESOURCE_LOAN"),
        ("runtime_fill(x, f64(1));".into(), String::new(), "E_RUNTIME_TYPE"),
        (call.into(), cells_callee("WriteVector<bv>", "fill(out, f64(1)); release(out);"), "E_RESOURCE_LOAN"),
        // A map and a basis stay outside the cell statements.
        ("space u = linear(profiles::RealSmooth, 1); basis bu = basis(u); map a = view(cells, bu, bv); fill(a, f64(1));".into(), String::new(), "E_RESOURCE_LOAN"),
        ("fill(bv, f64(1));".into(), String::new(), "E_RESOURCE_LOAN"),
    ];
    for (body, functions, code) in cases {
        let source = cells_source(&body, &functions);
        let output = command(&cells_fixture(&source), "check").output().unwrap();
        assert!(!output.status.success(), "accepted: {source}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            common::diagnostic_codes(&stderr)
                .first()
                .map(String::as_str),
            Some(code),
            "{source}\n{stderr}"
        );
    }
    // A note names the vector of the rejected statement.
    let output = command(
        &cells_fixture(&cells_source(
            call,
            &cells_callee("ReadVector<bv>", "fill(out, f64(2));"),
        )),
        "check",
    )
    .output()
    .unwrap();
    let stderr = common::expect_code(&output, "E_RESOURCE_ACCESS");
    assert!(
        stderr.contains("vector is `out`, introduced here"),
        "{stderr}"
    );
    // A view in the conjugate basis holds stored cells, so the callee that
    // rejects a conjugate vector accepts it.
    success(
        &command(
            &cells_fixture(&cells_source(
                "vector stored = view(cells, bvc); call g(v, bv, sigma, vc, bvc, stored) -> ();",
                conjugate_reader,
            )),
            "check",
        )
        .output()
        .unwrap(),
    );
}

#[test]
fn vector_cell_wire_rejects_vectors_that_the_checker_refuses() {
    let raw = captured(&cells_fixture(CELLS));
    assert_eq!(kernel(&raw, "check-entry")["ok"], true);
    let body = |raw: &mut Value, function: &str, op: &str| -> usize {
        cells_function(raw, function)["body"]
            .as_array()
            .unwrap()
            .iter()
            .position(|statement| statement["action"]["op"] == op)
            .unwrap()
    };
    type Tamper = fn(&mut Value);
    let cases: &[(&str, &str, &str, Tamper, &str)] = &[
        // A read vector as the destination, and a write-only vector as the source.
        (
            "duplicate",
            "copy",
            "target",
            |action| action["target"] = json!("x"),
            "E_RESOURCE_ACCESS",
        ),
        (
            "duplicate",
            "copy",
            "source",
            |action| action["source"] = json!("y"),
            "E_RESOURCE_ACCESS",
        ),
        (
            "unit_vector",
            "store",
            "loan",
            |action| *action = json!({"op": "expect", "loan": "out", "row": 1, "column": 0, "value": {"kind": "f64", "bits": 0}}),
            "E_RESOURCE_ACCESS",
        ),
        // A vector of a released loan, and a cell outside the vector.
        (
            "main",
            "expect",
            "loan",
            |action| action["loan"] = json!("e"),
            "E_NUMERICAL_TYPE",
        ),
        (
            "unit_vector",
            "store",
            "row",
            |action| action["row"] = json!(3),
            "E_RESOURCE_BOUNDS",
        ),
        (
            "unit_vector",
            "store",
            "column",
            |action| action["column"] = json!(1),
            "E_RESOURCE_BOUNDS",
        ),
        (
            "unit_vector",
            "fill",
            "value",
            |action| action["value"] = json!({"kind": "complex_f64", "real": 0, "imaginary": 0}),
            "E_RESOURCE_TYPE",
        ),
        // The statements that refuse a vector, and bindings that are no vectors.
        (
            "unit_vector",
            "fill",
            "loan",
            |action| *action = json!({"op": "transpose", "loan": "out"}),
            "E_RESOURCE_LOAN",
        ),
        (
            "unit_vector",
            "fill",
            "loan",
            |action| *action = json!({"op": "drop", "owner": "out"}),
            "E_RESOURCE_MOVE",
        ),
        (
            "unit_vector",
            "fill",
            "loan",
            |action| *action = json!({"op": "move", "source": "out", "target": "moved"}),
            "E_RESOURCE_MOVE",
        ),
        (
            "unit_vector",
            "fill",
            "loan",
            |action| *action = json!({"op": "borrow", "name": "child", "source": "out", "layout": {"offset": 0, "rows": 1, "columns": 1, "leading": 1, "transposed": false}, "access": "write"}),
            "E_RESOURCE_TYPE",
        ),
        (
            "unit_vector",
            "fill",
            "loan",
            |action| action["loan"] = json!("bv"),
            "E_RESOURCE_LOAN",
        ),
        (
            "unit_vector",
            "fill",
            "loan",
            |action| action["loan"] = json!("absent"),
            "E_RESOURCE_NAME",
        ),
        // No certificate, flag or resolved loan enters with the action.
        (
            "unit_vector",
            "fill",
            "vector",
            |action| action["vector"] = json!(true),
            "E_PROTOCOL",
        ),
        (
            "unit_vector",
            "fill",
            "access",
            |action| action["access"] = json!("write"),
            "E_PROTOCOL",
        ),
        (
            "duplicate",
            "copy",
            "conjugate",
            |action| action["conjugate"] = json!(false),
            "E_PROTOCOL",
        ),
        (
            "main",
            "expect",
            "checked",
            |action| action["checked"] = json!(true),
            "E_PROTOCOL",
        ),
    ];
    for &(function, op, label, tamper, code) in cases {
        let mut changed = raw.clone();
        let at = body(&mut changed, function, op);
        tamper(&mut cells_function(&mut changed, function)["body"][at]["action"]);
        assert_ne!(
            changed, raw,
            "ineffective mutation: {function} {op} {label}"
        );
        let response = kernel(changed, "check-entry");
        assert_eq!(response["ok"], false, "{function} {op} {label}: {response}");
        common::assert_wire_rejected(&response, code);
    }
    // A header cannot widen the access of its body, and a removed write
    // breaks the promise.
    let mut downgraded = raw.clone();
    cells_function(&mut downgraded, "unit_vector")["parameters"][2]["access"] = json!("read");
    common::assert_wire_rejected(&kernel(downgraded, "check-entry"), "E_RESOURCE_ACCESS");
    let mut unwritten = raw.clone();
    cells_function(&mut unwritten, "unit_vector")["body"]
        .as_array_mut()
        .unwrap()
        .remove(0);
    common::assert_wire_rejected(&kernel(unwritten, "check-entry"), "E_RESOURCE_INIT");
}

#[test]
#[ignore = "requires the explicit pinned OpenBLAS prefix; both numerical CI jobs run this test"]
fn generated_owned_packages_feed_real_complex_gemm_without_copying() {
    let options = common::numerical_build_options(None);
    let source = |complex: bool| {
        let (source, scalar, zero, one, result) = if complex {
            (
                include_str!(
                    "../examples/packages/numerical/generative-owned-map/src/complex/mod.vast"
                ),
                "F64<CC>",
                "complex_bits(0, 0)",
                "complex_bits(4607182418800017408, 0)",
                "complex_bits(4616189618054758400, 4617315517961601024)",
            )
        } else {
            (
                include_str!(
                    "../examples/packages/numerical/generative-owned-map/src/real/mod.vast"
                ),
                "F64<RR>",
                "f64_bits(0)",
                "f64_bits(4607182418800017408)",
                "f64_bits(4616189618054758400)",
            )
        };
        source.replace("pub resource fn run()", "pub resource fn product()")
            .replace("drop(final);", &format!(
                "borrow left_data = read(final); map left = view(left_data, final);
                 allocate identity: {scalar}[4];
                 borrow initialize = write(identity, layout(0, 2, 2, 2, false));
                 fill(initialize, {zero}); store(initialize, 0, 0, {one}); store(initialize, 1, 1, {one}); release(initialize);
                 borrow right_data = read(identity, layout(0, 2, 2, 2, false)); map right = view(right_data, bu, bu);
                 allocate output: {scalar}[6]; borrow output_data = write(output, layout(0, 3, 2, 3, false));
                 map destination = view(output_data, bu, bw); gemm(left, right, destination, overwrite, NativeFast);
                 release(output_data); release(right_data); release(left_data); drop(final); drop(identity);
                 borrow answer = read(output, layout(0, 3, 2, 3, false));
                 expect(answer, 0, 0, {result}); expect(answer, 2, 1, {result}); release(answer); drop(output);"))
    };
    let s = fixture(&source(false));
    s.write("src/complex/mod.vast", &source(true));
    success(&command(&s, "check").output().unwrap());
    let response = common::renderer_model(captured(&s));
    assert_eq!(response["ok"], true, "{response}");
    let generated = response["lean_source"].as_str().unwrap();
    assert_eq!(generated.matches("allocate arena").count(), 6);
    assert!(!generated.contains("copy arena"));
    let mut build = command(&s, "build");
    build.args(["-o", "program"]).args(&options);
    success(&build.output().unwrap());
    let output = Command::new(s.0.join("program")).output().unwrap();
    // The example's entry point returns 0 (#836).
    assert_eq!(common::ran(&output), common::exits(0));
}

#[test]
fn product_coefficients_and_operands_match_the_physical_source_before_llvm() {
    let source = include_str!("../examples/packages/numerical/gemm-coefficients/main.vast");
    let package = common::example_package(
        "physical GEMM coefficients",
        "examples/packages/numerical/gemm-coefficients",
        &[],
    );
    let wire = captured(&package);
    let triple = "x86_64-unknown-linux-gnu";
    let layout = "e-p:64:64";
    let check = |request: &Value, mode| common::kernel_with_args(request, &[mode, triple, layout]);
    let accepted = check(&wire, "llvm-check");
    assert_eq!(accepted["ok"], true, "{accepted}");
    let bytes = accepted["llvm"]["ir"].as_str().unwrap();
    for (old, new) in [
        ("alpha=f64(0x1p-1)", "alpha=f64(0x1p-2)"),
        ("alpha=coefficient(scale)", "alpha=coefficient(stale)"),
        ("beta=f64(2)", "beta=f64(3)"),
        ("beta=f64(2)", "beta=f32(2)"),
        (", beta=f64(2)", ",alpha=f64(2)"),
        ("beta=f64(2)", "zzz =f64(2)"),
        ("gemm(left, right,", "gemm(right, left,"),
        (", beta=f64(2)", "             "),
    ] {
        let changed = source.replacen(old, new, 1);
        assert_ne!(changed, source);
        assert_eq!(changed.len(), source.len());
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(changed);
        for mode in ["llvm-check", "llvm-build"] {
            let rejected = check(&stale, mode);
            common::assert_wire_rejected(&rejected, "E_RESOURCE_SOURCE");
            let line = rejected["diagnostics"][0]["span"]["line"].as_u64().unwrap() as usize;
            assert!(changed.lines().nth(line - 1).unwrap().contains("gemm("));
            assert!(rejected.get("llvm").is_none());
        }
    }
    let reordered = source.replace(
        "alpha=coefficient(scale), beta=f64(2)",
        "beta=f64(2), alpha=coefficient(scale)",
    );
    let mut equivalent = wire;
    equivalent["root_source"]["text"] = json!(reordered);
    assert_eq!(
        check(&equivalent, "llvm-check")["llvm"]["ir"].as_str(),
        Some(bytes)
    );

    package.write("main.vast", &source.replace("0x1p-1", "0x1p-2"));
    let genuine = check(&captured(&package), "llvm-check");
    assert_eq!(genuine["ok"], true, "{genuine}");
    let new_bytes = genuine["llvm"]["ir"].as_str().unwrap();
    assert_ne!(new_bytes, bytes);
    assert!(new_bytes.contains(&0.25f64.to_bits().to_string()));
}

#[test]
fn dual_and_hermitian_evaluation_replay_physical_operands_and_metric() {
    let wire = captured(&evaluation_fixture(EVALUATION));
    assert_eq!(kernel(&wire, "check")["ok"], true);
    for (old, new) in [
        ("evaluate(phi, x,", "evaluate(x, phi,"),
        ("hermitian(x, y,", "hermitian(y, x,"),
        ("output, h, overwrite", "output, g, overwrite"),
    ] {
        let changed = EVALUATION.replacen(old, new, 1);
        assert_ne!(changed, EVALUATION);
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(changed);
        let rejected = kernel(&stale, "check");
        common::assert_wire_rejected(&rejected, "E_RESOURCE_SOURCE");
        let line = rejected["diagnostics"][0]["span"]["line"].as_u64().unwrap() as usize;
        assert!(changed.lines().nth(line - 1).unwrap().contains(new));
    }
}

#[test]
#[ignore = "requires the pinned OpenBLAS prefix; the LLVM matrix also runs the checked LLVM route"]
fn physical_gemm_alpha_changes_the_computed_cells() {
    let source = include_str!("../examples/packages/numerical/gemm-coefficients/main.vast");
    let package = common::example_package(
        "native physical product coefficients",
        "examples/packages/numerical/gemm-coefficients",
        &[],
    );
    let quarter = source.replace("0x1p-1", "0x1p-2");
    let updated = quarter
        .replace(
            "expect(updated, 0, 0, f64(3))",
            "expect(updated, 0, 0, f64(1.5))",
        )
        .replace("f64(30)", "f64(27)");
    let check = |backend: &[&str]| {
        for (text, expected) in [(source, 0), (&quarter, 1), (&updated, 0)] {
            package.write("main.vast", text);
            success(
                &command(&package, "build")
                    .args(backend)
                    .args(["-o", "program"])
                    .args(common::numerical_build_options(None))
                    .output()
                    .unwrap(),
            );
            #[cfg(feature = "llvm-native")]
            if !backend.is_empty() && text == source {
                use sha2::{Digest, Sha256};
                let record = common::native_build_record(&package.0.join("program"));
                assert_eq!(record["artifact"], "program");
                let inputs = &record["link_inputs"]["sha256"];
                for name in [
                    "include/cblas.h",
                    "include/openblas_config.h",
                    "lib/libopenblas.a",
                ] {
                    let mut hash = Sha256::new();
                    let mut file = std::fs::File::open(
                        std::path::Path::new(&common::openblas_prefix()).join(name),
                    )
                    .unwrap();
                    std::io::copy(&mut file, &mut hash).unwrap();
                    assert_eq!(inputs[name], format!("{:x}", hash.finalize()));
                }
                assert_eq!(
                    inputs["libvastitas_llvm_storage.a"].as_str().unwrap().len(),
                    64
                );
            }
            let output = Command::new(package.0.join("program")).output().unwrap();
            assert_eq!(output.status.code(), Some(expected));
            if expected == 1 {
                common::expect_code(&output, "E_NATIVE_EXPECT");
                assert!(String::from_utf8_lossy(&output.stderr).contains("4609434218613702656"));
            }
        }
    };
    check(&[]);
    #[cfg(feature = "llvm-native")]
    check(&["--llvm-preview"]);
}

#[test]
fn bundled_openblas_archive_mismatch_preserves_the_installed_executable() {
    use sha2::{Digest, Sha256};
    let package = common::example_package(
        "bundled archive mismatch",
        "examples/packages/numerical/gemm-coefficients",
        &[],
    );
    let prefix = package.0.join("provider");
    let names = [
        "include/cblas.h",
        "include/openblas_config.h",
        "lib/libopenblas.a",
    ];
    let mut pins = std::collections::BTreeMap::new();
    for name in names {
        let file = prefix.join(name);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, name.as_bytes()).unwrap();
        pins.insert(name, format!("{:x}", Sha256::digest(name.as_bytes())));
    }
    std::fs::write(prefix.join("lib/libopenblas.a"), b"replacement").unwrap();
    symlink(&prefix, package.0.join("installed-alias")).unwrap();
    let output = package.0.join("program");
    let saved = b"#!/bin/sh\nexit 73\n";
    std::fs::write(&output, saved).unwrap();
    std::fs::set_permissions(&output, std::fs::Permissions::from_mode(0o755)).unwrap();
    let reject = |flags: &[&str]| {
        let result = command(&package, "build")
            .args(flags)
            .args(["-o", "program"])
            .env("VASTITAS_BUNDLED_OPENBLAS", &prefix)
            .env(
                "VASTITAS_BUNDLED_OPENBLAS_SHA256",
                serde_json::to_string(&pins).unwrap(),
            )
            .output()
            .unwrap();
        let message = common::expect_code(&result, "E_BUILD");
        assert!(
            message.contains("bundled OpenBLAS component checksum mismatch")
                && message.contains("libopenblas.a"),
            "{message}"
        );
        assert_eq!(std::fs::read(&output).unwrap(), saved);
        assert_eq!(Command::new(&output).status().unwrap().code(), Some(73));
    };
    reject(&[]);
    reject(&["--openblas-prefix", "installed-alias"]);
    #[cfg(feature = "llvm-native")]
    reject(&["--llvm-preview"]);
}

#[test]
#[ignore = "requires the pinned OpenBLAS prefix"]
fn mismatched_openblas_header_preserves_the_installed_executable() {
    let package = common::example_package(
        "incompatible OpenBLAS header",
        "examples/packages/numerical/gemm-coefficients",
        &[],
    );
    let original = std::path::PathBuf::from(common::openblas_prefix())
        .canonicalize()
        .unwrap();
    let prefix = package.0.join("provider");
    std::fs::create_dir_all(prefix.join("include")).unwrap();
    std::fs::copy(
        original.join("include/cblas.h"),
        prefix.join("include/cblas.h"),
    )
    .unwrap();
    symlink(original.join("lib"), prefix.join("lib")).unwrap();
    let header = std::fs::read_to_string(original.join("include/openblas_config.h")).unwrap();
    let old = header.replace(" OpenBLAS 0.3.34 ", " OpenBLAS 0.3.33 ");
    assert_ne!(old, header);
    std::fs::write(prefix.join("include/openblas_config.h"), old).unwrap();

    let saved = b"#!/bin/sh\nexit 73\n";
    let program = package.0.join("program");
    std::fs::write(&program, saved).unwrap();
    std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
    let reject = |backend: &[&str]| {
        let output = command(&package, "build")
            .args(backend)
            .args(["-o", "program", "--openblas-prefix"])
            .arg(&prefix)
            .args(common::native_cc_options(None))
            .output()
            .unwrap();
        let error = common::expect_code(&output, "E_BUILD");
        assert!(
            error.contains("GEMM requires OpenBLAS 0.3.34 headers"),
            "{error}"
        );
        assert_eq!(std::fs::read(&program).unwrap(), saved);
        assert_eq!(Command::new(&program).status().unwrap().code(), Some(73));
    };
    reject(&[]);
    #[cfg(feature = "llvm-native")]
    reject(&["--llvm-preview"]);
}

#[test]
fn storage_owners_and_layouts_match_the_source_before_llvm() {
    let source = include_str!("../examples/packages/numerical/gemm-coefficients/main.vast");
    let package = common::example_package(
        "physical storage ownership",
        "examples/packages/numerical/gemm-coefficients",
        &[],
    );
    let wire = captured(&package);
    let llvm = |wire: &Value, mode| {
        common::kernel_with_args(wire, &[mode, "x86_64-unknown-linux-gnu", "e-p:64:64"])
    };
    let accepted = llvm(&wire, "llvm-check");
    assert_eq!(accepted["ok"], true, "{accepted}");
    let old_bytes = accepted["llvm"]["ir"].as_str().unwrap();
    for (old, new) in [
        ("allocate a: F64<RR>", "allocate a: F32<CC>"),
        ("allocate a: F64<RR>[1]", "allocate a: F64<RR>[2]"),
        ("borrow init_a = write(a", "borrow init_a = write(b"),
        ("borrow input_a = read(a", "borrow input_b = read(a"),
        ("write(a, layout", "read (a, layout"),
        ("layout(0, 1, 1, 1, false)", "layout(8, 1, 1, 1, false)"),
        ("layout(0, 1, 1, 1, false)", "layout(0, 1, 1, 2, false)"),
        ("layout(0, 1, 1, 1, false)", "layout(0, 1, 1, 1, true )"),
        ("release(init_a);", "release(init_b);"),
        ("drop(a);", "drop(b);"),
    ] {
        let changed = source.replacen(old, new, 1);
        assert_ne!(changed, source);
        assert_eq!(changed.len(), source.len());
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(changed);
        for mode in ["llvm-check", "llvm-build"] {
            let rejected = llvm(&stale, mode);
            common::assert_wire_rejected(&rejected, "E_RESOURCE_SOURCE");
            assert!(rejected.get("llvm").is_none());
            let line = rejected["diagnostics"][0]["span"]["line"].as_u64().unwrap() as usize;
            assert!(changed.lines().nth(line - 1).unwrap().contains(new));
        }
    }
    package.write(
        "main.vast",
        &source.replace("allocate a: F64<RR>[1]", "allocate a: F64<RR>[2]"),
    );
    let genuine = llvm(&captured(&package), "llvm-check");
    assert_eq!(genuine["ok"], true, "{genuine}");
    let original_call = "@vq_storage_allocate(ptr %arena, i64 0, i64 0, i64 1)";
    let changed_call = "@vq_storage_allocate(ptr %arena, i64 0, i64 0, i64 2)";
    assert_eq!(old_bytes.matches(original_call).count(), 1);
    assert_eq!(
        genuine["llvm"]["ir"].as_str().unwrap(),
        old_bytes.replace(original_call, changed_call)
    );
}

#[test]
fn physical_spaces_bases_and_map_views_precede_storage_llvm() {
    let source = include_str!("../examples/packages/numerical/gemm-coefficients/main.vast");
    let package = common::example_package(
        "physical numerical views",
        "examples/packages/numerical/gemm-coefficients",
        &[],
    );
    let wire = captured(&package);
    let check = |candidate: &Value, mode| {
        common::kernel_with_args(candidate, &[mode, "x86_64-unknown-linux-gnu", "e-p:64:64"])
    };
    let original = check(&wire, "llvm-check");
    assert_eq!(original["ok"], true, "{original}");
    for (from, to) in [
        ("RealSmooth, 1", "RealSmooth, 2"),
        ("basis(u)", "basis(w)"),
        ("view(input_a, bu, bu)", "view(input_b, bu, bu)"),
        ("view(output, bu, bu)", "view(output, bu, bv)"),
    ] {
        let changed = source.replacen(from, to, 1);
        assert_ne!(source, changed);
        assert_eq!(changed.len(), source.len());
        let mut stale = wire.clone();
        stale["root_source"]["text"] = json!(changed);
        for mode in ["llvm-check", "llvm-build"] {
            let response = check(&stale, mode);
            common::assert_wire_rejected(&response, "E_RESOURCE_SOURCE");
            assert!(response.get("llvm").is_none());
            let line = response["diagnostics"][0]["span"]["line"].as_u64().unwrap() as usize;
            assert!(changed.lines().nth(line - 1).unwrap().contains(to));
        }
    }
    let equivalent = source.replace("linear(RealSmooth, 1)", "linear(RealSmooth, 0001)");
    package.write("main.vast", &equivalent);
    let regenerated = check(&captured(&package), "llvm-check");
    assert_eq!(regenerated["ok"], true, "{regenerated}");
    assert_eq!(original["llvm"]["ir"], regenerated["llvm"]["ir"]);

    let redirected = source.replace("map left = view(input_a", "map left = view(input_b");
    package.write("main.vast", &redirected);
    let rebuilt = check(&captured(&package), "llvm-check");
    assert_eq!(rebuilt["ok"], true, "{rebuilt}");
    let before = original["llvm"]["ir"].as_str().unwrap();
    let old_operand = "@vq_storage_gemm(ptr %arena, i64 0, i64 0,";
    assert_eq!(before.matches(old_operand).count(), 2);
    assert_eq!(
        rebuilt["llvm"]["ir"],
        before.replace(old_operand, "@vq_storage_gemm(ptr %arena, i64 0, i64 1,")
    );
}

#[test]
fn physical_metric_entries_and_transformed_views_keep_their_module_and_role() {
    let package = common::example_package(
        "physical diagonal metrics",
        "examples/packages/numerical/diagonal-metrics",
        &[],
    );
    let wire = captured(&package);
    assert_eq!(kernel(&wire, "check")["ok"], true);
    let source = include_str!("../examples/packages/numerical/diagonal-metrics/src/real/mod.vast");
    for (from, to) in [
        ("[2, -4]", "[2,  4]"),
        ("[3, 5, -2]", "[5, 3, -2]"),
        ("derived(bv,vc)", "derived(bw,vc)"),
        ("conjugate(vx,bvc,sigma)", "conjugate(vy,bvc,sigma)"),
        (
            "adjoint_into(input,output,hv,hw",
            "adjoint_into(input,output,hw,hv",
        ),
        (
            "scratch_owner,layout(8,2,1,3",
            "scratch_owner,layout(8,2,1,4",
        ),
    ] {
        let changed = source.replacen(from, to, 1);
        assert_ne!(source, changed);
        assert_eq!(changed.len(), source.len());
        let mut stale = wire.clone();
        let file = stale["root_source"]["files"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|f| f["path"].as_str().unwrap().ends_with("/src/real/mod.vast"))
            .unwrap();
        assert_eq!(file["text"], source);
        file["text"] = json!(changed);
        let response = kernel(&stale, "check");
        common::assert_wire_rejected(&response, "E_RESOURCE_SOURCE");
        let line = response["diagnostics"][0]["span"]["line"].as_u64().unwrap() as usize;
        assert!(changed.lines().nth(line - 1).unwrap().contains(to));
    }
    package.write("src/real/mod.vast", &source.replace("[2, -4]", "[2, -4,]"));
    success(&command(&package, "check").output().unwrap());
}

#[test]
fn finite_network_declarations_replay_their_physical_occurrences_and_port_roles() {
    let package = common::example_package(
        "physical finite network",
        "examples/packages/numerical/finite_network",
        &[],
    );
    let wire = captured(&package);
    let genuine = kernel(&wire, "check");
    assert_eq!(genuine["ok"], true, "{genuine}");
    common::assert_stale_module_rejected(
        &wire,
        "/src/real/mod.vast",
        &[
            ("occurrence b = right", "occurrence b = wrong"),
            ("edge(a.input, b.output)", "edge(b.input, a.output)"),
            ("input(b.input)", "input(a.input)"),
            ("output(a.output)", "output(b.output)"),
        ],
    );
    let reordered = NETWORK_REAL.replace(
        "edge(a.input, b.output);\n        input(b.input);",
        "input(b.input);\n        edge(a.input, b.output);",
    );
    assert_ne!(reordered, NETWORK_REAL);
    package.write("src/real/mod.vast", &reordered);
    let equivalent = kernel(captured(&package), "check");
    assert_eq!(equivalent["ok"], true, "{equivalent}");
}
