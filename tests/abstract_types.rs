//! Selector-only abstract declarations cross the wire and independent Lean checks.
mod common;
use common::{Scratch, cli, exits, flat_module, kernel, native, ran, request, success};
use serde_json::json;
use std::process::Command;

fn reject(source: &str, code: &str) {
    common::reject(source, code, "abstract.vast");
}

const NUMERIC: &str = "abstract type Numeric; subtype Nat <: Numeric; subtype Int <: Numeric;";

#[test]
fn inherited_memberships_require_every_ancestor_owners_support() {
    let s = Scratch::empty("inherited authority");
    s.write_package(
        "lib",
        "pub abstract type Small <: Number; subtype Int <: Small;
pub fn choose(x) domain((Nat), (Int));
fn choose(x: Number) -> Int { 2 }
fn choose(x: Small) -> Int { 1 }",
        "",
    );
    s.write_package("app", "", "lib={path='../lib'}");
    for (members, accepted) in [("Int", true), ("Nat", false)] {
        s.write(
            "app/main.vast",
            &format!(
                "use lib::Small as Alias;
abstract type Middle <: Alias; abstract type Tiny <: Middle;
subtype {members} <: Tiny;
fn main() -> Int {{ lib::choose(1) }}"
            ),
        );
        let result = package_check(&s);
        if accepted {
            success(&result);
        } else {
            common::expect_code(&result, "E_OWNER");
        }
    }
    // Same package still has separate module owners. A public alias cannot
    // authorize new membership; existing ancestor support does permit reuse.
    for (scalar, accepted) in [("Int", true), ("Nat", false)] {
        s.write(
            "app/main.vast",
            &format!(
                "mod owner {{ pub abstract type A; subtype Int <: A; }}
use owner::A as Exported;
mod peer {{ abstract type B <: super::Exported; subtype {scalar} <: B; }}
fn main() -> Int {{ 0 }}"
            ),
        );
        let result = package_check(&s);
        assert_eq!(
            result.status.success(),
            accepted,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if !accepted {
            common::expect_code(&result, "E_OWNER");
        }
    }
    // Unauthorized memberships cannot introduce new ambiguity or enlarge a
    // contract's domain behind the owner's back.
    s.write_package(
        "lib",
        "pub abstract type Small <: Number; subtype Int <: Small;
pub abstract type Other; subtype Nat <: Other;
pub fn choose(x) domain((Int));
fn choose(x: Small) -> Int domain((Small));
fn choose(x: Small) -> Int { 1 }
fn choose(x: Other) -> Bool { true }",
        "",
    );
    s.write(
        "app/main.vast",
        "abstract type Attack <: lib::Small; subtype Nat <: Attack; fn main() -> Int { 0 }",
    );
    let result = package_check(&s);
    common::expect_code(&result, "E_OWNER");
}

#[test]
fn raw_indirect_membership_authority_is_recomputed_after_input_changes() {
    let s = Scratch::empty("inherited membership wire");
    let app = "abstract type Child <: (lib::Parent); subtype Int <: Child;";
    let library = "pub abstract type Parent; subtype Int <: Parent;";
    s.write_package("app", app, "lib={path='../lib'}");
    s.write_package("lib", library, "");
    let capture = || s.captured("app/Vastitas.toml", common::CURRENT_PROTOCOL);
    let mut raw = capture();
    let package_index = |name| {
        raw["packages"]
            .as_array()
            .unwrap()
            .iter()
            .position(|p| p["name"] == name)
            .unwrap()
    };
    let app_index = package_index("app");
    let lib_index = package_index("lib");
    assert_eq!(kernel(&raw, "check")["ok"], true);
    raw["packages"][app_index]["modules"][0]["subtypes"][0]["scalar"] = json!("Nat");
    common::assert_wire_rejected(&kernel(&raw, "check"), "E_OWNER");
    raw["packages"][lib_index]["modules"][0]["subtypes"][0]["scalar"] = json!("Nat");
    common::assert_wire_rejected(&kernel(&raw, "check"), "E_HIERARCHY_SOURCE");
    s.write("app/main.vast", &app.replace("Int", "Nat"));
    s.write("lib/main.vast", &library.replace("Int", "Nat"));
    let mut raw = capture();
    assert_eq!(kernel(&raw, "check")["ok"], true);
    raw["packages"][lib_index]["modules"][0]["subtypes"] = json!([]);
    common::assert_wire_rejected(&kernel(&raw, "check"), "E_OWNER");
}

#[test]
fn unused_selector_parents_and_memberships_replay_at_their_physical_tokens() {
    let s = Scratch::empty("unused selector hierarchy");
    s.write_package("app", "mod axes; fn main() -> Int { 0 }", "");
    let source = "// λ\r\npub abstract type Axis;\nabstract type Axis2;\nabstract type Plane <: (Axis, Axis2);\nsubtype Int <: Plane;";
    s.write("app/axes.vast", source);
    let raw = s.captured("app/Vastitas.toml", common::CURRENT_PROTOCOL);
    let modules = raw["packages"][0]["modules"].as_array().unwrap();
    let module = modules
        .iter()
        .position(|m| m["path"] == json!(["axes"]))
        .unwrap();
    assert_eq!(kernel(&raw, "check")["ok"], true);
    let base = format!("/packages/0/modules/{module}");
    let parent = format!("{base}/abstract_types/2/parents/0");
    let membership = format!("{base}/subtypes/0");
    for (path, changed, line) in [
        (format!("{base}/abstract_types/0/public"), json!(false), 2),
        (format!("{parent}/path"), json!(["Any"]), 4),
        (format!("{parent}/span/column"), json!(1), 4),
        (format!("{membership}/scalar"), json!("Nat"), 5),
        (format!("{membership}/target/path"), json!(["Axis"]), 5),
        (format!("{base}/subtypes"), json!([]), 5),
    ] {
        let mut tampered = raw.clone();
        *tampered.pointer_mut(&path).unwrap() = changed;
        let result = kernel(&tampered, "check");
        common::assert_wire_rejected(&result, "E_HIERARCHY_SOURCE");
        assert_eq!(result["diagnostics"][0]["span"]["line"], line);
    }
    // With no function, manifest or edit declaration, a flat file containing
    // just this unused selector must still contribute to the inventory.
    let mut flat = request("abstract type Alone;", "alone.vast");
    assert_eq!(kernel(&flat, "check")["ok"], true);
    flat_module(&mut flat)["abstract_types"] = json!([]);
    common::assert_wire_rejected(&kernel(&flat, "check"), "E_HIERARCHY_SOURCE");
    let mut split = request("abstract type X <: (Any);", "split.vast");
    split["root_source"]["text"] = json!("abstract type X < :(Any);");
    common::assert_wire_rejected(&kernel(&split, "check"), "E_HIERARCHY_SOURCE");
}

#[test]
fn hierarchy_errors_point_to_source_declarations_and_flat_selectors_share_path_checks() {
    let source = "\n\nabstract type A <: B;\nabstract type B <: A;";
    let response = kernel(request(source, "hierarchy.vast"), "check");
    assert_eq!(response["diagnostics"][0]["span"]["line"], 3);
    assert!(
        !response["diagnostics"][0]["notes"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    let response = kernel(
        request(
            "\nabstract type A <: Number;\nsubtype Bool <: A;",
            "hierarchy.vast",
        ),
        "check",
    );
    assert_eq!(response["diagnostics"][0]["span"]["line"], 3);
    assert!(
        !response["diagnostics"][0]["notes"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    for source in [
        "fn f(x) domain(); fn f(x: lib::A) -> Int { 0 }",
        "fn f(x) domain(); fn f(x: lib::A) -> Int domain();",
        "fn f(x) domain(); fn f(x: Pointed::A) -> Int { 0 }",
        "fn f(x) domain(); fn f(x: Nat::A) -> Int { 0 }",
        "abstract type A <: lib::B;",
        "abstract type A; subtype Int <: lib::A;",
    ] {
        let error = common::flat_errors(source, "flat.vast");
        assert_eq!(error[0].code, "E_NAME");
        assert!(
            error[0]
                .message
                .contains("qualified type paths require package input")
        );
    }
    // In a package the first segment may be a type name too. The path resolves
    // as any other.
    for path in ["lib::A", "Pointed::A", "Nat::generic::A"] {
        let s = Scratch::empty("selector path");
        s.write_package(
            "app",
            &format!("fn f(x: {path}) -> Int {{ 0 }} fn main() -> Int {{ 0 }}"),
            "",
        );
        common::expect_code(&s.check_manifest("app/Vastitas.toml"), "E_NAME");
    }
}

#[test]
fn nominal_inheritance_and_same_inhabitants_do_not_collapse_selectors() {
    let declarations = [
        "abstract type General;",
        "abstract type Specific <: General;",
        "subtype Int <: Specific;",
        "abstract type Variety;",
        "abstract type Manifold;",
    ];
    for reversed in [false, true] {
        let mut items = declarations.to_vec();
        if reversed {
            items.reverse();
        }
        let source = format!(
            "{}
fn choose(x) domain((Int));
fn choose(x: General) -> Int {{ 0 }}
fn choose(x: Specific) -> Int {{ 42 }}
fn main() -> Int {{ let f = fn(x: Int) -> Int {{ choose(x) }}; f(1) }}",
            items.join("\n")
        );
        native(&source, &[], exits(42), "abstract.vast");
    }
    reject(
        "abstract type Left; abstract type Right; subtype Int <: Left; subtype Int <: Right;
fn choose(x) domain((Int));
fn choose(x: Left) -> Int { 1 }
fn choose(x: Right) -> Int { 2 }",
        "E_DISPATCH_AMBIGUOUS",
    );
}

#[test]
fn multiple_inheritance_preserves_nominal_capability_product_order() {
    let source = "abstract type Left; abstract type Right; abstract type Both <: (Left, Right);
subtype Nat <: Both; subtype Int <: Left; subtype Bool <: Right;
fn choose(x) domain((Nat), (Int), (Bool));
fn choose(x: Left) -> Int { 0 }
fn choose(x: Right) -> Int { 0 }
fn choose(x: Both) -> Int { 42 }
fn main() -> Int { let n: Nat = 1; choose(n) }";
    native(source, &[], exits(42), "abstract.vast");
    let crossed = format!(
        "{NUMERIC}
fn choose(x) domain((Int));
fn choose(x: Numeric) -> Int {{ 1 }}
fn choose(x: Any) requires (HasOrder) -> Int {{ 2 }}"
    );
    reject(&crossed, "E_DISPATCH_AMBIGUOUS");
    native(
        &format!(
            "{crossed}
fn choose(x: Numeric) requires (HasOrder) -> Int {{ 42 }}
fn main() -> Int {{ choose(1) }}"
        ),
        &[],
        exits(42),
        "abstract.vast",
    );
}

#[test]
fn malformed_hierarchies_and_memberships_are_rejected_even_without_generics() {
    for (source, code) in [
        ("abstract type A <: B; abstract type B <: A;", "E_HIERARCHY"),
        ("abstract type A <: A;", "E_HIERARCHY"),
        ("abstract type A <: Missing;", "E_NAME"),
        ("abstract type A <: Int;", "E_TYPE"),
        ("abstract type A <: (Any, Any);", "E_DUPLICATE"),
        (
            "abstract type A; subtype Int <: A; subtype Int <: A;",
            "E_DUPLICATE",
        ),
        ("abstract type A; subtype A <: A;", "E_TYPE"),
        (
            "abstract type A <: Number; subtype Bool <: A;",
            "E_HIERARCHY",
        ),
        ("subtype Bool <: Number;", "E_OWNER"),
        ("abstract type A; subtype Int <: Missing;", "E_NAME"),
    ] {
        reject(source, code);
        let response = kernel(request(source, "abstract.vast"), "check");
        assert_eq!(response["ok"], false, "{source}: {response}");
        common::assert_wire_rejected(&response, code);
    }
    let allowed = (0..58)
        .map(|i| format!("abstract type A{i};\n"))
        .collect::<String>();
    success(&common::check(&allowed, "abstract.vast"));
    reject(&(allowed + "abstract type Overflow;"), "E_LIMIT");
}

#[test]
fn selectors_do_not_create_value_types_or_change_body_audits() {
    for source in [
        format!("{NUMERIC} fn f(x: Int) -> Int {{ let y: Numeric = x; 0 }}"),
        format!("{NUMERIC} fn f(x: Fn<Numeric, Int>) -> Int {{ 0 }}"),
    ] {
        reject(&source, "E_UNSUPPORTED");
    }
    let mut forged = request(
        &format!("{NUMERIC} fn f(x: Int) -> Int {{ 0 }}"),
        "abstract.vast",
    );
    // The decoder admits only a concrete scalar type for a parameter.
    flat_module(&mut forged)["functions"][0]["params"][0]["ty"]["name"] = json!("Numeric");
    common::assert_wire_rejected(&kernel(forged, "check"), "E_PROTOCOL");
    for source in [
        format!("{NUMERIC} fn f(x) domain((Numeric));"),
        format!("{NUMERIC} fn f(x) domain(); fn f(x: Numeric) -> Nat {{ x }}"),
        format!(
            "{NUMERIC} fn f(x) domain((Nat)); fn f(x: Numeric) -> Int {{ x }} fn f(x: Nat) -> Int {{ int(x) }}"
        ),
    ] {
        reject(&source, "E_TYPE");
    }
    reject(
        &format!(
            "{NUMERIC} fn f(x) domain((Nat)); fn f(x: Numeric) -> Int {{ 0 }} fn main() -> Int {{ f(0) }}"
        ),
        "E_DISPATCH_DOMAIN",
    );
}

#[test]
fn abstract_declarations_reject_claimed_owners_and_malformed_records() {
    let raw = request(
        &format!("{NUMERIC} fn main() -> Int {{ 42 }}"),
        "abstract.vast",
    );
    assert_eq!(raw["version"], common::CURRENT_PROTOCOL);
    assert!(raw.get("input").is_none());
    assert_eq!(kernel(&raw, "check")["ok"], true);
    for mutation in ["input", "owner", "path", "span"] {
        let mut bad = raw.clone();
        match mutation {
            "input" => bad["input"] = json!("flat"),
            "owner" => flat_module(&mut bad)["abstract_types"][0]["owner"] = json!("trusted"),
            "path" => flat_module(&mut bad)["subtypes"][0]["target"]["path"] = json!([]),
            _ => flat_module(&mut bad)["abstract_types"][0]["span"]["line"] = json!(0),
        }
        common::assert_wire_rejected(&kernel(bad, "check"), "E_PROTOCOL");
    }
}

fn package_check(s: &Scratch) -> std::process::Output {
    s.check_manifest("app/Vastitas.toml")
}

#[test]
fn package_aliases_preserve_nominal_identity_and_exact_module_membership_authority() {
    let s = Scratch::empty("abstract packages");
    s.write_package("lib",
        "pub mod types { pub abstract type Numeric; subtype Int <: Numeric; } pub use types::Numeric as Exported;",
        "",
    );
    let app = "use dep::Exported as N; fn f(x) domain((Int)); fn f(x: N) -> Int { 42 } fn main() -> Int { f(1) }";
    s.write_package("app", app, "dep={path='../lib'}");
    success(&package_check(&s));
    success(
        &cli()
            .current_dir(&s.0)
            .args([
                "build",
                "--manifest-path",
                "app/Vastitas.toml",
                "-o",
                "program",
            ])
            .output()
            .unwrap(),
    );
    let out = Command::new(s.0.join("program")).output().unwrap();
    assert_eq!(ran(&out), exits(42));
    for source in [
        format!("{app} subtype Nat <: N;"),
        "mod a { pub abstract type A; mod child { subtype Int <: super::A; } }".into(),
    ] {
        s.write("app/main.vast", &source);
        let output = package_check(&s);
        assert!(!output.status.success());
        common::expect_code(&output, "E_OWNER");
    }
    s.write(
        "app/main.vast",
        "mod a { abstract type Hidden; } fn f(x) domain(); fn f(x: a::Hidden) -> Int { 0 }",
    );
    let output = package_check(&s);
    common::expect_code(&output, "E_VISIBILITY");
}

#[test]
fn raw_package_ir_cannot_forge_membership_authority_visibility_or_winners() {
    let s = Scratch::empty("nominal authority");
    s.write_package(
        "lib",
        "pub abstract type Numeric; subtype Int <: Numeric;",
        "",
    );
    s.write_package(
        "app",
        "fn f(x) domain((Int)); fn f(x: lib::Numeric) -> Int { 42 } fn main() -> Int { f(1) }",
        "lib={path='../lib'}",
    );
    let raw = s.captured("app/Vastitas.toml", common::CURRENT_PROTOCOL);
    assert_eq!(kernel(&raw, "check")["ok"], true);
    let packages = raw["packages"].as_array().unwrap();
    let lib = packages.iter().position(|p| p["name"] == "lib").unwrap();
    let app = packages.iter().position(|p| p["name"] == "app").unwrap();
    let mut unauthorized = raw.clone();
    let mut membership = unauthorized["packages"][lib]["modules"][0]["subtypes"][0].clone();
    membership["target"]["path"] = json!(["lib", "Numeric"]);
    unauthorized["packages"][app]["modules"][0]["subtypes"] = json!([membership]);
    common::assert_wire_rejected(&kernel(unauthorized, "check"), "E_OWNER");
    let mut hidden = raw.clone();
    hidden["packages"][lib]["modules"][0]["abstract_types"][0]["public"] = json!(false);
    common::assert_wire_rejected(&kernel(hidden, "check"), "E_VISIBILITY");
    for field in ["owner", "selected", "hierarchy"] {
        let mut forged = raw.clone();
        forged["packages"][app]["modules"][0]["methods"][0][field] = json!("trusted");
        common::assert_wire_rejected(&kernel(forged, "check"), "E_PROTOCOL");
    }
}
