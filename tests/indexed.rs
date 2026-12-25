mod common;
use common::{Scratch, cli, kernel, success};
use serde_json::{Value, json};

const GEO: &str = include_str!("../examples/packages/geometry/indexed/geo.vast");
const MAIN: &str = include_str!("../examples/packages/geometry/indexed/main.vast");

/// The example without its observation (#836), so that the requests of this
/// file carry no observations.
fn unobserved_main() -> String {
    common::checked_replace(MAIN, "show!(", "(")
}

fn fixture(source: &str) -> Scratch {
    let s = Scratch::empty("indexed wire");
    s.write(
        "Vastitas.toml",
        "[package]\nedition = \"2026\"\nname='indexed_test'\nversion='0.1.0'\nroot='main.vast'\n",
    );
    s.write("main.vast", source);
    s.write("geo.vast", GEO);
    s
}

fn check(s: &Scratch) -> std::process::Output {
    s.check_manifest("Vastitas.toml")
}

fn request(s: &Scratch) -> Value {
    s.captured("Vastitas.toml", common::CURRENT_PROTOCOL)
}

#[track_caller]
fn rejected(source: &str, code: &str) -> String {
    let result = check(&fixture(source));
    assert!(!result.status.success(), "accepted {source}");
    common::expect_code(&result, code)
}

/// The result type of a call of `apply(M, P)` depends on its operands, so it
/// stays a rule on calls (#737): the declaration is valid, and a call whose
/// result `P<Y, S>` is not a type is `E_ENDPOINT`.
#[test]
fn an_apply_call_into_a_point_family_that_does_not_admit_the_target_is_rejected_at_the_call() {
    let declarations = "indexed marker QQ;
indexed implementation Grid(QQ, affine_descriptor) capabilities(origin);
indexed implementation Plain(QQ, affine_descriptor) capabilities();
indexed classification Scheme { parents(); domain(Grid); };
indexed classification All { parents(); domain(Grid, Plain); };
indexed global Base(Grid);
indexed family Point(object(Scheme), object(Scheme)) = point constraints(same_base(0, 1));
indexed family Mor(object(All), object(All)) = morphism constraints(same_base(0, 1));
indexed primitive ap = apply(Mor, Point);
fn main() -> Int { 0 }
";
    success(&check(&fixture(declarations)));
    let call = format!(
        "{declarations}fn f(X: Object<Grid, QQ>, Y: Object<Plain, QQ>, m: self::Mor<X, Y>, p: self::Point<X, Base>) -> Int {{ let q = ap(m, p); 0 }}\n"
    );
    let stderr = rejected(&call, "E_ENDPOINT");
    assert!(
        stderr.contains("main.vast:11:")
            && stderr.contains("ap would produce Point<Y, Base>, which is not a valid type"),
        "{stderr}"
    );
}

#[test]
fn declaration_package_and_static_fn_compile_to_native() {
    let adjacent = MAIN
        .replace(
            "let q:",
            "let same: Object<geo::Scheme, geo::QQ>= Y;\n    let q:",
        )
        .replace("> =", ">=");
    let s = fixture(&adjacent);
    success(&check(&s));
    success(
        &cli()
            .current_dir(&s.0)
            .args(["build", "--manifest-path", "Vastitas.toml", "-o", "program"])
            .output()
            .unwrap(),
    );
    let output = std::process::Command::new(s.0.join("program"))
        .output()
        .unwrap();
    assert_eq!(
        common::ran(&output),
        common::shows(&["increment(int(geo::dim(Y))) = 42"])
    );
}

#[test]
fn indexed_calls_explain_missing_conversion_and_literal_pair_inference() {
    for (source, hint, code) in [
        (
            "mod geo; fn main() -> Int { nat_to_int(1) }",
            "arithmetic standard library",
            "E_NAME",
        ),
        (
            "mod geo; fn first(p: Pair<Nat>) -> Nat { pair_first(p) } fn main() -> Int { int(first(pair(0, 1))) }",
            "pair infers its operands independently",
            "E_TYPE",
        ),
    ] {
        let result = check(&fixture(source));
        assert!(!result.status.success());
        let message = String::from_utf8_lossy(&result.stderr);
        assert!(message.contains(hint), "{message}");
        let response = kernel(request(&fixture(source)), "check");
        common::assert_wire_rejected(&response, code);
        assert!(
            response["diagnostics"][0]["notes"]
                .as_array()
                .unwrap()
                .iter()
                .any(|note| note["message"].as_str().unwrap().contains(hint)),
            "{response}"
        );
    }
}

#[test]
fn actual_rust_wire_is_current_and_indexed_declarations_belong_to_modules() {
    let original = request(&fixture(&unobserved_main()));
    assert_eq!(original["version"], common::CURRENT_PROTOCOL);
    assert_eq!(kernel(&original, "check")["ok"], true);
    // At the top of a request, indexed declarations are an unknown field.
    let mut flat = common::request("fn main() -> Int { 42 }", "flat.vast");
    flat["indexed_declarations"] = json!([]);
    common::assert_wire_rejected(&kernel(flat, "check"), "E_PROTOCOL");
}

#[test]
fn forged_wire_metadata_never_becomes_checked_authority() {
    let original = request(&fixture(&unobserved_main()));
    let root = original["packages"][0]["modules"]
        .as_array()
        .unwrap()
        .iter()
        .position(|m| m["path"] == json!([]))
        .unwrap();
    let geo = original["packages"][0]["modules"]
        .as_array()
        .unwrap()
        .iter()
        .position(|m| m["path"] == json!(["geo"]))
        .unwrap();
    let pointers = [
        "/checked_core".into(),
        "/namespace_receipt".into(),
        "/packages/0/owner".into(),
        format!("/packages/0/modules/{geo}/indexed_declarations/0/owner"),
        format!("/packages/0/modules/{root}/functions/0/body/result/checked"),
        format!("/packages/0/modules/{root}/functions/0/params/0/ty/owner"),
    ];
    for pointer in pointers {
        let mut raw = original.clone();
        let (parent, key) = pointer.rsplit_once('/').unwrap();
        raw.pointer_mut(parent).unwrap()[key] = json!(true);
        let result = kernel(raw, "check-entry");
        assert_eq!(result["ok"], false, "{pointer}: {result}");
        common::assert_wire_rejected(&result, "E_PROTOCOL");
    }
    let mut raw = original;
    raw["input"] = json!("flat");
    common::assert_wire_rejected(&kernel(raw, "check"), "E_PROTOCOL");
}

#[test]
fn same_dimensions_do_not_identify_separately_generated_objects() {
    rejected(
        "mod geo; fn main() -> Int { let X = geo::affine(2); let Y = geo::affine(2); let p: geo::Point<Y, geo::Base> = geo::origin(X); 0 }",
        "E_TYPE",
    );
}

#[test]
fn indexed_annotations_and_lambdas_preserve_scope() {
    rejected(
        "mod geo; fn main() -> Int { let X = geo::affine(2); let f = fn(n: Int) -> Int { n + int(geo::dim(X)) }; 0 }",
        "E_CAPTURE",
    );
    rejected(
        "mod geo; fn main() -> Int { let escaped = { let X = geo::affine(2); let packed = pack geo::Pointed<geo::Scheme, geo::QQ> { witness: X, fields: [geo::origin(X)] }; unpack packed as { witness: Y, fields: [p] }; p }; 0 }",
        "E_ESCAPE",
    );
}

#[test]
fn invalid_callable_types_point_to_the_innermost_fn_in_source() {
    for line in [
        "fn bad(f: Fn<geo::Point<geo::Base, geo::Base>, Int>) -> Int { 0 }",
        "fn bad() -> Int { let f: Fn<Object<geo::Scheme, geo::QQ>, Int> = fn(x: Int) -> Int { x }; 0 }",
        "fn bad() -> Fn<(), Coords<c>> { fn() -> Int { 0 } }",
        "fn bad(f: Fn<(Int, Pair<Int>), Int>) -> Int { 0 }",
        "fn bad(f: Fn<Int, Fn<Int, geo::Point<geo::Base, geo::Base>>>) -> Int { 0 }",
    ] {
        let source = format!("mod geo;\n{line}\nfn main() -> Int {{ 0 }}");
        let column = line.rfind("Fn<").unwrap() + 1;
        let message = rejected(&source, "E_TYPE");
        assert!(
            message.contains(&format!("main.vast:2:{column}: E_TYPE: Fn signatures support scalars, finite Hom and recursive Fn types")),
            "{message}"
        );
    }
}

#[test]
fn unsupported_fn_components_precede_namespace_diagnostics() {
    let duplicate = "fn twin() -> Int { 1 }\nfn twin() -> Int { 2 }\nfn main() -> Int { 0 }";
    let invalid = format!("{duplicate}\nfn bad(f: Fn<Pair<Int>, Int>) -> Int {{ 0 }}");
    for manifest in [false, true] {
        let diagnostic = |source: &str, code: &str| {
            let s = fixture(source);
            let result = if manifest {
                check(&s)
            } else {
                s.cli().args(["check", "main.vast"]).output().unwrap()
            };
            common::expect_code(&result, code)
        };
        assert!(diagnostic(duplicate, "E_DUPLICATE").contains("main.vast:2:"));
        let error = diagnostic(&invalid, "E_TYPE");
        assert!(
            error.contains("main.vast:4:11: E_TYPE: Fn signatures"),
            "{error}"
        );
        assert!(!error.contains("E_DUPLICATE"));
    }
}

#[test]
fn a_forged_indexed_callable_leaf_is_still_a_protocol_error() {
    let mut wire = request(&fixture(
        "mod geo; fn ok(f: Fn<Int, Int>) -> Int { f(0) } fn take_point(p: geo::Point<geo::Base, geo::Base>) -> Int { 0 } fn main() -> Int { 0 }",
    ));
    let reply = kernel(&wire, "check");
    assert_eq!(reply["ok"], true, "{reply}");
    let root = wire["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|m| m["path"] == json!([]))
        .unwrap();
    let point = root["functions"][1]["params"][0]["ty"].clone();
    let params = &mut root["functions"][0]["params"];
    assert_eq!(point["kind"], "indexed_apply");
    params[0]["ty"]["params"][0] = point;
    common::assert_wire_rejected(&kernel(wire, "check"), "E_PROTOCOL");
}

#[test]
fn all_package_fields_and_unapplied_method_bodies_are_checked() {
    rejected(
        "mod geo; fn main() -> Int { let X = geo::affine(2); let packed = pack geo::Pointed<geo::Scheme, geo::QQ> { witness: X, fields: [] }; 0 }",
        "E_ENDPOINT",
    );
    rejected(
        "mod geo; fn choose(x) domain((Int)); fn choose(x: Int) -> Int { x } contribution bad: choose { fn choose(x: Int) -> Int { true } } fn main() -> Int { choose(42) }",
        "E_TYPE",
    );
}

#[test]
fn rich_bodies_work_inside_scalar_methods_and_explicit_assemblies() {
    let source = "mod geo; fn choose(x) domain((Int)); contribution add: choose { fn choose(x: Int) -> Int { let X = geo::affine(2); let f = fn(y: Int) -> Int { y + 1 }; f(x) + int(geo::dim(X)) } } assemble choose { apply add; } fn main() -> Int { choose(39) }";
    success(&check(&fixture(source)));
}

#[test]
fn nongeometric_indexed_family_uses_the_same_annotation_checker() {
    let source = "mod geo; indexed family Record(domain, marker, natural, object(geo::Scheme)) = token constraints(over(3, 1)); fn inspect(X: Object<geo::Scheme, geo::QQ>, token: Record<geo::Scheme, geo::QQ, 18446744073709551616, X>) -> Int { int(geo::dim(X)) } fn main() -> Int { 42 }";
    success(&check(&fixture(source)));
    rejected(&source.replace("18446744073709551616", "geo::QQ"), "E_TYPE");
    rejected(
        &source.replace(
            "geo::QQ, 18446744073709551616, X",
            "geo::QQ, 18446744073709551616",
        ),
        "E_TYPE",
    );
}
