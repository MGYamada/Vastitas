//! Stage 1a source declarations must be independently resolved by the Lean kernel.
mod common;
use common::{Run, Scratch, cli, exits, flat_module, root, success};
use serde_json::{Value, json};
use std::fs;
use std::path::PathBuf;
use std::process::Output;

/// The name of each test's source file; it has a space.
const FILE: &str = "dispatch input.vast";

fn check(source: &str) -> Output {
    common::check(source, FILE)
}

fn reject(source: &str, code: &str) -> String {
    common::reject(source, code, FILE)
}

fn native(source: &str, libraries: &[PathBuf], expected: Run) {
    common::native(source, libraries, expected, FILE);
}

fn request(source: &str) -> Value {
    common::request(source, "forged-dispatch.vast")
}

fn kernel(request: Value) -> Value {
    common::kernel(request, "check-entry")
}

fn assert_rejected(request: Value, code: &str) -> Value {
    let expected_version = request["version"].clone();
    let response = common::assert_rejected(request, code);
    assert_eq!(response["version"], expected_version, "{response}");
    response
}

#[test]
fn native_generic_arithmetic_uses_explicit_source_libraries() {
    let libraries = ["generic.vast", "nat.vast", "int.vast"]
        .map(|file| root().join("stdlib/src/arithmetic").join(file));
    common::native(
        include_str!("../examples/book/dispatch/dispatch-arithmetic.vast"),
        &libraries,
        common::shows(&["maximum(nat_to_int(total), 41) = 42"]),
        FILE,
    );
}

#[test]
fn unused_specializations_are_checked_and_retained() {
    let source = |parameters: &[&str]| {
        let typed: Vec<_> = parameters.iter().map(|p| format!("{p}: Any")).collect();
        request(&format!(
            "fn wide({}) domain();
fn wide({}) -> Int {{ 0 }}
fn unused() -> Int {{ 7 }}
fn main() -> Int {{ 42 }}",
            parameters.join(","),
            typed.join(",")
        ))
    };
    // The module has a function for each of the 4^5 specializations, although
    // `main` calls none. A link keeps every function of the root package.
    let program = common::lowered(source(&["a", "b", "c", "d", "e"]));
    assert_eq!(program.functions().len(), 1024 + 2);
    assert!(!program.ir.contains("call i32 @vq_f0("), "{}", program.ir);
    // The checker accepts the 4^6 specializations of six parameters, its
    // limit. With `main` and `unused` they pass the limit of a build.
    let limit = source(&["a", "b", "c", "d", "e", "f"]);
    assert_eq!(common::kernel(&limit, "check-entry")["ok"], true);
    let build = ["llvm-build", common::LLVM_TRIPLE, common::LLVM_LAYOUT];
    common::assert_wire_rejected(&common::kernel_with_args(&limit, &build), "E_LIMIT");
    reject(
        "fn wide(x) domain();
fn wide(x: Any) -> Int { x + 1 }
fn main() -> Int { 0 }",
        "E_TYPE",
    );
}

#[test]
fn specialization_cycles_use_readable_names() {
    let message = reject(
        "fn recursive(x) domain((Int));
fn recursive(x: Int) -> Int { recursive(x) }",
        "E_RECURSION",
    );
    assert!(
        message.contains("`recursive(Int)` → `recursive(Int)`"),
        "{message}"
    );
    assert!(!message.contains("__vastitas_"), "{message}");
}

#[test]
fn native_dispatch_lowering_preserves_dependent_geometry_and_packages() {
    native(
        "fn scalar_dimension(n) domain((Nat));
fn scalar_dimension(n: Nat) -> Int { int(n) }
fn make_ordinary(n: Nat) -> Pointed<Scheme, QQ> {
    let A = Affine(QQ, n);
    pack { scheme: A, point: origin(A) }
}
fn make_smooth(n: Nat) -> Pointed<CInfScheme, CInfReal> {
    let B = Affine(CInfReal, n);
    pack { scheme: B, point: origin(B) }
}
fn keep_ordinary(X: Scheme, p: Point<X, Base(QQ)>) -> Point<X, Base(QQ)> {
    apply(id(X), p)
}
fn keep_smooth(Y: CInfScheme, p: Point<Y, Base(CInfReal)>) -> Point<Y, Base(CInfReal)> {
    apply(compose(id(Y), id(Y)), p)
}
fn main() -> Int {
    unpack make_ordinary(3) as { scheme: X, point: p };
    let q: Point<X, Base(QQ)> = keep_ordinary(X, p);
    let ordinary = pack { scheme: X, point: apply(id(X), q) };
    unpack ordinary as { scheme: Z, point: r };
    let checked: Point<Z, Base(QQ)> = keep_ordinary(Z, r);
    unpack make_smooth(4) as { scheme: Y, point: s };
    let t: Point<Y, Base(CInfReal)> = keep_smooth(Y, s);
    scalar_dimension(dim(Z)) + scalar_dimension(dim(Y)) + 35
}",
        &[],
        exits(42),
    );
}

#[test]
fn library_method_diagnostics_keep_original_files_and_lines_after_lowering() {
    let scratch = Scratch::empty("dispatch");
    let application = scratch.write(
        FILE,
        "fn broken(x) domain((Int));\nfn main() -> Int { broken(0) }",
    );
    let library = scratch.0.join("method body.vast");
    fs::write(
        &library,
        "// library declaration\n\nfn broken(x: Int) -> Int {\n    true\n}\n",
    )
    .unwrap();
    let output = cli()
        .arg("check")
        .arg(&application)
        .arg("--lib")
        .arg(&library)
        .output()
        .unwrap();
    assert!(!output.status.success());
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(
        message.contains(&format!("{}:4:5: E_TYPE: ", library.display())),
        "{message}"
    );

    fs::write(
        &application,
        "fn cross(x) domain((Int));\nfn main() -> Int { cross(0) }",
    )
    .unwrap();
    let broad = scratch.0.join("broad method.vast");
    let ordered = scratch.0.join("ordered method.vast");
    fs::write(&broad, "// broad\nfn cross(x: Number) -> Int { 1 }\n").unwrap();
    fs::write(
        &ordered,
        "// capability method\n\nfn cross(x: Any) -> Int requires (HasOrder) { 2 }\n",
    )
    .unwrap();
    let output = cli()
        .arg("check")
        .arg(&application)
        .arg("--lib")
        .arg(&broad)
        .arg("--lib")
        .arg(&ordered)
        .output()
        .unwrap();
    assert!(!output.status.success());
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(message.contains(": E_DISPATCH_AMBIGUOUS: "), "{message}");
    assert!(
        message.contains(&format!("{}:2:1: note: ", broad.display())),
        "{message}"
    );
    assert!(
        message.contains(&format!("{}:3:1: note: ", ordered.display())),
        "{message}"
    );
}

#[test]
fn native_nominal_and_capability_selection_is_declaration_order_independent() {
    let families = "fn choose(value) domain((Int), (Nat), (Bool), (Unit));
fn rank(value) domain((Int), (Nat), (Bool), (Unit));";
    let methods = [
        "fn choose(x: Any) -> Int { 10 }",
        "fn choose(x: Number) -> Int { 20 }",
        "fn choose(x: Int) -> Int { 30 }",
        "fn rank(x: Any) -> Int requires (HasEq) { 1 }",
        "fn rank(x: Any) -> Int requires (HasOrder) { 2 }",
    ];
    let main = "fn main() -> Int {
    let n: Nat = 0;
    let selection = choose(0) == 30 && choose(n) == 20 && choose(true) == 10 && choose(()) == 10;
    let capabilities = rank(0) == 2 && rank(n) == 2 && rank(false) == 1 && rank(()) == 1;
    if selection && capabilities { 42 } else { -1 }
}";
    for ordered in [methods.to_vec(), methods.into_iter().rev().collect()] {
        native(
            &format!("{families}\n{}\n{main}", ordered.join("\n")),
            &[],
            exits(42),
        );
    }
}

#[test]
fn empty_families_and_zero_argument_domains_have_distinct_meanings() {
    native(
        "fn empty(x) domain();
fn constant() domain(());
fn constant() -> Int { 42 }
fn main() -> Int { constant() }",
        &[],
        exits(42),
    );
    reject(
        "fn empty(x) domain();
fn empty(x: Int) -> Int { 42 }
fn main() -> Int { empty(0) }",
        "E_DISPATCH_DOMAIN",
    );
    reject(
        "fn constant() domain(());
fn constant() -> Int requires (HasEq) { 42 }",
        "E_CAPABILITY",
    );
}

#[test]
fn coverage_is_checked_without_call_sites() {
    reject("fn missing(x) domain((Int));", "E_DISPATCH_COVERAGE");
    reject(
        "fn partial(x) domain((Int), (Nat));
fn partial(x: Int) -> Int { x }",
        "E_DISPATCH_COVERAGE",
    );
}

#[test]
fn ambiguity_outside_the_callable_domain_cannot_be_hidden() {
    let message = reject(
        "fn cross(x, y) domain((Bool, Bool));
fn cross(x: Any, y: Any) -> Int { 0 }
fn cross(x: Number, y: Any) -> Int { 1 }
fn cross(x: Any, y: Number) -> Int { 2 }",
        "E_DISPATCH_AMBIGUOUS",
    );
    assert!(message.contains("cross"), "{message}");
}

#[test]
fn specificity_uses_the_product_order_not_current_inhabitants() {
    reject(
        "fn cross(x) domain((Int), (Nat));
fn cross(x: Number) -> Int { 1 }
fn cross(x: Any) -> Int requires (HasOrder) { 2 }",
        "E_DISPATCH_AMBIGUOUS",
    );
    let message = reject(
        "fn describe(x) domain((Int), (Nat));
fn describe(x: Number) -> Int requires (HasOrder) { 1 }
fn describe(x: Int) -> Int { 2 }",
        "E_DISPATCH_AMBIGUOUS",
    );
    for expected in [
        "describe(Number) requires (HasOrder)",
        "describe(Int)",
        "has narrower selectors",
        "does not require HasOrder",
        "has stronger requirements",
        "help: declare `describe(Int) requires (HasOrder)`",
    ] {
        assert!(message.contains(expected), "missing {expected}: {message}");
    }
}

#[test]
fn pairwise_repairs_do_not_discharge_a_triple_ambiguity() {
    reject(
        "fn triple(x, y, z) domain((Int, Int, Int));
fn triple(x: Int, y: Any, z: Any) -> Int { 1 }
fn triple(x: Any, y: Int, z: Any) -> Int { 2 }
fn triple(x: Any, y: Any, z: Int) -> Int { 3 }
fn triple(x: Int, y: Int, z: Any) -> Int { 4 }
fn triple(x: Int, y: Any, z: Int) -> Int { 5 }
fn triple(x: Any, y: Int, z: Int) -> Int { 6 }",
        "E_DISPATCH_AMBIGUOUS",
    );
}

#[test]
fn canonical_capability_duplicates_and_impossible_requirements_are_rejected() {
    reject(
        "fn duplicate(x) domain((Int));
fn duplicate(x: Int) -> Int requires (HasOrder) { 1 }
fn duplicate(x: Int) -> Int requires (HasEq, HasOrder) { 2 }",
        "E_DUPLICATE",
    );
    reject(
        "fn impossible(x) domain((Bool));
fn impossible(x: Bool) -> Int requires (HasOrder) { 1 }",
        "E_CAPABILITY",
    );
    reject(
        "fn unknown(x) domain((Int));
fn unknown(x: Int) -> Int requires (HasMetric) { 1 }",
        "E_CAPABILITY",
    );
}

#[test]
fn key_limit_applies_to_the_whole_universe_even_for_an_empty_domain() {
    success(&check("fn boundary(p0, p1, p2, p3, p4, p5) domain();"));
    reject(
        "fn excessive(p0, p1, p2, p3, p4, p5, p6) domain();",
        "E_LIMIT",
    );
}

#[test]
fn every_applicable_body_is_checked_including_nonwinners_and_unexported_keys() {
    reject(
        "fn hidden(x) domain((Int), (Nat));
fn hidden(x: Number) -> Int { x }
fn hidden(x: Int) -> Int { 1 }
fn hidden(x: Nat) -> Int { 2 }",
        "E_TYPE",
    );
    reject(
        "fn hidden(x) domain((Int));
fn hidden(x: Number) -> Int { x }
fn hidden(x: Int) -> Int { 1 }",
        "E_TYPE",
    );
}

#[test]
fn expected_result_types_do_not_select_a_different_overload() {
    reject(
        "fn identity(x) domain((Int), (Nat));
fn identity(x: Int) -> Int { x }
fn identity(x: Nat) -> Nat { x }
fn main() -> Int { let n: Nat = identity(1); 0 }",
        "E_TYPE",
    );
    reject(
        "fn add(x, y) domain((Int, Int), (Nat, Nat));
fn add(x: Int, y: Int) -> Int { x + y }
fn add(x: Nat, y: Nat) -> Nat { x + y }
fn main() -> Int { let n: Nat = 1; self::add(n, 1) }",
        "E_DISPATCH_DOMAIN",
    );
}

#[test]
fn recursion_is_checked_after_concrete_method_selection() {
    reject(
        "fn recursive(x) domain((Int));
fn recursive(x: Int) -> Int { recursive(x) }",
        "E_RECURSION",
    );
    native(
        "fn promote(x) domain((Int), (Nat));
fn promote(x: Nat) -> Int { promote(int(x)) }
fn promote(x: Int) -> Int { x + 1 }
fn main() -> Int { let n: Nat = 41; promote(n) }",
        &[],
        exits(42),
    );
}

#[test]
fn forged_protocol_capabilities_and_candidate_hints_cannot_bypass_the_kernel() {
    let valid = request(
        "fn pick(x) domain((Bool));
fn pick(x: Bool) -> Int requires (HasEq) { 42 }
fn main() -> Int { pick(true) }",
    );
    assert_eq!(kernel(valid.clone())["ok"], true);
    let mut other_protocol = valid.clone();
    other_protocol["version"] = json!(1);
    assert_rejected(other_protocol, "E_PROTOCOL");

    let mut forged_facts = valid;
    flat_module(&mut forged_facts)["methods"][0]["requires"] = json!(["HasOrder"]);
    assert_rejected(forged_facts.clone(), "E_CAPABILITY");
    // No field can claim a capability: a claimed fact, at the top of the
    // request or as nested evidence, is an unknown field.
    let mut claimed = forged_facts.clone();
    claimed["capabilities"] = json!({"Bool": ["HasEq", "HasOrder"]});
    assert_rejected(claimed, "E_PROTOCOL");
    flat_module(&mut forged_facts)["generics"][0]["available_capabilities"] = json!(["HasOrder"]);
    flat_module(&mut forged_facts)["methods"][0]["capability_evidence"] = json!({"HasOrder": true});
    assert_rejected(forged_facts, "E_PROTOCOL");

    let mut ambiguous = request(
        "fn cross(x) domain((Int));
fn cross(x: Number) -> Int { 1 }
fn cross(x: Any) -> Int requires (HasOrder) { 2 }
fn main() -> Int { cross(0) }",
    );
    assert_rejected(ambiguous.clone(), "E_DISPATCH_AMBIGUOUS");
    // A claimed certificate or selection is an unknown field.
    let mut certified = ambiguous.clone();
    certified["dispatch_certificate"] = json!({"coherent": true, "covered": true});
    assert_rejected(certified, "E_PROTOCOL");
    flat_module(&mut ambiguous)["generics"][0]["selected_method"] = json!(0);
    flat_module(&mut ambiguous)["functions"][0]["body"]["result"]["candidate"] = json!(0);
    assert_rejected(ambiguous, "E_PROTOCOL");
}

#[test]
fn forged_private_names_and_dispatch_types_are_independently_rejected() {
    let valid = request(
        "fn pick(x) domain((Int));
fn pick(x: Int) -> Int { x }
fn main() -> Int { pick(42) }",
    );
    // No source declaration has a reserved name, so a call or a variable of
    // one does not resolve; a binder of one is reserved.
    let mut private_call = valid.clone();
    flat_module(&mut private_call)["functions"][0]["body"]["result"]["callee"] =
        json!("__vastitas_method_0_0");
    assert_rejected(private_call, "E_NAME");
    let mut private_binding = valid.clone();
    flat_module(&mut private_binding)["methods"][0]["params"][0]["name"] =
        json!("__vastitas_parameter");
    assert_rejected(private_binding, "E_RESERVED");
    let mut private_variable = valid.clone();
    flat_module(&mut private_variable)["methods"][0]["body"]["result"]["name"] =
        json!("__vastitas_parameter");
    assert_rejected(private_variable, "E_NAME");

    let mut invalid_domain = valid.clone();
    flat_module(&mut invalid_domain)["generics"][0]["domain"][0][0]["name"] = json!("Number");
    assert_rejected(invalid_domain, "E_TYPE");
    let mut invalid_selector = valid.clone();
    // `Scheme` is no scalar selector, and the module declares no such name.
    flat_module(&mut invalid_selector)["methods"][0]["params"][0]["ty"]["name"] = json!("Scheme");
    assert_rejected(invalid_selector, "E_NAME");
    // A selector that names a declared function or generic resolves, but it
    // is no abstract type.
    for name in ["main", "pick"] {
        let mut declared_selector = valid.clone();
        flat_module(&mut declared_selector)["methods"][0]["params"][0]["ty"]["name"] = json!(name);
        let response = assert_rejected(declared_selector, "E_TYPE");
        assert_eq!(
            response["diagnostics"][0]["message"], "expected an abstract type declaration",
            "{name}: {response}"
        );
    }
}
