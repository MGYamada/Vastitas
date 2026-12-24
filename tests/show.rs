//! The frontend and kernel check the two output forms independently.
//! Native tests compare both streams, statement order and the exit status.
mod common;
use common::{
    Run, Scratch, captured_wire, checked_replace, cli, exits, expect_code, kernel, native, success,
};
use serde_json::{Value, json};

const FILE: &str = "show.vast";

fn run(source: &str, expected: Run) {
    native(source, &[], expected, FILE);
}

#[track_caller]
fn reject(source: &str, code: &str) -> String {
    let message = common::reject(source, code, FILE);
    assert!(!message.contains("legacy_flat::"), "{message}");
    message
}

/// The wire request that checking the flat program `source` sends, which must
/// use protocol `version`.
fn flat_wire(source: &str, version: u64) -> Value {
    let scratch = Scratch::empty("show wire");
    let path = scratch.write(FILE, source);
    let mut command = cli();
    command.arg("check").arg(path);
    captured_wire(command, version)
}

/// The functions of the root module of a request.
fn functions(wire: &mut Value) -> &mut Vec<Value> {
    wire["packages"][0]["modules"][0]["functions"]
        .as_array_mut()
        .unwrap()
}

fn function<'a>(wire: &'a mut Value, name: &str) -> &'a mut Value {
    functions(wire)
        .iter_mut()
        .find(|function| function["name"] == name)
        .unwrap()
}

#[test]
fn the_result_of_main_is_the_exit_status_modulo_256() {
    for (result, status) in [
        ("0", 0),
        ("42", 42),
        ("300", 44),
        ("0 - 1", 255),
        ("0 - 256", 0),
        ("255 + 256 * 1000000000000000000000000000000", 255),
    ] {
        run(&format!("fn main() -> Int {{ {result} }}"), exits(status));
    }
}

#[test]
fn a_resource_entry_returns_its_exit_status() {
    for (result, status) in [("300", 44), ("0 - 1", 255)] {
        let scratch = Scratch::empty("show resource");
        scratch.write_package(
            "app",
            &format!("resource fn main() -> Int {{ value {{ {result} }} }}"),
            "",
        );
        assert_eq!(
            scratch.check_build_and_run("app/Vastitas.toml"),
            exits(status)
        );
    }
}

#[test]
fn unit_and_static_function_slots_build_with_or_without_unrelated_output() {
    for template in [
        "fn inc(x: Int) -> Int { x + 1 }
fn main() -> Int { let f = inc; @ let x = f(1); if x == 2 { 42 } else { 1 } }",
        "fn invoke(f: Fn<Int, Int>, x: Int) -> Int { f(x) }
fn keep(f: Fn<Int, Int>) -> Fn<Int, Int> { f }
fn main() -> Int {
    let increment: Fn<Int, Int> = fn(x: Int) -> Int { x + 1 };
    let result = invoke(keep(increment), 41);
    @
    result
}",
        "fn pick(x: Unit) -> Int { 42 }
fn main() -> Int { let u: Unit = (); @ pick(u) }",
    ] {
        for (statement, stdout, stderr) in [
            ("", "", ""),
            ("println!(7);", "7\n", ""),
            ("let seven = show!(7);", "", "7 = 7\n"),
        ] {
            let source = template.replace('@', statement);
            let expected = || Run {
                status: 42,
                stdout: stdout.into(),
                stderr: stderr.into(),
            };
            run(&source, expected());
            let scratch = Scratch::empty("output and erased values");
            scratch.write_package("app", &source, "");
            assert_eq!(scratch.check_build_and_run("app/Vastitas.toml"), expected());
        }
    }
}

#[test]
fn retained_finite_values_report_the_first_output_statement() {
    let scratch = Scratch::empty("finite output");
    let manifest = "app/Vastitas.toml";
    let refused = |source: &str, name: &str, line: usize, (user, place): (&str, usize)| {
        scratch.write_package("app", source, "");
        success(&scratch.check_manifest(manifest));
        let message = common::refused_build(
            &mut scratch.command("build", manifest),
            &scratch.0.join("program"),
            "E_UNSUPPORTED",
        );
        let expected = format!(
            "app/main.vast:{line}:5: E_UNSUPPORTED: `{name}` cannot be built with finite values"
        );
        assert!(message.contains(&expected), "{message}");
        assert!(message.contains("without output statements"), "{message}");
        // The function that needs the finite backend can be another one.
        let note = format!("app/main.vast:{place}:1: note: `{user}` has a finite value");
        assert!(message.contains(&note), "missing {note}\n{message}");
    };
    let (category, _) = include_str!("fixtures/finite-chain.vast")
        .split_once("fn main")
        .unwrap();
    let source = |statement: &str| {
        format!(
            "{category}fn main() -> Int {{
    let product = finite::lookup::<C::composition>(C::rightId, C::up);
    {statement}
    if product == C::up {{ 0 }} else {{ 1 }}
}}"
        )
    };
    scratch.write_package("app", &source(""), "");
    assert_eq!(scratch.check_build_and_run(manifest), exits(0));
    for (statement, name) in [
        ("println!(7);", "println!"),
        ("let seven = show!(7);", "show!"),
        ("println!(product == C::up);", "println!"),
        ("let first = show!(7);\n    println!(first);", "show!"),
    ] {
        let main = category.lines().count() + 1;
        refused(&source(statement), name, main + 2, ("main", main));
    }
    // The first function can use a finite type without an ordinal literal.
    for (user, helper, result) in [
        ("keep", "fn keep(x: Bit<>) -> Bit<> { x }", "0"),
        (
            "equal",
            "fn equal(x: Bit<>, y: Bit<>) -> Bool { x == y }",
            "if equal(Bit::yes, Bit::yes) { 0 } else { 1 }",
        ),
    ] {
        let text = format!(
            "indexed finite Bit {{ yes; no; }}\n{helper}\nfn main() -> Int {{\n    @\n    {result}\n}}"
        );
        scratch.write_package("app", &text.replace('@', ""), "");
        assert_eq!(scratch.check_build_and_run(manifest), exits(0));
        refused(&text.replace('@', "println!(7);"), "println!", 4, (user, 2));
    }
    // A category declaration alone does not require a finite operation.
    scratch.write_package(
        "app",
        &format!("{category}fn main() -> Int {{ println!(7); 0 }}"),
        "",
    );
    assert_eq!(
        scratch.check_build_and_run(manifest),
        Run {
            stdout: "7\n".into(),
            ..exits(0)
        }
    );
}

#[test]
fn shown_values_print_once_in_order_and_are_used_later() {
    run(
        "fn twice(x: Int) -> Int { x + x }
fn main() -> Int {
    let a = show!(twice(21));
    let n: Nat = show!(3 - 5);
    let b = show!(a < 50 && !(a == 43));
    let u = show!(());
    let p: Pair<Int> = show!(pair(a, -3));
    let q = show!(pair(n, n + 7));
    let total = show!(pair_first(p) + pair_second(p) + a);
    total - 81
}",
        common::shows(&[
            "twice(21) = 42",
            "3 - 5 = 0",
            "a < 50 && !(a == 43) = true",
            "() = ()",
            "pair(a, -3) = (42, -3)",
            "pair(n, n + 7) = (0, 7)",
            "pair_first(p) + pair_second(p) + a = 81",
        ]),
    );
    // Evaluated once: a value used many times is written once, and the
    // statements without `show!` write nothing. The result is still the
    // exit status.
    run(
        "fn main() -> Int {
    let x = show!(10 * 10 * 10);
    let y = x + x + x;
    let z = show!(y - x);
    z + x - 3000 + 300
}",
        Run {
            status: 44,
            ..common::shows(&["10 * 10 * 10 = 1000", "y - x = 2000"])
        },
    );
}

#[test]
fn a_label_is_the_source_text_with_runs_of_whitespace_as_one_space() {
    run(
        "fn add(a: Int, b: Int) -> Int { a + b }
fn main() -> Int {
    let shown = show!(  self::add(1,
            2)   +   3 );
    0
}",
        common::shows(&["self::add(1, 2) + 3 = 6"]),
    );
}

#[test]
fn shown_names_do_not_collide_with_generated_names() {
    // The generated entry point binds Core symbols, never source names, and
    // writes the label as a string literal.
    run(
        "fn main() -> Int {
    let v_0 = 7;
    let status = show!(v_0 + 1);
    let toString = show!(status * 2);
    let pure = show!(toString - status);
    pure - 8
}",
        common::shows(&["v_0 + 1 = 8", "status * 2 = 16", "toString - status = 8"]),
    );
}

#[test]
fn show_stands_only_in_the_top_level_lets_of_main() {
    for source in [
        "fn other() -> Int { let x = show!(1); x } fn main() -> Int { other() }",
        "fn main() -> Int { let x = { let y = show!(1); y }; x }",
        "fn main() -> Int { let x = if true { let y = show!(1); y } else { 0 }; x }",
        "fn main() -> Int { let f = fn(a: Int) -> Int { let b = show!(a); b }; f(1) }",
        "fn add(a: Int, b: Int) -> Int { a + b } fn main() -> Int { let x = self::add(show!(1), 2); x }",
        "fn main() -> Int { let x = show!(1) + 1; x }",
        "fn main() -> Int { let x = (show!(1)); x }",
        "fn main() -> Int { show!(1) }",
    ] {
        let message = reject(source, "E_UNSUPPORTED");
        assert!(message.contains("`show!` is allowed only"), "{message}");
    }
    let message = reject("fn main() -> Int { let x = dbg!(1); x }", "E_UNSUPPORTED");
    assert!(message.contains("`dbg!` is not supported"), "{message}");
    // A function value and a value of a legacy geometric type are not shown.
    reject(
        "fn main() -> Int { let f = show!(fn(a: Int) -> Int { a }); 0 }",
        "E_TYPE",
    );
    let message = reject(
        "fn main() -> Int { let X = Affine(QQ, 2); let p = show!(origin(X)); 0 }",
        "E_TYPE",
    );
    assert!(
        message.contains("`show!` cannot display a value of type"),
        "{message}"
    );
}

/// A flat unit has the legacy geometry with `show!` as without it, also from
/// a `--lib` input (#533): every flat request carries `legacy_geometry`, which
/// lifts the restriction of #836.
#[test]
fn show_stands_beside_legacy_geometry_in_flat_input() {
    let geometry = "fn carry(X: Scheme, p: Point<X, Base(QQ)>) -> Point<X, Base(QQ)> {
    apply(compose(id(X), id(X)), p)
}";
    let main = "fn main() -> Int {
    let X = Affine(QQ, 3);
    let q: Point<X, Base(QQ)> = carry(X, origin(X));
    let d = show!(dim(X));
    let n = show!(int(d) - 3);
    n
}";
    common::unsupported_flat(&format!("{geometry}\n{main}"), &[], FILE);
    let library = Scratch::empty("show geometry library");
    let path = library.write("geometry.vast", geometry);
    common::unsupported_flat(main, &[path], FILE);
    let wire = flat_wire(&format!("{geometry}\n{main}"), common::CURRENT_PROTOCOL);
    assert_eq!(wire["legacy_geometry"], true, "{wire}");
}

#[test]
fn show_is_refused_outside_the_entry_point_of_packages() {
    let scratch = Scratch::empty("show packages");
    scratch.write_package(
        "dep",
        "pub fn value() -> Int { 1 }\nfn main() -> Int { let x = show!(1); x }",
        "",
    );
    scratch.write_package(
        "app",
        "fn main() -> Int { let x = show!(dep::value()); 0 }",
        "dep = { path = '../dep' }",
    );
    let output = scratch.check_manifest("app/Vastitas.toml");
    let message = expect_code(&output, "E_UNSUPPORTED");
    assert!(message.contains("dep/main.vast:2:"), "{message}");
    for source in [
        "mod inner { fn main() -> Int { let x = show!(1); x } }\nfn main() -> Int { 0 }",
        "resource fn main() -> Int { value { let x = show!(1); x } }",
        "mod inner { fn main() -> Int { println!(1); 0 } }\nfn main() -> Int { 0 }",
        "resource fn main() -> Int { value { println!(1); 0 } }",
        "resource fn main() -> Int { println!(1); value { 0 } }",
        "resource fn main() -> Int { let x = show!(1); value { 0 } }",
        "resource fn main() -> Int { let x: Int = show!(1); value { 0 } }",
        "resource fn main() -> Int { let x: Int = println!(1); value { 0 } }",
    ] {
        let scratch = Scratch::empty("show modules");
        scratch.write_package("app", source, "");
        expect_code(
            &scratch.check_manifest("app/Vastitas.toml"),
            "E_UNSUPPORTED",
        );
    }
    // A package with the legacy geometry and no `[geometry_compat]` export
    // cannot use `show!`: its request carries no `legacy_geometry`, the
    // kernel rejects the legacy form, and the driver adds a note that names
    // `show!` as the cause.
    let scratch = Scratch::empty("show legacy package");
    scratch.write_package(
        "app",
        "fn main() -> Int {\n    let X = Affine(QQ, 2);\n    let n = show!(int(dim(X)));\n    0\n}",
        "",
    );
    let message = expect_code(&scratch.check_manifest("app/Vastitas.toml"), "E_TYPE");
    assert!(
        message.contains("main.vast:2:")
            && message.contains("note: help: a package that uses `show!` or `println!` has the legacy geometry only with a `[geometry_compat]` export"),
        "{message}"
    );
    // Without `show!` the same package checks.
    scratch.write_package(
        "app",
        "fn main() -> Int {\n    let X = Affine(QQ, 2);\n    int(dim(X)) - 2\n}",
        "",
    );
    success(&scratch.check_manifest("app/Vastitas.toml"));
    // An object is no displayable value; the kernel names its type.
    let scratch = Scratch::empty("show object");
    scratch.copy_sources(
        &common::root().join("examples/packages/geometry/indexed"),
        "app",
        &[],
    );
    scratch.write(
        "app/main.vast",
        &checked_replace(
            &common::read(&common::root().join("examples/packages/geometry/indexed/main.vast")),
            "let packed = make(41);",
            "let object = show!(geo::affine(3));\n    let packed = make(41);",
        ),
    );
    let message = expect_code(&scratch.check_manifest("app/Vastitas.toml"), "E_TYPE");
    assert!(
        message.contains("`show!` cannot display a value of type"),
        "{message}"
    );
}

#[test]
fn show_adds_observations_to_the_flat_request_and_check_is_unchanged() {
    // Every flat unit is one package with the legacy geometry (#533); only
    // `show!` adds observations.
    let plain = flat_wire(
        "fn main() -> Int { let x = 1 + 1; x }",
        common::CURRENT_PROTOCOL,
    );
    assert!(plain.get("input").is_none(), "{plain}");
    assert_eq!(plain["legacy_geometry"], true);
    assert!(plain.to_string().find("observations").is_none());
    let mut observed = flat_wire(
        "fn helper() -> Int { 1 }\nfn main() -> Int { let x = helper(); let y = show!(x + 1); y }",
        common::CURRENT_PROTOCOL,
    );
    assert!(observed.get("input").is_none(), "{observed}");
    assert_eq!(
        function(&mut observed, "main")["observations"],
        json!([{ "statement": 1, "label": "x + 1" }])
    );
    // `vastitas check` prints its status line and nothing of the program.
    let scratch = Scratch::empty("show check");
    let path = scratch.write(FILE, "fn main() -> Int { let x = show!(41 + 1); 0 }");
    let output = cli().arg("check").arg(&path).output().unwrap();
    success(&output);
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        format!("checked {}\n", path.display())
    );
}

#[test]
fn the_kernel_refuses_tampered_observations() {
    let source = "fn helper() -> Int { let h = 1 + 1; h }\nfn main() -> Int { let f = helper; let x = show!(f() + 1); x }";
    let wire = flat_wire(source, common::CURRENT_PROTOCOL);
    for mode in ["check", "check-entry"] {
        assert_eq!(kernel(&wire, mode)["ok"], true, "{mode}");
    }
    let tampered = |change: &dyn Fn(&mut Value)| {
        let mut wire = wire.clone();
        change(&mut wire);
        wire
    };
    let cases: [(&str, Value, &str); 5] = [
        (
            "an observation outside main",
            tampered(&|wire| {
                let observations = function(wire, "main")
                    .as_object_mut()
                    .unwrap()
                    .remove("observations")
                    .unwrap();
                function(wire, "helper")["observations"] = observations;
                function(wire, "helper")["observations"][0]["statement"] = json!(0);
            }),
            "E_UNSUPPORTED",
        ),
        (
            "a function value",
            tampered(&|wire| function(wire, "main")["observations"][0]["statement"] = json!(0)),
            "E_TYPE",
        ),
        (
            "no such statement",
            tampered(&|wire| function(wire, "main")["observations"][0]["statement"] = json!(2)),
            "E_PROTOCOL",
        ),
        (
            "an empty list",
            tampered(&|wire| function(wire, "main")["observations"] = json!([])),
            "E_PROTOCOL",
        ),
        (
            "a foreign field",
            tampered(&|wire| function(wire, "main")["observations"][0]["type"] = json!("Int")),
            "E_PROTOCOL",
        ),
    ];
    for (name, wire, code) in cases {
        for mode in ["check", "check-entry"] {
            let response = kernel(&wire, mode);
            assert_eq!(response["ok"], false, "{name}: {response}");
            assert_eq!(
                response["diagnostics"][0]["code"], code,
                "{name}: {response}"
            );
            assert!(response.get("lean_source").is_none(), "{name}");
        }
    }
}

#[test]
fn observations_name_the_position_of_their_statement_among_all_statements() {
    let mut wire = common::request(
        "fn main() -> Int {
    let a = 1;
    unpack a as { scheme: X, point: p };
    let b = show!(a   +
        1);
    let c = b;
    let d: Int = show!(c);
    0
}",
        FILE,
    );
    let request = common::flat_module(&mut wire);
    assert_eq!(
        request["functions"][0]["observations"],
        serde_json::json!([{"statement":2, "label":"a + 1"}, {"statement":4, "label":"c"}])
    );
    // The request sends the statements without `show!`.
    let statements = &request["functions"][0]["body"]["statements"];
    assert_eq!(statements[2]["value"]["kind"], "binary");
    assert_eq!(statements[4]["value"]["kind"], "variable");
}

/// #533 (#762): a package source that begins with `vastitas:compat:` is
/// reserved. The kernel accepts one only in the request of a flat unit that
/// `cli/Frontend/Wire.lean` writes: its one package `legacy_flat`, which is the
/// root, without dependencies or `geometry_compat`, with one public root
/// module. Every other use, in that request or in a package request, is
/// `E_PROTOCOL`.
#[test]
fn compatibility_package_identities_are_reserved_for_the_flat_unit() {
    common::prepare_stdlib_package();
    let flat = flat_wire(
        "fn main() -> Int { let x = show!(1 + 1); x }",
        common::CURRENT_PROTOCOL,
    );
    assert_eq!(flat["packages"][0]["source"], "vastitas:compat:flat");
    assert_eq!(kernel(&flat, "check")["ok"], true, "{flat}");
    let manifest =
        |name: &str| common::root().join(format!("examples/packages/{name}/Vastitas.toml"));
    let package = captured_wire(
        common::manifest_command("check", manifest("core/hello")),
        common::CURRENT_PROTOCOL,
    );
    assert_eq!(kernel(&package, "check")["ok"], true, "{package}");
    let geometry = captured_wire(
        common::manifest_command("check", manifest("geometry/geometry-compat")),
        common::CURRENT_PROTOCOL,
    );
    let profile = geometry["packages"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|package| package.get("geometry_compat").cloned())
        .expect("a geometry_compat export");
    let changed = |wire: &Value, change: &dyn Fn(&mut Value)| {
        let mut wire = wire.clone();
        change(&mut wire);
        wire
    };
    let root_module = flat["packages"][0]["modules"][0].clone();
    let cases = [
        (
            "another name",
            changed(&flat, &|wire| {
                wire["packages"][0]["name"] = json!("other_flat")
            }),
        ),
        (
            "another version",
            changed(&flat, &|wire| {
                wire["packages"][0]["version"] = json!("2.0.0")
            }),
        ),
        (
            "another root",
            changed(&flat, &|wire| {
                wire["root"] = json!("/elsewhere/Vastitas.toml")
            }),
        ),
        (
            "a dependency",
            changed(&flat, &|wire| {
                wire["packages"][0]["dependencies"] =
                    json!([{"alias": "dep", "target": "vastitas:compat:flat"}])
            }),
        ),
        (
            "a geometry_compat export",
            changed(&flat, &|wire| {
                wire["packages"][0]["geometry_compat"] = profile.clone()
            }),
        ),
        (
            "a second module",
            changed(&flat, &|wire| {
                let mut inner = root_module.clone();
                inner["path"] = json!(["inner"]);
                inner["functions"] = json!([]);
                wire["packages"][0]["modules"]
                    .as_array_mut()
                    .unwrap()
                    .push(inner);
            }),
        ),
        (
            "a private root module",
            changed(&flat, &|wire| {
                wire["packages"][0]["modules"][0]["public"] = json!(false)
            }),
        ),
        (
            "a second package",
            changed(&flat, &|wire| {
                let other = package["packages"][0].clone();
                wire["packages"].as_array_mut().unwrap().push(other);
            }),
        ),
        (
            "a package with the profile's source",
            changed(&package, &|wire| {
                wire["root"] = json!("vastitas:compat:2-6");
                wire["packages"][0]["source"] = json!("vastitas:compat:2-6");
            }),
        ),
        (
            "a root with the flat source",
            changed(&package, &|wire| {
                wire["root"] = json!("vastitas:compat:flat")
            }),
        ),
        (
            "a dependency on the profile",
            changed(&package, &|wire| {
                wire["packages"][0]["dependencies"] =
                    json!([{"alias": "stolen", "target": "vastitas:compat:2-6"}])
            }),
        ),
    ];
    for (name, wire) in cases {
        for mode in ["check", "check-entry"] {
            let response = kernel(&wire, mode);
            common::assert_wire_rejected(&response, "E_PROTOCOL");
            let message = response["diagnostics"][0]["message"].as_str().unwrap();
            assert!(
                message.contains("is reserved for the compatibility packages of the kernel"),
                "{name} ({mode}): {message}"
            );
        }
    }
}

#[test]
fn println_writes_only_the_value_and_show_keeps_its_binding() {
    let source = r#"fn twice(x: Int) -> Int { x + x }
fn main() -> Int {
    let println = 21;
    let x = show!(twice(println));
    println!(x);
    let n: Nat = 18446744073709551616;
    println!(n);
    println!(pair(n, n));
    let p = show!(if x == 42 { pair(-123456789012345678901234567890, x) } else { pair(0, 1) });
    println!(p);
    println!(pair_second(p) == x);
    println!(false);
    println!(());
    println!(n - n);
    println!(x);
    x - 43
}"#;
    let expected = || Run {
        status: 255,
        stdout: concat!(
            "42\n18446744073709551616\n(18446744073709551616, 18446744073709551616)\n",
            "(-123456789012345678901234567890, 42)\ntrue\nfalse\n()\n0\n42\n"
        )
        .into(),
        stderr: concat!(
            "twice(println) = 42\n",
            "if x == 42 { pair(-123456789012345678901234567890, x) } else { pair(0, 1) }",
            " = (-123456789012345678901234567890, 42)\n"
        )
        .into(),
    };
    run(source, expected());
    let scratch = Scratch::empty("println package");
    scratch.write_package("app", source, "");
    assert_eq!(scratch.check_build_and_run("app/Vastitas.toml"), expected());
}

#[test]
fn println_is_a_standalone_entry_statement_with_one_displayable_argument() {
    for source in [
        "fn helper() -> Int { println!(1); 0 } fn main() -> Int { helper() }",
        "fn main() -> Int { let x = println!(1); 0 }",
        "fn main() -> Int { println!(println!(1)); 0 }",
        "fn main() -> Int { if true { println!(1); 0 } else { 1 } }",
        "fn main() -> Int { println!(\"hello\"); 0 }",
    ] {
        reject(source, "E_UNSUPPORTED");
    }
    for source in [
        "fn main() -> Int { println!(); 0 }",
        "fn main() -> Int { println!(1,2); 0 }",
        "fn main() -> Int { println!(1) }",
    ] {
        reject(source, "E_PARSE");
    }
    for source in [
        "fn main() -> Int { println!(fn(x: Int) -> Int { x }); 0 }",
        "fn main() -> Int { println!(Affine(QQ, 1)); 0 }",
    ] {
        assert!(reject(source, "E_TYPE").contains("`println!` cannot display"));
    }
}

#[test]
fn kernel_checks_print_statement_and_stream_against_physical_source() {
    let source = "fn main() -> Int { println!(41); let x = show!(42); x }";
    let mut wire = flat_wire(source, common::CURRENT_PROTOCOL);
    assert_eq!(
        function(&mut wire, "main")["observations"],
        json!([
            {"statement":0,"label":null},{"statement":1,"label":"42"}
        ])
    );
    assert_eq!(kernel(&wire, "check")["ok"], true);
    for (i, label) in [(0, json!("41")), (1, json!(null)), (0, json!(false))] {
        let mut changed = wire.clone();
        function(&mut changed, "main")["observations"][i]["label"] = label;
        common::assert_wire_rejected(&kernel(&changed, "check-entry"), "E_PROTOCOL");
    }
    let mut changed = wire.clone();
    changed["root_source"]["text"] = json!(source.replace("println!(41)", "println!(42)"));
    common::assert_wire_rejected(&kernel(&changed, "check-entry"), "E_FUNCTION_SOURCE");
    function(&mut wire, "main")["observations"] = json!([{"statement":1,"label":"42"}]);
    common::assert_wire_rejected(&kernel(&wire, "check-entry"), "E_FUNCTION_SOURCE");
}

#[test]
fn output_labels_are_utf8_data_even_inside_llvm_quotes() {
    run(
        "fn main() -> Int { let x = show!(40 // λ \" \\ %s\n + 2); println!(x); 0 }",
        Run {
            status: 0,
            stdout: "42\n".into(),
            stderr: "40 // λ \" \\ %s + 2 = 42\n".into(),
        },
    );
}

#[test]
fn decimal_pairs_fit_at_the_flow_bit_limit() {
    // 10^1233 has 4096 bits. Doubling it requires 4097 bits.
    let n = format!("1{}", "0".repeat(1233));
    run(
        &format!("fn main() -> Int {{ let x = -{n}; println!(pair(x, x)); 0 }}"),
        Run {
            stdout: format!("(-{n}, -{n})\n"),
            ..exits(0)
        },
    );
    let scratch = Scratch::empty("output bit limit");
    let source = scratch.write(
        FILE,
        &format!("fn main() -> Int {{ println!(2 * {n}); 0 }}"),
    );
    success(&cli().arg("check").arg(&source).output().unwrap());
    let failed = scratch
        .cli()
        .arg("build")
        .arg(source)
        .args(["-o", "program"])
        .output()
        .unwrap();
    let message = expect_code(&failed, "E_LIMIT");
    assert!(message.contains("4096 bits"), "{message}");
    // The rejection names the statement and the length of its result (#1167).
    assert!(message.contains(".vast:1:20: E_LIMIT"), "{message}");
    assert!(
        message.contains("this statement computes an integer of 4097 bits"),
        "{message}"
    );
    assert!(!scratch.0.join("program").exists());
}

#[test]
fn repeated_output_preserves_every_line_and_the_checking_budget() {
    let program = |count| format!("fn main() -> Int {{ {} 0 }}", "println!(1); ".repeat(count));
    for count in [1, 128, 2048] {
        run(
            &program(count),
            Run {
                stdout: "1\n".repeat(count),
                ..exits(0)
            },
        );
    }
    reject(&program(4096), "E_LIMIT");
}
