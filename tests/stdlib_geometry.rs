mod common;
use common::{Run, Scratch, cli, exits, kernel, shows};
use serde_json::{Value, json};

const LIBRARY: &[(&str, &str)] = &[
    ("mod.vast", include_str!("../stdlib/src/geometry/mod.vast")),
    (
        "scheme/mod.vast",
        include_str!("../stdlib/src/geometry/scheme/mod.vast"),
    ),
    (
        "scheme/affine/mod.vast",
        include_str!("../stdlib/src/geometry/scheme/affine/mod.vast"),
    ),
    (
        "smooth/mod.vast",
        include_str!("../stdlib/src/geometry/smooth/mod.vast"),
    ),
    (
        "smooth/affine/mod.vast",
        include_str!("../stdlib/src/geometry/smooth/affine/mod.vast"),
    ),
    (
        "metric/mod.vast",
        include_str!("../stdlib/src/geometry/metric/mod.vast"),
    ),
    (
        "frame/mod.vast",
        include_str!("../stdlib/src/geometry/frame/mod.vast"),
    ),
];
const MANIFEST: &str = include_str!("../stdlib/src/geometry/Vastitas.toml");
/// A copy of the geometry package under another version: a package's identity
/// is its name and version, so a copy with both equal is `E_DUPLICATE` (#1046).
fn other_version() -> String {
    common::checked_replace(MANIFEST, "version = \"0.1.0\"", "version = \"0.2.0\"")
}
/// The `std::differential` package, which the `std` entrypoint re-exports.
const DIFFERENTIAL: &[(&str, &str)] = &[
    (
        "Vastitas.toml",
        include_str!("../stdlib/src/differential/Vastitas.toml"),
    ),
    (
        "mod.vast",
        include_str!("../stdlib/src/differential/mod.vast"),
    ),
];
/// The `std::linalg` package, which the `std` entrypoint re-exports.
const LINALG: &[(&str, &str)] = &[
    (
        "Vastitas.toml",
        include_str!("../stdlib/src/linalg/Vastitas.toml"),
    ),
    ("mod.vast", include_str!("../stdlib/src/linalg/mod.vast")),
    (
        "spectral/mod.vast",
        include_str!("../stdlib/src/linalg/spectral/mod.vast"),
    ),
];
const DEMO: &str = include_str!("../examples/packages/stdlib/stdlib-geometry/main.vast");

fn fixture(source: &str, rewrite: impl Fn(&str) -> String) -> Scratch {
    common::prepare_stdlib_package();
    let s = Scratch::empty("stdlib geometry");
    s.write("geo/Vastitas.toml", &rewrite(MANIFEST));
    for (name, source) in LIBRARY {
        s.write(&format!("geo/{name}"), &rewrite(source));
    }
    s.copy_sources(
        &common::root().join("stdlib/target/package"),
        "standard",
        &[],
    );
    for (name, source) in DIFFERENTIAL {
        let source = source.replace("\"../geometry\"", "\"../geo\"");
        s.write(&format!("differential/{name}"), &rewrite(&source));
    }
    for (name, source) in LINALG {
        let source = source.replace("\"../geometry\"", "\"../geo\"");
        s.write(&format!("linalg/{name}"), &rewrite(&source));
    }
    s.copy_sources(&common::root().join("stdlib/src/category"), "category", &[]);
    s.write("standard/Vastitas.toml", "[package]\nedition = \"2026\"\nname='vastitas_std'\nversion='0.1.0'\nroot='lib.vast'\n[dependencies]\ngeometry_library={path='../geo'}\ndifferential_library={path='../differential'}\nlinalg_library={path='../linalg'}\ncategory_library={path='../category'}\n");
    s.write("app/Vastitas.toml", "[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nstd={path='../standard'}\ngeo={path='../geo'}\nsame={path='../geo'}\n");
    s.write("app/main.vast", source);
    s
}

fn check(s: &Scratch) -> std::process::Output {
    s.check_manifest("app/Vastitas.toml")
}

fn reject(source: &str, code: &str) {
    let result = check(&fixture(source, str::to_owned));
    assert!(!result.status.success(), "accepted {source}");
    common::expect_code(&result, code);
}

/// The program checks, builds and exits with 42, writing nothing.
fn native(s: &Scratch) {
    native_result(s, exits(42));
}

fn native_result(s: &Scratch, expected: Run) {
    assert_eq!(s.check_build_and_run("app/Vastitas.toml"), expected);
}

#[test]
fn pointed_and_smooth_workflows_migrate_without_erasing_abstract_annotations() {
    native_result(
        &fixture(
            include_str!("../examples/packages/stdlib/stdlib-geometry/pointed/main.vast"),
            str::to_owned,
        ),
        shows(&["scheme::dim(Y) = 3"]),
    );
    native_result(
        &fixture(
            include_str!("../examples/packages/stdlib/stdlib-geometry/smooth/main.vast"),
            str::to_owned,
        ),
        shows(&["smooth::dim(X) = 2"]),
    );
}

#[test]
fn unchanged_legacy_examples_use_the_declared_stdlib_profile() {
    native_result(
        &fixture(
            include_str!("../examples/book/geometry/pointed.vast"),
            str::to_owned,
        ),
        exits(0),
    );
    native_result(
        &fixture(
            include_str!("../examples/book/geometry/smooth.vast"),
            str::to_owned,
        ),
        exits(0),
    );
}

#[test]
fn legacy_and_declared_types_share_endpoints_packages_and_primitives() {
    native(&fixture(
        r#"
fn act(X: Scheme, S: Scheme, f: geo::Morphism<X, X>, p: Point<X, S>) -> geo::Point<X, S> {
    apply(f, p)
}
fn main() -> Int {
    let X: Scheme = geo::scheme::Affine(42);
    let S = Base(QQ);
    let p = act(X, S, id(X), geo::scheme::origin(X));
    let boxed: geo::Pointed<geo::scheme::Scheme, geo::scheme::QQ> = pack { scheme: X, point: p };
    unpack boxed as { witness: Y, fields: [q] };
    let again: Pointed<Scheme, QQ> = pack geo::Pointed<geo::scheme::Scheme, geo::scheme::QQ> { witness: Y, fields: [apply(geo::scheme::id(Y), q)] };
    unpack again as { scheme: Z, point: z };
    int(geo::scheme::dim(Z))
}
"#,
        str::to_owned,
    ));
}

#[test]
fn legacy_profile_paths_can_be_coherently_renamed() {
    native_result(
        &fixture(
            include_str!("../examples/book/geometry/pointed.vast"),
            |text| {
                text.replace("Scheme", "Space")
                    .replace("QQ", "Rational")
                    .replace("Point", "Position")
                    .replace("Morphism", "Arrow")
            },
        ),
        exits(0),
    );
}

#[test]
fn legacy_geometry_inside_independent_lambdas_is_checked() {
    native(&fixture(
        r#"
fn run(f: Fn<Nat, Int>, n: Nat) -> Int { f(n) }
fn main() -> Int {
    run(fn(n: Nat) -> Int { let X: Scheme = Affine(QQ, n); int(dim(X)) }, 42)
}
"#,
        str::to_owned,
    ));
    reject(
        "fn main() -> Int { let X = Affine(QQ, 2); let f = fn(n: Int) -> Int { let p: Point<X, Base(QQ)> = origin(X); n }; 0 }",
        "E_CAPTURE",
    );
    reject(
        "fn unused(f: Fn<Int, Int>) -> Int { let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p = apply(id(X), origin(Y)); f(0) } fn main() -> Int { 0 }",
        "E_ENDPOINT",
    );
}

#[test]
fn legacy_alias_branches_and_anonymous_outer_endpoints_survive_library_lowering() {
    native(&fixture(
        r#"
fn main() -> Int {
    let X = Affine(QQ, 42);
    let Y = X;
    let Z = if false { X } else { Y };
    let p: Point<Z, Base(QQ)> = apply(compose(id(X), id(Y)), origin(X));
    let anonymous = origin(Affine(QQ, 2));
    let kept = { anonymous };
    let boxed = pack { scheme: Z, point: p };
    unpack boxed as { scheme: W, point: q };
    int(dim(W))
}
"#,
        str::to_owned,
    ));
}

#[test]
fn legacy_endpoint_base_and_scope_failures_preserve_existing_output() {
    let cases = [
        (
            "let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p = apply(id(X), origin(Y));",
            "E_ENDPOINT",
        ),
        (
            "let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let f = compose(id(X), id(Y));",
            "E_ENDPOINT",
        ),
        (
            "let X = Affine(QQ, 2); let p: Point<X, Base(CInfReal)> = origin(X);",
            "E_BASE",
        ),
        (
            "let X = Affine(QQ, 2); let p: Point<X, QQ> = origin(X);",
            "E_TYPE",
        ),
        (
            "let X = Affine(QQ, 2); let S = Affine(QQ, 0); let p: Point<X, S> = origin(X);",
            "E_TYPE",
        ),
        (
            "let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let p = pack { scheme: X, point: origin(Y) };",
            "E_ENDPOINT",
        ),
        ("let p = { let X = Affine(QQ, 2); origin(X) };", "E_ESCAPE"),
        ("let f = { let X = Affine(QQ, 2); id(X) };", "E_ESCAPE"),
        (
            "let p = { let X = Affine(QQ, 2); let a = pack { scheme: X, point: origin(X) }; unpack a as { scheme: Y, point: q }; q };",
            "E_ESCAPE",
        ),
        (
            "let X = Affine(QQ, 2); let a: Pointed<CInfScheme, CInfReal> = pack { scheme: X, point: origin(X) };",
            "E_TYPE",
        ),
        (
            "let X = Affine(QQ, 2); let Y = same_object(X); let p: Point<Y, Base(QQ)> = origin(X);",
            "E_TYPE",
        ),
        (
            "let X = Affine(QQ, 2); let a = pack { scheme: X, point: origin(X) }; unpack a as { scheme: Y, point: p }; unpack a as { scheme: Z, point: q }; let bad: Point<Y, Base(QQ)> = q;",
            "E_TYPE",
        ),
        (
            "let X = Affine(QQ, 2); let Y = Affine(QQ, 2); let Z = if true { X } else { Y }; let p: Point<Z, Base(QQ)> = origin(X);",
            "E_TYPE",
        ),
    ];
    for (body, code) in cases {
        let s = fixture(
            &format!("fn same_object(X: Scheme) -> Scheme {{ X }} fn main() -> Int {{ {body} 0 }}"),
            str::to_owned,
        );
        s.write("program", "preserve this output");
        for mode in ["check", "build"] {
            let mut command = cli();
            command
                .current_dir(&s.0)
                .args([mode, "--manifest-path", "app/Vastitas.toml"]);
            if mode == "build" {
                command.args(["-o", "program"]);
            }
            let output = command.output().unwrap();
            assert!(!output.status.success(), "accepted {body}");
            let error = String::from_utf8_lossy(&output.stderr);
            assert!(error.contains(&format!(": {code}: ")), "{error}");
            assert_eq!(
                std::fs::read(s.0.join("program")).unwrap(),
                b"preserve this output"
            );
        }
    }
}

#[test]
fn missing_or_ambiguous_profiles_do_not_supply_legacy_meaning() {
    let source = "fn main() -> Int { let X = Affine(QQ, 42); int(dim(X)) }";
    let s = fixture(source, str::to_owned);
    s.write(
        "geo/Vastitas.toml",
        MANIFEST.split("[geometry_compat]").next().unwrap(),
    );
    assert!(!check(&s).status.success());
    s.write(
        "app/main.vast",
        "fn main() -> Int { let X = geo::scheme::Affine(42); int(geo::scheme::dim(X)) }",
    );
    native(&s);
    s.write("geo/Vastitas.toml", MANIFEST);
    s.write("other/Vastitas.toml", &other_version());
    for (name, source) in LIBRARY {
        s.write(&format!("other/{name}"), source);
    }
    let manifest = std::fs::read_to_string(s.0.join("app/Vastitas.toml")).unwrap()
        + "other={path='../other'}\n";
    s.write("app/Vastitas.toml", &manifest);
    native(&s); // two independent libraries work through explicit names
    s.write("app/main.vast", source);
    let output = check(&s);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("exactly one"));
}

#[test]
fn ordinary_and_smooth_stdlib_packages_preserve_points_and_run() {
    native_result(&fixture(DEMO, str::to_owned), demo());
    native_result(
        &fixture(
            &DEMO.replace("scheme::apply", "same::scheme::apply"),
            str::to_owned,
        ),
        demo(),
    );
}

/// What `DEMO` writes: the sum of the dimensions of its two objects.
fn demo() -> Run {
    shows(&["std::arithmetic::generic::add(int(scheme::dim(X)), int(smooth::dim(Y))) = 42"])
}

#[test]
fn coherent_renaming_retains_contracts_without_privileged_geometry_names() {
    let rename = |text: &str| {
        text.replace("Scheme", "Space")
            .replace("QQ", "Rational")
            .replace("CInfReal", "SmoothScalar")
            .replace("Point", "Position")
            .replace("Morphism", "Arrow")
    };
    native_result(&fixture(&rename(DEMO), rename), demo());
}

/// The primary message of a rejected check, after its location and code.
fn endpoint_message(source: &str, rewrite: impl Fn(&str) -> String) -> String {
    let stderr = common::expect_code(&check(&fixture(source, rewrite)), "E_ENDPOINT");
    let (_, message) = stderr
        .lines()
        .next()
        .unwrap()
        .split_once(": E_ENDPOINT: ")
        .unwrap();
    message.to_owned()
}

#[test]
fn library_primitives_explain_rejections_through_their_actual_binding() {
    let crossed = |callee: &str| {
        format!(
            "fn main() -> Int {{ let X = geo::scheme::Affine(3); let Y = geo::scheme::Affine(3); let p = {callee}(geo::scheme::id(Y), geo::scheme::origin(X)); 0 }}"
        )
    };
    let expected = |name: &str| {
        format!(
            "{name} requires a point with target Y (the map's source), but the supplied point has target X"
        )
    };
    for callee in [
        "apply",
        "geo::apply",
        "geo::scheme::apply",
        "same::scheme::apply",
    ] {
        assert_eq!(
            endpoint_message(&crossed(callee), str::to_owned),
            expected("apply")
        );
    }
    // A renamed declaration is explained by its own binding, also when the
    // legacy profile selects it for `apply(...)`.
    let renamed = |text: &str| {
        text.replace("primitive apply = apply(", "primitive follow = apply(")
            .replace("super::apply;", "super::follow;")
            .replace("\"self::apply\"", "\"self::follow\"")
    };
    for callee in ["apply", "geo::scheme::follow"] {
        assert_eq!(
            endpoint_message(&crossed(callee), renamed),
            expected("follow")
        );
    }
    // Family failures use the library's own family names.
    let respelled_families = |text: &str| {
        text.replace("Point", "Position")
            .replace("Morphism", "Arrow")
    };
    assert_eq!(
        endpoint_message(
            "fn main() -> Int { let X = Affine(QQ, 2); let p = apply(origin(X), origin(X)); 0 }",
            respelled_families
        ),
        "apply requires a map of family Arrow, but the supplied map has family Position"
    );
    assert_eq!(
        endpoint_message(
            "fn main() -> Int { let X = geo::scheme::Affine(2); if geo::scheme::affine::same(geo::scheme::id(X), geo::scheme::id(X)) { 1 } else { 0 } }",
            str::to_owned
        ),
        "same requires a first map of family Over, but the supplied first map has family Morphism"
    );
    // A coefficient failure is named as such, under any coherent spelling.
    let source =
        "fn main() -> Int { let X = geo::scheme::Affine(2); let d = geo::smooth::dim(X); 0 }";
    assert_eq!(
        endpoint_message(source, str::to_owned),
        "dim requires an object with coefficient marker CInfReal, but the supplied object X has coefficient marker QQ"
    );
    let respelled = |text: &str| {
        text.replace("Scheme", "Space")
            .replace("CInfReal", "SmoothScalar")
            .replace("QQ", "Rational")
    };
    assert_eq!(
        endpoint_message(&respelled(source), respelled),
        "dim requires an object with coefficient marker SmoothScalar, but the supplied object X has coefficient marker Rational"
    );
}

#[test]
fn domains_coefficients_and_base_objects_are_separate() {
    reject(
        "fn main() -> Int { let X: Object<geo::scheme::Scheme, geo::scheme::QQ> = geo::smooth::Affine(2); 0 }",
        "E_TYPE",
    );
    reject(
        "fn main() -> Int { let X = geo::scheme::Affine(2); let p: geo::Point<X, geo::scheme::QQ> = geo::scheme::origin(X); 0 }",
        "E_TYPE",
    );
    reject(
        "fn main() -> Int { let X = geo::scheme::Affine(2); let Y = geo::smooth::Affine(2); let p: geo::Point<X, Y> = geo::scheme::origin(X); 0 }",
        "E_TYPE",
    );
    reject(
        "fn main() -> Int { let X = geo::scheme::Affine(2); let d = geo::smooth::dim(X); 0 }",
        "E_ENDPOINT",
    );
}

#[test]
fn generated_objects_and_opened_witnesses_do_not_collapse() {
    reject(
        "fn main() -> Int { let X = geo::scheme::Affine(2); let Y = geo::scheme::Affine(2); let p = geo::scheme::origin(X); let q: geo::Point<Y, geo::scheme::BaseQQ> = p; 0 }",
        "E_TYPE",
    );
    reject(
        "fn main() -> Int { let a = geo::scheme::pointed(2); let b = geo::scheme::pointed(2); unpack a as { witness: X, fields: [p] }; unpack b as { witness: Y, fields: [q] }; let wrong: geo::Point<Y, geo::scheme::BaseQQ> = p; 0 }",
        "E_TYPE",
    );
}

fn opened_object_source(
    module: &str,
    domain: &str,
    marker: &str,
    base: &str,
    body: &str,
) -> String {
    format!(
        "use std::geometry::{module} as g;\n\
         fn open(packed: g::Pointed<g::{domain}, g::{marker}>) -> Object<g::{domain}, g::{marker}> {{\n\
         unpack packed as {{ witness: Y, fields: [p] }}; Y\n\
         }}\nfn main() -> Int {{ {body} }}"
    )
    .replace("DOMAIN", domain)
    .replace("MARKER", marker)
    .replace("BASE", base)
}

#[test]
fn opened_objects_survive_blocks_in_both_geometry_modules() {
    for (module, domain, marker, base) in [
        ("scheme", "Scheme", "QQ", "BaseQQ"),
        ("smooth", "CInfScheme", "CInfReal", "BaseSmooth"),
    ] {
        let source = opened_object_source(
            module,
            domain,
            marker,
            base,
            r#"
    let packed = g::pointed(41);
    let Z = { unpack packed as { witness: Y, fields: [p] }; Y };
    let Alias = Z;
    let q: g::Point<Alias, g::BASE> = g::apply(g::id(Z), g::origin(Z));
    let repacked = {
        unpack packed as { witness: W, fields: [r] };
        pack g::Pointed<g::DOMAIN, g::MARKER> { witness: W, fields: [g::apply(g::id(W), r)] }
    };
    unpack repacked as { witness: R, fields: [s] };
    let RAlias = R;
    let kept: g::Point<RAlias, g::BASE> = s;
    let A = open(g::pointed(0));
    let B = open(g::pointed(1));
    int(g::dim(Z) + g::dim(R) + g::dim(A) + g::dim(B))
"#,
        );
        let s = fixture(&source, str::to_owned);
        native_result(&s, exits(83));
        let wire = captured_wire(&s);
        for mode in ["check", "check-entry"] {
            let response = kernel(&wire, mode);
            assert_eq!(response["ok"], true, "{response}");
        }
    }
}

#[test]
fn opened_objects_do_not_export_dependent_fields_or_merge_identities() {
    let cases = [
        (
            "let escaped = { unpack packed as { witness: Y, fields: [p] }; p };",
            "E_ESCAPE",
        ),
        (
            "let escaped = { unpack packed as { witness: Y, fields: [p] }; g::id(Y) };",
            "E_ESCAPE",
        ),
        (
            "let Z = { unpack packed as { witness: Y, fields: [p] }; Y }; let W = { unpack packed as { witness: X, fields: [q] }; X }; let wrong: g::Point<W, g::BASE> = g::origin(Z);",
            "E_TYPE",
        ),
        (
            "let A = open(packed); let B = open(packed); let wrong: g::Point<B, g::BASE> = g::origin(A);",
            "E_TYPE",
        ),
        (
            "let Z = { unpack packed as { witness: Y, fields: [p] }; Y }; let X = g::Affine(2); let wrong: g::Point<X, g::BASE> = g::origin(Z);",
            "E_TYPE",
        ),
        (
            "let Z = { unpack packed as { witness: Y, fields: [p] }; Y }; unpack packed as { witness: W, fields: [q] }; let wrong = pack g::Pointed<g::DOMAIN, g::MARKER> { witness: Z, fields: [q] };",
            "E_ENDPOINT",
        ),
    ];
    for (module, domain, marker, base) in [
        ("scheme", "Scheme", "QQ", "BaseQQ"),
        ("smooth", "CInfScheme", "CInfReal", "BaseSmooth"),
    ] {
        for (body, code) in cases {
            let source = opened_object_source(
                module,
                domain,
                marker,
                base,
                &format!("let packed = g::pointed(2); {body} 0"),
            );
            let s = fixture(&source, str::to_owned);
            s.write("program", "preserve this output");
            for mode in ["check", "build"] {
                let mut command = cli();
                command
                    .current_dir(&s.0)
                    .args([mode, "--manifest-path", "app/Vastitas.toml"]);
                if mode == "build" {
                    command.args(["-o", "program"]);
                }
                let output = command.output().unwrap();
                assert!(!output.status.success(), "accepted {source}");
                common::expect_code(&output, code);
                assert_eq!(
                    std::fs::read(s.0.join("program")).unwrap(),
                    b"preserve this output"
                );
            }
            let wire = captured_wire(&s);
            for mode in ["check", "check-entry"] {
                let response = kernel(&wire, mode);
                common::assert_wire_rejected(&response, code);
            }
        }
    }
}

#[test]
fn legacy_opened_objects_remain_first_class() {
    for (domain, marker) in [("Scheme", "QQ"), ("CInfScheme", "CInfReal")] {
        let source = format!(
            r#"
fn make(n: Nat) -> Pointed<{domain}, {marker}> {{
    let X = Affine({marker}, n);
    pack {{ scheme: X, point: origin(X) }}
}}
fn open(packed: Pointed<{domain}, {marker}>) -> {domain} {{
    unpack packed as {{ scheme: Y, point: p }}; Y
}}
fn main() -> Int {{
    let packed = make(41);
    let Z = {{ unpack packed as {{ scheme: Y, point: p }}; Y }};
    let Alias = Z;
    let q: Point<Alias, Base({marker})> = apply(id(Z), origin(Z));
    let A = open(make(1));
    int(dim(Z) + dim(A))
}}
"#
        );
        // Both the flat unit with the legacy geometry and the explicit stdlib
        // adapter.
        common::native(&source, &[], exits(42), "opened-object.vast");
        native(&fixture(&source, str::to_owned));
        let mismatched = source.replace("let A = open(make(1));", &format!(
            "let A = open(packed); let B = open(packed); let bad: Point<B, Base({marker})> = origin(A);"
        ));
        common::reject(&mismatched, "E_TYPE", "opened-object.vast");
        reject(&mismatched, "E_TYPE");
    }
}

#[test]
fn presented_affine_geometry_is_usable_from_the_library() {
    // An application declares morphisms over the library's presented objects:
    // two D-valued points of the line differ, yet agree on the closed point.
    let source = r#"
use geo::scheme::affine as affine;
use geo::scheme::affine::Over;
use geo::scheme::affine::SpecQQ;
use geo::scheme::affine::Line;
use geo::scheme::affine::DualNumbers;
indexed morphism p: Over<DualNumbers, Line, SpecQQ> = pullback(t -> e);
indexed morphism q: Over<DualNumbers, Line, SpecQQ> = pullback(t -> 0);
indexed morphism closed: Over<SpecQQ, DualNumbers, SpecQQ> = pullback(e -> 0);
fn main() -> Int {
    if affine::same(p(), q()) {
        1
    } else if affine::same(affine::compose(p(), closed()), affine::compose(q(), closed())) {
        42
    } else {
        2
    }
}
"#;
    assert_eq!(
        fixture(source, str::to_owned).check_build_and_run("app/Vastitas.toml"),
        common::exits(42)
    );
    // The library's objects keep their identity: a copy of `Line` is not `Line`.
    reject(
        &source.replace(
            "indexed morphism q: Over<DualNumbers, Line, SpecQQ> = pullback(t -> 0);",
            "indexed affine Copy(geo::scheme::affine::AffineQQ) = spec[t] over SpecQQ;\nindexed morphism q: Over<DualNumbers, Copy, SpecQQ> = pullback(t -> 0);",
        ),
        "E_ENDPOINT",
    );
    // Neither the Stage 1 `Scheme` base nor a `CInfScheme` object is a
    // presented affine object, so neither can index `Over`.
    for object in ["geo::scheme::BaseQQ", "geo::smooth::BaseSmooth"] {
        reject(
            &format!(
                "fn probe(arrow: geo::scheme::affine::Over<geo::scheme::affine::Line, {object}, geo::scheme::affine::SpecQQ>) -> Int {{ 0 }}\nfn main() -> Int {{ 42 }}"
            ),
            "E_TYPE",
        );
    }
}

#[test]
fn copying_the_library_package_does_not_copy_its_nominal_identity() {
    let s = fixture(
        "fn main() -> Int { let X: Object<geo::scheme::Scheme, geo::scheme::QQ> = other::scheme::Affine(2); 0 }",
        str::to_owned,
    );
    s.write("other/Vastitas.toml", &other_version());
    for (name, source) in LIBRARY {
        s.write(&format!("other/{name}"), source);
    }
    let path = s.0.join("app/Vastitas.toml");
    let manifest = std::fs::read_to_string(&path).unwrap() + "other={path='../other'}\n";
    s.write("app/Vastitas.toml", &manifest);
    let result = check(&s);
    assert!(!result.status.success());
    common::expect_code(&result, "E_TYPE");
}

#[test]
fn geometry_and_arithmetic_share_one_checked_closure() {
    let s = fixture(
        "fn main() -> Int { let X = geo::scheme::Affine(20); arithmetic::arithmetic::generic::add(int(geo::scheme::dim(X)), 22) }",
        str::to_owned,
    );
    let path = s.0.join("app/Vastitas.toml");
    let manifest = std::fs::read_to_string(path).unwrap() + "arithmetic={path='../standard'}\n";
    s.write("app/Vastitas.toml", &manifest);
    native(&s);
}

#[test]
fn dependent_morphism_calls_retain_the_point_test_object_through_repacking() {
    let source = r#"
fn act(X: Object<geo::scheme::Scheme, geo::scheme::QQ>, Y: Object<geo::scheme::Scheme, geo::scheme::QQ>, S: Object<geo::scheme::Scheme, geo::scheme::QQ>, f: geo::Morphism<X, Y>, p: geo::Point<X, S>) -> geo::Point<Y, S> {
    geo::apply(f, p)
}
fn main() -> Int {
    let X = geo::scheme::Affine(42);
    let S = geo::scheme::base();
    let p = act(X, X, S, geo::scheme::id(X), geo::scheme::origin(X));
    let packed = pack geo::Pointed<geo::scheme::Scheme, geo::scheme::QQ> { witness: X, fields: [p] };
    unpack packed as { witness: Y, fields: [q] };
    int(geo::scheme::dim(Y))
}
"#;
    native(&fixture(source, str::to_owned));
}

#[test]
fn classification_does_not_manufacture_missing_implementation_capabilities() {
    for capabilities in ["origin", "dim", ""] {
        let result = check(&fixture("fn main() -> Int { 42 }", |source| {
            source.replace(
                "capabilities(origin, dim)",
                &format!("capabilities({capabilities})"),
            )
        }));
        assert!(
            !result.status.success(),
            "accepted incomplete implementation: {capabilities}"
        );
        common::expect_code(&result, "E_TYPE");
    }
}

#[test]
fn public_reexports_retain_family_and_arithmetic_function_identity() {
    let s = fixture(
        r#"
use std::geometry::scheme as scheme;
use std::geometry::smooth as smooth;
fn main() -> Int {
    let X = scheme::Affine(20);
    let p: geo::Point<X, scheme::BaseQQ> = scheme::origin(X);
    let q: smooth::Point<X, scheme::BaseQQ> = same::scheme::apply(scheme::id(X), p);
    let sum = if true { std::arithmetic::integers::int_add } else { arithmetic::arithmetic::integers::int_add };
    sum(int(scheme::dim(X)), 22)
}
"#,
        str::to_owned,
    );
    let manifest = std::fs::read_to_string(s.0.join("app/Vastitas.toml")).unwrap()
        + "arithmetic={path='../standard'}\n";
    s.write("app/Vastitas.toml", &manifest);
    native(&s);
}

#[test]
fn private_support_and_future_geometry_namespaces_are_not_public() {
    reject(
        "pub use geo::Objects as Exposed; fn main() -> Int { 0 }",
        "E_VISIBILITY",
    );
    for module in ["complex", "symplectic", "variety", "kahler"] {
        reject(
            &format!("use std::geometry::{module} as future; fn main() -> Int {{ 0 }}"),
            "E_NAME",
        );
    }
    reject(
        "fn std::arithmetic::generic::add(x: Int, y: Int) -> Int { 0 } fn main() -> Int { 0 }",
        "E_OWNER",
    );
}

#[test]
fn original_arithmetic_entrypoint_still_accepts_legacy_geometry() {
    let s = Scratch::empty("legacy std geometry");
    s.write("app/Vastitas.toml", &format!("[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nstd={{path='{}'}}\n", common::root().join("stdlib").display()));
    s.write("app/main.vast", "fn main() -> Int { let X = Affine(QQ, 20); std::arithmetic::generic::add(int(dim(X)), 22) }");
    native(&s);
}

fn captured_wire(s: &Scratch) -> Value {
    // The library declares Stage 2 presented affine geometry, so its
    // closure uses the current schema epoch (#533).
    s.captured("app/Vastitas.toml", common::CURRENT_PROTOCOL)
}

#[test]
fn kernel_reconstructs_module_visibility_and_geometry_contracts_from_wire() {
    let s = fixture(DEMO, str::to_owned);
    let original = captured_wire(&s);
    assert_eq!(kernel(&original, "check")["ok"], true);
    assert_eq!(kernel(&original, "check-entry")["ok"], true);
    let geo = original["packages"]
        .as_array()
        .unwrap()
        .iter()
        .position(|p| p["name"] == "vastitas_geometry")
        .unwrap();
    let scheme = original["packages"][geo]["modules"]
        .as_array()
        .unwrap()
        .iter()
        .position(|m| m["path"] == json!(["scheme"]))
        .unwrap();
    for (mutation, code) in [
        ("private module", "E_VISIBILITY"),
        ("wrong base", "E_TYPE"),
        ("forged owner", "E_PROTOCOL"),
        ("missing capability", "E_TYPE"),
    ] {
        let mut raw = original.clone();
        let module = &mut raw["packages"][geo]["modules"][scheme];
        match mutation {
            "private module" => module["public"] = json!(false),
            "wrong base" => {
                let origin = module["indexed_declarations"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .find(|d| d["name"] == "origin")
                    .unwrap();
                origin["binding"]["base_object"]["path"] =
                    json!(["package", "smooth", "BaseSmooth"]);
            }
            "forged owner" => module["indexed_declarations"][0]["owner"] = json!("stdlib"),
            _ => {
                let implementation = module["indexed_declarations"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .find(|d| d["name"] == "GridQQ")
                    .unwrap();
                implementation["capabilities"] = json!([]);
            }
        }
        for mode in ["check", "check-entry"] {
            common::assert_wire_rejected(&kernel(&raw, mode), code);
        }
    }
}

/// The compiler locates each role using its TOML value in the declaring
/// manifest. The checker names only the package label and role (#704, #730).
#[test]
fn an_invalid_export_names_its_package_its_manifest_and_the_entry() {
    for (key, before, after, code, reason) in [
        (
            "scheme.origin",
            "origin = \"self::scheme::origin\"",
            "origin = \"self::scheme::dim\"",
            "E_TYPE",
            " does not match its declared finite contracts: `scheme.origin` names `vastitas_geometry::scheme::dim`, which does not fit that entry",
        ),
        (
            "scheme.base_object",
            "base_object = \"self::scheme::BaseQQ\"",
            "base_object = \"self::smooth::BaseSmooth\"",
            "E_TYPE",
            " does not match its declared finite contracts: `scheme.base_object` names `vastitas_geometry::smooth::BaseSmooth`, which does not fit that entry",
        ),
        (
            "smooth.marker",
            "marker = \"self::smooth::CInfReal\"",
            "marker = \"self::scheme::QQ\"",
            "E_TYPE",
            " does not match its declared finite contracts: `scheme.marker` and `smooth.marker` name one marker, `vastitas_geometry::scheme::QQ`",
        ),
        (
            "point",
            "point = \"self::Point\"",
            "point = \"self::Morphism\"",
            "E_TYPE",
            " does not match its declared finite contracts: `point` names `vastitas_geometry::Morphism`, which does not fit that entry",
        ),
        (
            "smooth.identity",
            "identity = \"self::smooth::id\"",
            "identity = \"self::smooth::Missing\"",
            "E_NAME",
            ", entry `smooth.identity`: undefined name 'Missing' in this module",
        ),
        (
            "apply",
            "apply = \"self::apply\"",
            "apply = \"self::scheme\"",
            "E_TYPE",
            ", entry `apply`: expected an indexed declaration",
        ),
        (
            "scheme.dimension",
            "dimension = \"self::scheme::dim\"",
            "dimension = \"self::scheme::Missing\"",
            "E_NAME",
            ", entry `scheme.dimension`: undefined name 'Missing' in this module",
        ),
    ] {
        let manifest = common::checked_replace(MANIFEST, before, after);
        let s = fixture("fn main() -> Int { 42 }", str::to_owned);
        s.write("geo/Vastitas.toml", &manifest);
        let error = common::expect_code(&check(&s), code);
        let line = MANIFEST.split_once(before).unwrap().0.lines().count() + 1;
        let column = after.find('"').unwrap() + 1;
        let response = kernel(captured_wire(&s), "check");
        common::assert_wire_rejected(&response, code);
        assert_eq!(
            response["diagnostics"][0]["geometry_entry"],
            json!({"source": "vastitas_geometry@0.1.0/Vastitas.toml", "key": key})
        );
        let root = s.0.canonicalize().unwrap();
        let expected = format!(
            "{}:{line}:{column}: {code}: the geometry compatibility export of package `vastitas_geometry` (vastitas_geometry@0.1.0/Vastitas.toml){reason}\n",
            root.join("geo/Vastitas.toml").display(),
        );
        assert_eq!(error, expected, "{after}");
    }
}

#[test]
fn geometry_export_positions_follow_toml_values_not_path_text() {
    let s = fixture("fn main() -> Int { 42 }", str::to_owned);
    let manifest = common::checked_replace(
        MANIFEST,
        "origin = \"self::scheme::origin\"",
        "# λ and a decoy: origin = \"self::scheme::Missing\"\n  'origin'  =  \"self::scheme::\\u004dissing\"",
    ).replace('\n', "\r\n");
    s.write("geo/Vastitas.toml", &manifest);
    let error = common::expect_code(&check(&s), "E_NAME");
    let line = manifest
        .lines()
        .position(|l| l.contains("'origin'"))
        .unwrap()
        + 1;
    assert!(
        error.contains(&format!("geo/Vastitas.toml:{line}:16: E_NAME")),
        "{error}"
    );
    assert!(error.contains("scheme.origin"), "{error}");
}

#[test]
fn raw_compatibility_roles_and_misplaced_exports_are_rejected() {
    let s = fixture(
        include_str!("../examples/book/geometry/pointed.vast"),
        str::to_owned,
    );
    let original = captured_wire(&s);
    assert_eq!(kernel(&original, "check")["ok"], true);
    let geo = original["packages"]
        .as_array()
        .unwrap()
        .iter()
        .position(|p| p["name"] == "vastitas_geometry")
        .unwrap();
    for (mutation, code) in [
        ("missing profile", "E_TYPE"),
        ("wrong base", "E_TYPE"),
        ("wrong origin", "E_TYPE"),
        ("same marker", "E_TYPE"),
        ("wrong point", "E_TYPE"),
        ("unknown field", "E_PROTOCOL"),
        ("dimension spelling", "E_PROTOCOL"),
        ("null profile", "E_PROTOCOL"),
    ] {
        let mut raw = original.clone();
        let package = &mut raw["packages"][geo];
        match mutation {
            "missing profile" => {
                package.as_object_mut().unwrap().remove("geometry_compat");
            }
            "wrong base" => {
                package["geometry_compat"]["scheme"]["base_object"] =
                    json!("self::smooth::BaseSmooth")
            }
            "wrong origin" => {
                package["geometry_compat"]["scheme"]["origin"] = json!("self::scheme::dim")
            }
            "same marker" => {
                package["geometry_compat"]["smooth"]["marker"] = json!("self::scheme::QQ")
            }
            "wrong point" => package["geometry_compat"]["point"] = json!("self::Morphism"),
            "unknown field" => package["geometry_compat"]["trusted"] = json!(true),
            // The wire spells the slot of `dim(…)` `dim`; the manifest's key
            // `dimension` is no wire field.
            "dimension spelling" => {
                let setting = package["geometry_compat"]["scheme"]
                    .as_object_mut()
                    .unwrap();
                let slot = setting.remove("dim").expect("the wire slot `dim`");
                setting.insert("dimension".into(), slot);
            }
            _ => package["geometry_compat"] = Value::Null,
        }
        for mode in ["check", "check-entry"] {
            common::assert_wire_rejected(&kernel(&raw, mode), code);
        }
    }
    // An export belongs to a package, not to the envelope.
    let mut flat = common::request("fn main() -> Int { 42 }", "flat.vast");
    flat["geometry_compat"] = original["packages"][geo]["geometry_compat"].clone();
    common::assert_wire_rejected(&kernel(&flat, "check-entry"), "E_PROTOCOL");
}
