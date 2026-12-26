//! Compiled reverse Core (#623). After acceptance, the kernel compiles every
//! reverse site — a pullback in either mode, a differential, or the reverse
//! pass of a tape that `linearize` builds — into Core: forward Core at the
//! site, and one generated backward function per site, placed first in the
//! module. A declared map is pulled back by its Jacobian table; a map value
//! whose structure the compilation does not open (a function parameter, a
//! composite, a branch) by the runtime reverse pass with saved forward values.
//! These tests pin that shape for the Stage 3 acceptance program, check that
//! the wire cannot name the compiler's declarations, and run the corpus
//! packages where a branch chooses the map, where a tape is bound by `let`,
//! returned or passed to a function, and where a site has several steps that
//! the compilation does not open. `tests/emit_golden.rs` pins the same programs
//! byte for byte; `tests/smooth_differential.rs` runs the acceptance program
//! with its mutations.
mod common;
use common::{
    Run, Scratch, assert_wire_rejected, captured_wire, checked_replace, exits,
    generated_reverse_functions, kernel, lean_definitions, lean_function_id, lean_shared_literal,
    regenerate_fixture, root,
};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::Path;

const ACCEPTANCE: &str = "examples/packages/geometry/smooth-differential/Vastitas.toml";
const BRANCH_MANIFEST: &str = include_str!("emit_corpus/reverse-branch/Vastitas.toml");
const BRANCH_MAIN: &str = include_str!("emit_corpus/reverse-branch/main.vast");
const TAPE_MANIFEST: &str = include_str!("emit_corpus/reverse-tape/Vastitas.toml");
const TAPE_MAIN: &str = include_str!("emit_corpus/reverse-tape/main.vast");
const DOMAIN_MANIFEST: &str = include_str!("emit_corpus/reverse-domain/Vastitas.toml");
const DOMAIN_MAIN: &str = include_str!("emit_corpus/reverse-domain/main.vast");
const OPAQUE_MANIFEST: &str = include_str!("emit_corpus/reverse-opaque/Vastitas.toml");
const OPAQUE_MAIN: &str = include_str!("emit_corpus/reverse-opaque/main.vast");

/// The names under which these programs call the reverse passes.
const REVERSE: &[&str] = &[
    "pullback",
    "pullback_recomputed",
    "differential",
    "backward",
];

/// The runtime reverse pass along a map value that the compilation does not open.
const REFERENCE: &str =
    "(VastitasKernel.SmoothRuntime.pullback VastitasKernel.SmoothRuntime.PullbackMode.saved ";

/// The same at a recomputing site: an opaque step keeps the site's policy.
const RECOMPUTED_REFERENCE: &str =
    "(VastitasKernel.SmoothRuntime.pullback VastitasKernel.SmoothRuntime.PullbackMode.recomputed ";

/// The wire request that `check` sends for a manifest.
fn wire(manifest: &Path) -> Value {
    captured_wire(
        common::manifest_command("check", manifest),
        common::CURRENT_PROTOCOL,
    )
}

/// The Lean source that the kernel emits for a wire request.
fn emitted(request: &Value) -> String {
    let response = common::renderer_model(request);
    assert_eq!(response["ok"], true, "{response}");
    response["lean_source"].as_str().unwrap().to_owned()
}

/// The generated namespace of an emitted module, without its entry point.
/// The entry point of a program that observes values binds the top-level
/// statements of `main` again in `IO` (#836), so the sites of `main` that it
/// renders would be counted twice.
fn library(source: &str) -> String {
    let end = "\nend VastitasGenerated\n";
    let at = source.find(end).expect("generated namespace") + end.len();
    source[..at].to_owned()
}

fn root_index(request: &Value) -> usize {
    request["packages"]
        .as_array()
        .unwrap()
        .iter()
        .position(|p| p["source"] == request["root"])
        .unwrap()
}

/// The functions of the root module, in wire order.
fn functions(request: &Value) -> &[Value] {
    request["packages"][root_index(request)]["modules"][0]["functions"]
        .as_array()
        .unwrap()
}

/// The calls of any of `callees` in a wire value.
fn calls(value: &Value, callees: &[&str]) -> usize {
    match value {
        Value::Object(fields) => {
            let own = fields.get("kind") == Some(&json!("call"))
                && fields
                    .get("callee")
                    .and_then(Value::as_str)
                    .is_some_and(|callee| callees.contains(&callee));
            usize::from(own)
                + fields
                    .values()
                    .map(|child| calls(child, callees))
                    .sum::<usize>()
        }
        Value::Array(items) => items.iter().map(|child| calls(child, callees)).sum(),
        _ => 0,
    }
}

/// The calls of any of `callees` in the root module's functions.
fn function_calls(request: &Value, callees: &[&str]) -> usize {
    functions(request)
        .iter()
        .map(|function| calls(function, callees))
        .sum()
}

/// The reverse sites of the root module's functions.
fn sites(request: &Value) -> usize {
    function_calls(request, REVERSE)
}

/// The Lean definition of the source function `name`, which the kernel emits
/// as `f_<index>` for its position in the wire.
fn definition<'a>(source: &'a str, request: &Value, name: &str) -> &'a str {
    let index = functions(request)
        .iter()
        .position(|function| function["name"] == name)
        .unwrap();
    lean_definitions(source)
        .into_iter()
        .find(|(lean, _)| lean_function_id(lean) == Some(index))
        .unwrap_or_else(|| panic!("no definition of {name}:\n{source}"))
        .1
}

/// The declared Jacobian table that the step starting `call` names:
/// `(VastitasKernel.SmoothRuntime.jacobianStep <outputs> jacobian_<k> …`.
fn jacobian_table(call: &str) -> &str {
    let rest = call
        .strip_prefix("(VastitasKernel.SmoothRuntime.jacobianStep ")
        .unwrap();
    let mut words = rest.split(' ');
    let outputs = words.next().unwrap();
    assert!(
        !outputs.is_empty() && outputs.bytes().all(|byte| byte.is_ascii_digit()),
        "{call}"
    );
    let table = words.next().unwrap();
    assert!(
        table.starts_with("jacobian_") && lean_shared_literal(table),
        "{call}"
    );
    table
}

/// The Jacobian tables that an emitted module declares, as `(name, value)`
/// pairs: `def jacobian_<k> : … :=` and the literal on the next line.
fn jacobian_tables(source: &str) -> Vec<(&str, &str)> {
    lean_definitions(source)
        .into_iter()
        .filter(|(name, _)| name.starts_with("jacobian_"))
        .map(|(name, text)| (name, text.split_once(":=\n  ").unwrap().1.trim_end()))
        .collect()
}

fn package(manifest: &str, main: &str) -> Scratch {
    let s = Scratch::empty("reverse core");
    s.write("Vastitas.toml", manifest);
    s.write("main.vast", main);
    s
}

/// `check`, `build` and run a package; what the program did.
fn run(s: &Scratch) -> Run {
    s.check_build_and_run("Vastitas.toml")
}

#[test]
fn acceptance_sites_compile_to_generated_backward_functions() {
    let request = wire(&root().join(ACCEPTANCE));
    let source = library(&emitted(&request));
    let revision = kernel(&request, "function-revision");
    let symbols = revision["function_revision"]["pure"]["symbols"]
        .as_array()
        .unwrap();
    let count = symbols.len();
    // Each metric instantiates one reverse site in the same library body.
    let gradients = symbols
        .iter()
        .filter(|s| s["id"]["name"] == "gradient")
        .count();
    assert_eq!(gradients, 3);
    let template = request["packages"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["name"] == "vastitas_differential")
        .unwrap()["modules"][0]["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["name"] == "gradient")
        .unwrap();
    assert_eq!(calls(template, REVERSE), 1);
    assert_eq!(calls(template, &["differential"]), 1);
    let sites = sites(&request) + gradients;
    assert_eq!(sites, 22);
    let generated = generated_reverse_functions(&source, count);
    let ids: Vec<usize> = generated
        .iter()
        .map(|(name, _)| lean_function_id(name).unwrap())
        .collect();
    assert_eq!(ids, (count..count + sites).collect::<Vec<_>>(), "{source}");
    // The function that holds a site calls its generated function once.
    for (name, _) in &generated {
        assert_eq!(
            source.matches(&format!("({name} ")).count(),
            1,
            "{name}\n{source}"
        );
    }
    let inside = |text: &str| -> usize {
        generated
            .iter()
            .map(|(_, body)| body.matches(text).count())
            .sum()
    };
    // Every Jacobian step lies in a generated function and names a table
    // that the module declares once (#629): a literal of rational
    // polynomials, without a variable. Steps with one table name one
    // declaration, so the module holds fewer tables than steps.
    let steps = source
        .matches("(VastitasKernel.SmoothRuntime.jacobianStep ")
        .count();
    assert!(steps > 0, "{source}");
    assert_eq!(
        inside("(VastitasKernel.SmoothRuntime.jacobianStep "),
        steps,
        "{source}"
    );
    let named: BTreeSet<&str> = source
        .match_indices("(VastitasKernel.SmoothRuntime.jacobianStep ")
        .map(|(at, _)| jacobian_table(&source[at..]))
        .collect();
    let tables = jacobian_tables(&source);
    let declared: BTreeSet<&str> = tables.iter().map(|(name, _)| *name).collect();
    assert_eq!(named, declared, "{source}");
    assert_eq!(declared.len(), tables.len(), "{source}");
    assert!(tables.len() < steps, "{source}");
    let table_type = " : List (List VastitasKernel.AlgebraRuntime.Poly))";
    for (_, table) in &tables {
        assert!(
            table.starts_with("([") && table.ends_with(table_type),
            "{table}"
        );
        assert!(!table.contains("v_"), "{table}");
    }
    let values: BTreeSet<&str> = tables.iter().map(|(_, table)| *table).collect();
    assert_eq!(values.len(), tables.len(), "{source}");
    assert_eq!(source.matches(table_type).count(), tables.len(), "{source}");
    // The three gradient instances differentiate their map parameter, and code 3 pulls back along composite(gAfterF). Each
    // is the whole body of its generated function, and the map it pulls back
    // along is the first argument of the call.
    assert_eq!(
        source.matches("SmoothRuntime.pullback ").count(),
        4,
        "{source}"
    );
    assert_eq!(inside(REFERENCE), 4, "{source}");
    let definitions = lean_definitions(&source);
    let mut callers = BTreeSet::new();
    for (name, body) in generated
        .iter()
        .filter(|(_, body)| body.contains(REFERENCE))
    {
        assert!(
            body.split_once(":=\n  ").unwrap().1.starts_with(REFERENCE),
            "{body}"
        );
        assert!(!body.contains("jacobianStep"), "{body}");
        let call = format!("({name} ");
        let (lean, text) = definitions
            .iter()
            .find(|(_, text)| text.contains(&call))
            .unwrap();
        let map = text[text.find(&call).unwrap() + call.len()..]
            .split(' ')
            .next()
            .unwrap();
        let id = lean_function_id(lean).unwrap();
        let symbol = symbols.iter().find(|s| s["core"] == id).unwrap();
        let caller = if symbol["id"]["name"] == "main" {
            // The composite is bound before the site and passed as the map.
            assert!(
                text.contains(&format!(
                    "(let {map} := (VastitasKernel.SmoothRuntime.composite "
                )),
                "{text}"
            );
            "main"
        } else {
            assert_eq!(symbol["id"]["package"]["name"], "vastitas_differential");
            assert_eq!(symbol["id"]["name"], "gradient");
            // The map is the gradient function's first parameter.
            assert!(
                text.starts_with(&format!(
                    "def {lean} ({map} : VastitasKernel.SmoothRuntime.Program) "
                )),
                "{text}"
            );
            let indices = &symbol["specialization"]["finite_indices"];
            assert_eq!(indices[0]["global"]["name"], "Plane");
            let metric = indices[1]["global"]["name"].as_str().unwrap();
            assert_eq!(indices[2]["global"]["name"], format!("{metric}Invertible"));
            metric
        };
        assert!(callers.insert(caller), "{caller}");
    }
    assert_eq!(
        callers,
        BTreeSet::from(["Euclid", "Lorentz", "Skew", "main"])
    );
    // The two recomputing passes (codes 12 and 25) evaluate the forward
    // images of their 2 and 3 steps in their generated function; the saved
    // ones receive the images from the caller.
    assert_eq!(
        generated
            .iter()
            .filter(|(_, body)| body.contains("SmoothRuntime.applyPoint "))
            .count(),
        function_calls(&request, &["pullback_recomputed"])
    );
    assert_eq!(inside("SmoothRuntime.applyPoint "), 5, "{source}");
    // Each differential (dg and the three gradients) passes the unit
    // covector at the image of its point, which the site evaluates, to its
    // generated function.
    let unit_seeds = source
        .match_indices("(VastitasKernel.SmoothRuntime.vector v_")
        .filter(|(at, _)| {
            let rest = &source[at + "(VastitasKernel.SmoothRuntime.vector ".len()..];
            let (point, rest) = rest.split_once(' ').unwrap();
            rest.starts_with("[(1 : Int)]); (f_")
                && source.contains(&format!(
                    "(let {point} := (VastitasKernel.SmoothRuntime.applyPoint "
                ))
        })
        .count();
    assert_eq!(
        unit_seeds,
        function_calls(&request, &["differential"]) + gradients
    );
    assert_eq!(unit_seeds, 4);
    // No routine that the compiled Core replaces remains.
    for absent in [
        "SmoothRuntime.differential ",
        "SmoothRuntime.backward ",
        "SmoothRuntime.linearize ",
        "PullbackMode.recomputed",
    ] {
        assert!(!source.contains(absent), "{absent}\n{source}");
    }
}

#[test]
fn the_wire_cannot_name_the_compiled_declarations() {
    // After compilation, the first site (the inner pullback of `stepwise`,
    // along g) calls the declarations `__vastitas_rd0_0`, `__vastitas_rd0_1`
    // and its generated function, which the ledger names `__vastitas_rf0`.
    // The compilation runs after the check, so the wire can neither declare
    // nor call these names.
    let raw = wire(&root().join(ACCEPTANCE));
    let module = format!("/packages/{}/modules/0", root_index(&raw));
    let declarations = raw
        .pointer(&format!("{module}/indexed_declarations"))
        .unwrap()
        .as_array()
        .unwrap();
    let declaration = |name: &str| declarations.iter().position(|d| d["name"] == name).unwrap();
    let function = |name: &str| {
        functions(&raw)
            .iter()
            .position(|f| f["name"] == name)
            .unwrap()
    };
    let renamed = |value: &Value, name: &str| {
        let mut value = value.clone();
        value["name"] = json!(name);
        value
    };
    let appended = |path: &str, value: Value| {
        let mut changed = raw.clone();
        changed
            .pointer_mut(path)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .push(value);
        changed
    };
    let replaced = |path: &str, value: Value| {
        let mut changed = raw.clone();
        *changed.pointer_mut(path).unwrap() = value;
        changed
    };
    let stepwise = format!("{module}/functions/{}/body/result", function("stepwise"));
    assert_eq!(raw.pointer(&stepwise).unwrap()["callee"], "pullback");
    let verdict = format!("{module}/functions/{}", function("verdict"));
    // `let failures = verdict(…, 1) + … + verdict(…, 24);`: the last
    // addition's right operand.
    let main = format!("{module}/functions/{}/body/statements", function("main"));
    let failures = raw
        .pointer(&main)
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .position(|statement| statement["name"] == "failures")
        .unwrap();
    let main = format!("{main}/{failures}/value");
    assert_eq!(
        raw.pointer(&format!("{main}/right")).unwrap()["callee"],
        "verdict",
        "{}",
        raw.pointer(&main).unwrap()
    );
    let dline = &declarations[declaration("dline")];
    let sq = &declarations[declaration("sq")];
    let cases = [
        // A declaration, a morphism or a function under a compiler name.
        (
            appended(
                &format!("{module}/indexed_declarations"),
                renamed(dline, "__vastitas_rd0_0"),
            ),
            "E_RESERVED",
        ),
        (
            appended(
                &format!("{module}/indexed_declarations"),
                renamed(sq, "__vastitas_rd0_1"),
            ),
            "E_RESERVED",
        ),
        (
            appended(
                &format!("{module}/functions"),
                renamed(raw.pointer(&verdict).unwrap(), "__vastitas_rf0"),
            ),
            "E_RESERVED",
        ),
        // A call of a compiler name that nothing declares.
        (
            replaced(&format!("{stepwise}/callee"), json!("__vastitas_rd0_1")),
            "E_NAME",
        ),
        (
            replaced(&format!("{main}/right/callee"), json!("__vastitas_rf0")),
            "E_NAME",
        ),
    ];
    for (request, code) in cases {
        assert_wire_rejected(&kernel(&request, "check"), code);
        assert_wire_rejected(&kernel(&request, "check-entry"), code);
    }
    // The bindings of the compiled steps have no wire form: the decoder knows
    // no such operation, with no other field that it could refuse.
    let binding = format!(
        "{module}/indexed_declarations/{}/binding",
        declaration("dline")
    );
    for operation in ["smooth_apply", "cotangent_jacobian"] {
        let request = replaced(&binding, json!({ "op": operation }));
        for mode in ["check", "check-entry"] {
            let response = kernel(&request, mode);
            assert_wire_rejected(&response, "E_PROTOCOL");
            assert_eq!(
                response["diagnostics"][0]["message"], "unknown indexed primitive contract",
                "{response}"
            );
        }
    }
}

/// A run of a program that shows its failures and exits with status 1 when
/// one fails.
fn failed(failures: i32) -> Run {
    Run {
        status: 1,
        stdout: String::new(),
        stderr: format!("failures = {failures}\n"),
    }
}

#[test]
fn a_branch_chooses_the_map_of_a_reverse_pass() {
    // Both branches are observed: g after f and h send 3 to 18 with
    // derivatives 12 and 6, and every observation has its own power of two.
    assert_eq!(
        run(&package(BRANCH_MANIFEST, BRANCH_MAIN)),
        common::shows(&["failures = 0"])
    );
    // h(t) = 5t + 3 has h(3) = 18 and derivative 5: the observations of the
    // else branch fail (2 + 8 + 32 + 128).
    let main = checked_replace(BRANCH_MAIN, "pullback(t -> 6*t)", "pullback(t -> 5*t + 3)");
    assert_eq!(run(&package(BRANCH_MANIFEST, &main)), failed(170));
    // g(x, y) = x + y + 6 has g(f(3)) = 18 and (g after f)'(3) = 7: the
    // observations of the then branch fail (1 + 4 + 16 + 64).
    let main = checked_replace(
        BRANCH_MAIN,
        "pullback(t -> x^2 + y)",
        "pullback(t -> x + y + 6)",
    );
    assert_eq!(run(&package(BRANCH_MANIFEST, &main)), failed(85));
    // Each of the four sites is compiled. The branch stays in the function
    // that holds the site and is one step, pulled back by the runtime reverse
    // pass in the site's policy; in `squared` the declared sq after it is a
    // Jacobian step.
    let request = wire(&root().join("tests/emit_corpus/reverse-branch/Vastitas.toml"));
    let source = emitted(&request);
    let generated = generated_reverse_functions(&source, functions(&request).len());
    assert_eq!(generated.len(), sites(&request), "{source}");
    assert_eq!(generated.len(), 4, "{source}");
    for (name, steps, reference) in [
        ("chosen", 0, REFERENCE),
        ("recomputed", 0, RECOMPUTED_REFERENCE),
        ("squared", 1, REFERENCE),
        ("slope", 0, REFERENCE),
    ] {
        let caller = definition(&source, &request, name);
        assert_eq!(caller.matches("(if ").count(), 1, "{name}: {caller}");
        let (generated, body) = generated
            .iter()
            .find(|(generated, _)| caller.contains(&format!("({generated} ")))
            .unwrap();
        assert_eq!(
            body.matches("SmoothRuntime.pullback ").count(),
            1,
            "{name} calls {generated}: {body}"
        );
        assert_eq!(
            body.matches(reference).count(),
            1,
            "{name} calls {generated}: {body}"
        );
        assert_eq!(
            body.matches("SmoothRuntime.jacobianStep ").count(),
            steps,
            "{name} calls {generated}: {body}"
        );
    }
    // The recomputing function reads no image of its one opaque step, so it
    // binds none: its body is the runtime reverse pass alone.
    let caller = definition(&source, &request, "recomputed");
    let (_, body) = generated
        .iter()
        .find(|(generated, _)| caller.contains(&format!("({generated} ")))
        .unwrap();
    assert!(
        body.split_once(":=\n  ")
            .unwrap()
            .1
            .starts_with(RECOMPUTED_REFERENCE),
        "{body}"
    );
    assert!(!source.contains("SmoothRuntime.differential "), "{source}");
}

#[test]
fn a_tape_bound_by_let_compiles_and_a_tape_built_elsewhere_keeps_its_routine() {
    assert_eq!(
        run(&package(TAPE_MANIFEST, TAPE_MAIN)),
        common::shows(&["failures = 0"])
    );
    // g(x, y) = x + y + 6: (g after f)'(3) = 7. Every pass along g after f
    // reads the new map, so codes 1, 2, 8, 128, 256 and 1024 fail. The
    // comparisons still hold, and h is as before.
    let main = checked_replace(
        TAPE_MAIN,
        "pullback(t -> x^2 + y)",
        "pullback(t -> x + y + 6)",
    );
    assert_eq!(
        run(&package(TAPE_MANIFEST, &main)),
        failed(1 + 2 + 8 + 128 + 256 + 1024)
    );
    // h(t) = 5t + 3 has h(3) = 18 and derivative 5: the tapes of the else
    // branches fail.
    let main = checked_replace(TAPE_MAIN, "pullback(t -> 6*t)", "pullback(t -> 5*t + 3)");
    assert_eq!(run(&package(TAPE_MANIFEST, &main)), failed(512 + 2048));
    // The four passes in `main` on the `let`-bound tape and along g after f
    // are compiled, and the tape's `let` stays. Four passes keep the Stage 3
    // routine: on the tape that `through` receives, on the tape that
    // `recorded` returns, on the tape that a branch chooses, and on the tape
    // along the map that a call returns.
    let request = wire(&root().join("tests/emit_corpus/reverse-tape/Vastitas.toml"));
    let source = library(&emitted(&request));
    let generated = generated_reverse_functions(&source, functions(&request).len());
    assert_eq!(sites(&request), 8);
    assert_eq!(generated.len(), 4, "{source}");
    let main = definition(&source, &request, "main");
    for (name, _) in &generated {
        assert_eq!(main.matches(&format!("({name} ")).count(), 1, "{main}");
    }
    // Each generated function has a step along f and a step along g. The
    // eight steps name the two tables that the module declares.
    assert_eq!(
        source.matches("SmoothRuntime.jacobianStep ").count(),
        8,
        "{source}"
    );
    assert_eq!(jacobian_tables(&source).len(), 2, "{source}");
    // Each function records and reads the tapes that its source names.
    for (name, recorded, read) in [
        ("main", 1, 1),
        ("recorded", 1, 0),
        ("through", 0, 1),
        ("chosen", 2, 1),
        ("along_call", 1, 1),
    ] {
        let body = definition(&source, &request, name);
        assert_eq!(
            [
                body.matches("SmoothRuntime.linearize ").count(),
                body.matches("SmoothRuntime.backward ").count(),
            ],
            [recorded, read],
            "{name}: {body}"
        );
    }
    assert_eq!(source.matches("SmoothRuntime.linearize ").count(), 5);
    assert_eq!(source.matches("SmoothRuntime.backward ").count(), 4);
    assert!(!source.contains("SmoothRuntime.pullback "), "{source}");
}

#[test]
fn a_site_with_several_opaque_steps_passes_each_map_to_its_generated_function() {
    assert_eq!(
        run(&package(OPAQUE_MANIFEST, OPAQUE_MAIN)),
        common::shows(&["failures = 0"])
    );
    // k(t) = 2t + 2 has k(3) = 8 and derivative 2. Every pass along k at 3
    // fails (1 + 256 + 512). k(9) = 20 and k(18) = 38 are other points, so the
    // passes after k fail as well (2 + 64 + 128).
    let main = checked_replace(
        OPAQUE_MAIN,
        "pullback(t -> t + 5)",
        "pullback(t -> 2*t + 2)",
    );
    assert_eq!(
        run(&package(OPAQUE_MANIFEST, &main)),
        failed(1 + 2 + 64 + 128 + 256 + 512)
    );
    // Two maps exchanged at a call: k after sq is not sq after k.
    let main = checked_replace(
        OPAQUE_MAIN,
        "pullback(compose(p, q), x, seed)",
        "pullback(compose(q, p), x, seed)",
    );
    assert_eq!(run(&package(OPAQUE_MANIFEST, &main)), failed(1 + 2));
    let request = wire(&root().join("tests/emit_corpus/reverse-opaque/Vastitas.toml"));
    let source = library(&emitted(&request));
    let generated = generated_reverse_functions(&source, functions(&request).len());
    assert_eq!(sites(&request), 9);
    assert_eq!(generated.len(), 9, "{source}");
    // For each function, the runtime passes and the Jacobian steps of the
    // generated functions that it calls, in the order of their sites. A site
    // in the seed comes before the site that it seeds.
    for (name, expected) in [
        ("two_maps", vec![(2, 0)]),
        ("iterated", vec![(2, 0)]),
        ("called", vec![(1, 0)]),
        ("repeated", vec![(2, 0)]),
        ("compounds", vec![(2, 1)]),
        ("nested", vec![(0, 1), (1, 0)]),
        ("nested_tape", vec![(0, 1), (1, 0)]),
    ] {
        let caller = definition(&source, &request, name);
        let called: Vec<_> = generated
            .iter()
            .filter(|(generated, _)| caller.contains(&format!("({generated} ")))
            .map(|(_, body)| {
                (
                    body.matches("SmoothRuntime.pullback ").count(),
                    body.matches("SmoothRuntime.jacobianStep ").count(),
                )
            })
            .collect();
        assert_eq!(called, expected, "{name}: {caller}\n{source}");
    }
    // The two branches of `repeated` are one term. The site binds the value of
    // each, and both steps name the first.
    let repeated = definition(&source, &request, "repeated");
    let call = generated
        .iter()
        .find_map(|(name, _)| repeated.split_once(&format!("({name} ")))
        .unwrap()
        .1;
    let maps: Vec<_> = call.split(' ').take(2).collect();
    assert_eq!(repeated.matches("(if ").count(), 2, "{repeated}");
    assert_eq!(maps[0], maps[1], "{repeated}");
    let compounds = definition(&source, &request, "compounds");
    let call = generated
        .iter()
        .find_map(|(name, _)| compounds.split_once(&format!("({name} ")))
        .unwrap()
        .1;
    let maps: Vec<_> = call.split(' ').take(2).collect();
    assert_ne!(maps[0], maps[1], "{compounds}");
}

#[test]
fn a_reverse_pass_through_an_object_outside_the_cotangent_domain_keeps_the_runtime_pass() {
    // psi after phi passes through `Out`, which the cotangent family does not
    // cover; the three sites through it keep the runtime reverse pass in the
    // policy of their site, and the site along `twice` is compiled.
    assert_eq!(run(&package(DOMAIN_MANIFEST, DOMAIN_MAIN)), exits(42));
    // phi(t) = t^3 makes psi after phi 3t^3, which is 24 at 2, so the three
    // observations through `Out` fail (2 + 4 + 16).
    let main = checked_replace(DOMAIN_MAIN, "pullback(u -> t^2)", "pullback(u -> t^3)");
    assert_eq!(run(&package(DOMAIN_MANIFEST, &main)), exits(64));
    let request = wire(&root().join("tests/emit_corpus/reverse-domain/Vastitas.toml"));
    let source = emitted(&request);
    let generated = generated_reverse_functions(&source, functions(&request).len());
    assert_eq!(generated.len(), 1, "{source}");
    assert_eq!(
        source.matches("SmoothRuntime.jacobianStep ").count(),
        1,
        "{source}"
    );
    assert_eq!(source.matches(REFERENCE).count(), 1, "{source}");
    assert_eq!(source.matches(RECOMPUTED_REFERENCE).count(), 1, "{source}");
    assert_eq!(
        source
            .matches("(VastitasKernel.SmoothRuntime.differential ")
            .count(),
        1,
        "{source}"
    );
}

/// The wire of `tests/emit_corpus/reverse-midir`, a program whose `main`
/// observes nothing.
/// `VastitasAlgebraTest.ReverseMidIRRegression` lowers it to MidIR, where each
/// compiled site keeps the pullback of its generated backward function.
const MIDIR_WIRE: &str = "tests/fixtures/reverse-midir.wire.json";
const MIDIR_MANIFEST: &str = "tests/emit_corpus/reverse-midir/Vastitas.toml";
const MIDIR_MAIN_MANIFEST: &str = include_str!("emit_corpus/reverse-midir/Vastitas.toml");
const MIDIR_MAIN: &str = include_str!("emit_corpus/reverse-midir/main.vast");

#[test]
fn the_midir_pullback_wire_fixture_is_current_and_its_program_passes() {
    let manifest = root().join(MIDIR_MANIFEST);
    let request = wire(&manifest);
    // The request names its files by package labels, so it holds no trace of
    // the checkout's location (#1046).
    let text = format!("{}\n", serde_json::to_string_pretty(&request).unwrap());
    assert!(!text.contains(root().to_str().unwrap()));
    let path = root().join(MIDIR_WIRE);
    if regenerate_fixture("VASTITAS_UPDATE_EMIT_FIXTURES") {
        std::fs::write(&path, &text).unwrap();
    }
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        text,
        "regenerate with VASTITAS_UPDATE_EMIT_FIXTURES=1 cargo test --test reverse_core"
    );
    // Every site compiles, and the native program reads every expected covector.
    assert_eq!(sites(&request), 5);
    assert_eq!(run(&package(MIDIR_MAIN_MANIFEST, MIDIR_MAIN)), exits(0));
}

/// The wire of the acceptance example. `VastitasAlgebraTest.ReverseExampleRegression`
/// runs it through the public checker and evaluates `main` before and after
/// the compilation.
const EXAMPLE_WIRE: &str = "tests/fixtures/reverse-example.wire.json";

#[test]
fn the_acceptance_example_wire_fixture_is_current() {
    let request = wire(&root().join(ACCEPTANCE));
    // The request names its files by package labels, so it holds no trace of
    // the checkout's location (#1046).
    let text = format!("{}\n", serde_json::to_string_pretty(&request).unwrap());
    assert!(!text.contains(root().to_str().unwrap()));
    let path = root().join(EXAMPLE_WIRE);
    if regenerate_fixture("VASTITAS_UPDATE_EMIT_FIXTURES") {
        std::fs::write(&path, &text).unwrap();
    }
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        text,
        "regenerate with VASTITAS_UPDATE_EMIT_FIXTURES=1 cargo test --test reverse_core"
    );
}
