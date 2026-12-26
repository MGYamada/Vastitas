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
    Lowered, Primitive, Run, Scratch, assert_wire_rejected, captured_wire, checked_replace, exits,
    kernel, lowered, regenerate_fixture, root, uses,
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
const REFERENCE: &str = "pullback saved";

/// The same at a recomputing site: an opaque step keeps the site's policy.
const RECOMPUTED_REFERENCE: &str = "pullback recomputed";

/// The wire request that `check` sends for a manifest.
fn wire(manifest: &Path) -> Value {
    captured_wire(
        common::manifest_command("check", manifest),
        common::CURRENT_PROTOCOL,
    )
}

/// A function of a lowered program: its id, its text and its primitive calls.
struct Function<'a> {
    id: usize,
    text: &'a str,
    primitives: Vec<Primitive<'a>>,
}

impl<'a> Function<'a> {
    fn uses(&self, name: &str) -> usize {
        uses(&self.primitives, name)
    }

    /// The arguments of each call of the function `id`.
    fn calls(&self, id: usize) -> Vec<Vec<&'a str>> {
        let callee = format!(" @vq_f{id}(");
        self.text
            .lines()
            .filter_map(|line| line.split_once(&callee))
            .map(|(_, arguments)| {
                let arguments = arguments.strip_suffix(')').unwrap().split(", ");
                arguments
                    .map(|argument| argument.split_once(' ').unwrap().1)
                    .collect()
            })
            .collect()
    }
}

/// The functions of a lowered program: those of the source, `sources` in
/// number, and the backward functions that the kernel generates for its reverse
/// sites (#623).
fn program_functions(program: &Lowered, sources: usize) -> (Vec<Function<'_>>, Vec<Function<'_>>) {
    let mut functions = Vec::new();
    for (id, text) in program.functions().into_iter().enumerate() {
        assert!(text.contains(&format!(" @vq_f{id}(")), "{text}");
        functions.push(Function {
            id,
            text,
            primitives: program.primitives(text),
        });
    }
    let generated = functions.split_off(sources);
    (functions, generated)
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

/// The source function `name`, whose id is its position in the wire.
fn definition<'a, 'b>(
    sources: &'b [Function<'a>],
    request: &Value,
    name: &str,
) -> &'b Function<'a> {
    let index = functions(request)
        .iter()
        .position(|function| function["name"] == name)
        .unwrap();
    &sources[index]
}

/// The generated functions that `caller` calls, in the order of their sites.
fn called<'a, 'b>(caller: &Function, generated: &'b [Function<'a>]) -> Vec<&'b Function<'a>> {
    generated
        .iter()
        .filter(|function| !caller.calls(function.id).is_empty())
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
    let program = lowered(&request);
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
    let (sources, generated) = program_functions(&program, count);
    assert_eq!(generated.len(), sites, "{}", program.ir);
    // The function that holds a site calls its generated function once.
    for function in &generated {
        assert_eq!(program.count(&format!("vq_f{}", function.id)), 1);
    }
    let inside = |name: &str| -> usize { generated.iter().map(|f| f.uses(name)).sum() };
    // Every Jacobian step lies in a generated function and holds its table: a
    // constant of rational polynomials.
    let steps = program.uses("jacobianStep");
    assert!(steps > 0, "{}", program.ir);
    assert_eq!(inside("jacobianStep"), steps, "{}", program.ir);
    let tables: BTreeSet<&str> = generated
        .iter()
        .flat_map(|function| &function.primitives)
        .filter(|call| call.name == "jacobianStep")
        .map(|call| call.data)
        .collect();
    assert!(tables.len() < steps, "{tables:?}");
    // The three gradient instances differentiate their map parameter, and code 3 pulls back along composite(gAfterF). Each
    // is the whole body of its generated function, and the map it pulls back
    // along is the first argument of the call.
    assert_eq!(program.uses(REFERENCE), 4);
    assert_eq!(program.uses(RECOMPUTED_REFERENCE), 0);
    assert_eq!(inside(REFERENCE), 4);
    let mut callers = BTreeSet::new();
    for function in generated.iter().filter(|f| f.uses(REFERENCE) > 0) {
        assert_eq!(function.primitives.len(), 1, "{}", function.text);
        let caller = sources
            .iter()
            .find(|source| !source.calls(function.id).is_empty())
            .unwrap();
        let map = caller.calls(function.id)[0][0];
        let symbol = symbols.iter().find(|s| s["core"] == caller.id).unwrap();
        let caller = if symbol["id"]["name"] == "main" {
            // The composite is evaluated before the site and passed as the map.
            let composite = caller.primitives.iter().find(|call| call.result == map);
            assert_eq!(
                composite.unwrap().name,
                "smoothComposite",
                "{}",
                caller.text
            );
            "main"
        } else {
            assert_eq!(symbol["id"]["package"]["name"], "vastitas_differential");
            assert_eq!(symbol["id"]["name"], "gradient");
            // The map is the gradient function's first parameter.
            let (_, parameters) = caller.text.lines().next().unwrap().split_once('(').unwrap();
            assert!(
                parameters.starts_with(&format!("ptr {map}, ")),
                "{}",
                caller.text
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
            .filter(|f| f.uses("smoothApply") > 0)
            .count(),
        function_calls(&request, &["pullback_recomputed"])
    );
    assert_eq!(inside("smoothApply"), 5, "{}", program.ir);
    // Each differential (dg and the three gradients) passes the unit
    // covector at the image of its point, which the site evaluates, to its
    // generated function.
    let mut unit_seeds = 0;
    for function in &generated {
        let source = sources
            .iter()
            .find(|s| !s.calls(function.id).is_empty())
            .unwrap();
        let arguments = &source.calls(function.id)[0];
        let result = |register: &str| source.primitives.iter().find(|c| c.result == register);
        let Some(seed) = result(arguments.last().unwrap()) else {
            continue;
        };
        let [point, component] = seed.arguments[..] else {
            continue;
        };
        let image = result(point).is_some_and(|call| call.name == "smoothApply");
        let one = program.integer(source.text, component).as_deref() == Some("1");
        unit_seeds += usize::from(seed.name == "fiberVector" && image && one);
    }
    assert_eq!(
        unit_seeds,
        function_calls(&request, &["differential"]) + gradients
    );
    assert_eq!(unit_seeds, 4);
    // No routine that the compiled Core replaces remains.
    for absent in [
        "differential",
        "backward",
        "linearize",
        RECOMPUTED_REFERENCE,
    ] {
        assert_eq!(program.uses(absent), 0, "{absent}");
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
    let program = lowered(&request);
    let (sources, generated) = program_functions(&program, functions(&request).len());
    assert_eq!(generated.len(), sites(&request), "{}", program.ir);
    assert_eq!(generated.len(), 4);
    for (name, steps, reference) in [
        ("chosen", 0, REFERENCE),
        ("recomputed", 0, RECOMPUTED_REFERENCE),
        ("squared", 1, REFERENCE),
        ("slope", 0, REFERENCE),
    ] {
        let caller = definition(&sources, &request, name);
        assert_eq!(caller.text.matches("br i1 ").count(), 1, "{}", caller.text);
        let [function] = called(caller, &generated)[..] else {
            panic!("{name}: {}", caller.text);
        };
        let passes = function.uses(REFERENCE) + function.uses(RECOMPUTED_REFERENCE);
        assert_eq!(passes, 1, "{name}: {}", function.text);
        assert_eq!(function.uses(reference), 1, "{name}: {}", function.text);
        assert_eq!(
            function.uses("jacobianStep"),
            steps,
            "{name}: {}",
            function.text
        );
        // The recomputing function reads no image of its one opaque step, so
        // it evaluates none: its body is the runtime reverse pass alone.
        if name == "recomputed" {
            assert_eq!(function.primitives.len(), 1, "{}", function.text);
        }
    }
    assert_eq!(program.uses("differential"), 0);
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
    let program = lowered(&request);
    let (sources, generated) = program_functions(&program, functions(&request).len());
    assert_eq!(sites(&request), 8);
    assert_eq!(generated.len(), 4, "{}", program.ir);
    let main = definition(&sources, &request, "main");
    for function in &generated {
        assert_eq!(main.calls(function.id).len(), 1, "{}", main.text);
    }
    // Each generated function has a step along f and a step along g. The
    // eight steps have two tables.
    let steps: Vec<_> = generated
        .iter()
        .map(|function| {
            assert_eq!(function.uses("jacobianStep"), 2, "{}", function.text);
            function
                .primitives
                .iter()
                .map(|call| call.data)
                .collect::<Vec<_>>()
        })
        .collect();
    assert_eq!(program.uses("jacobianStep"), 8);
    assert_ne!(steps[0][0], steps[0][1]);
    assert!(steps.iter().all(|step| *step == steps[0]), "{steps:?}");
    // Each function records and reads the tapes that its source names.
    for (name, recorded, read) in [
        ("main", 1, 1),
        ("recorded", 1, 0),
        ("through", 0, 1),
        ("chosen", 2, 1),
        ("along_call", 1, 1),
    ] {
        let body = definition(&sources, &request, name);
        assert_eq!(
            [body.uses("linearize"), body.uses("backward")],
            [recorded, read],
            "{name}: {}",
            body.text
        );
    }
    assert_eq!(program.uses("linearize"), 5);
    assert_eq!(program.uses("backward"), 4);
    assert_eq!(
        program.uses(REFERENCE) + program.uses(RECOMPUTED_REFERENCE),
        0
    );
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
    let program = lowered(&request);
    let (sources, generated) = program_functions(&program, functions(&request).len());
    assert_eq!(sites(&request), 9);
    assert_eq!(generated.len(), 9, "{}", program.ir);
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
        let caller = definition(&sources, &request, name);
        let passes: Vec<_> = called(caller, &generated)
            .iter()
            .map(|function| {
                let passes = function.uses(REFERENCE) + function.uses(RECOMPUTED_REFERENCE);
                (passes, function.uses("jacobianStep"))
            })
            .collect();
        assert_eq!(passes, expected, "{name}: {}", caller.text);
    }
    // The two branches of `repeated` are one term. The site evaluates each, and
    // both steps take the value of the first.
    let maps = |name: &str| {
        let caller = definition(&sources, &request, name);
        let [function] = called(caller, &generated)[..] else {
            panic!("{name}: {}", caller.text);
        };
        caller.calls(function.id)[0][..2].to_vec()
    };
    let repeated = definition(&sources, &request, "repeated");
    assert_eq!(
        repeated.text.matches("br i1 ").count(),
        2,
        "{}",
        repeated.text
    );
    let first = maps("repeated");
    assert_eq!(first[0], first[1], "{}", repeated.text);
    let compounds = maps("compounds");
    assert_ne!(compounds[0], compounds[1]);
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
    let program = lowered(&request);
    let (_, generated) = program_functions(&program, functions(&request).len());
    assert_eq!(generated.len(), 1, "{}", program.ir);
    for operation in [
        "jacobianStep",
        REFERENCE,
        RECOMPUTED_REFERENCE,
        "differential",
    ] {
        assert_eq!(program.uses(operation), 1, "{operation}: {}", program.ir);
    }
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
