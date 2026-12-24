//! Bounded, versioned MidIR dumps (#750). The kernel action `midir-dump`
//! checks a request exactly as `llvm-check` does and returns a canonical dump
//! of both MidIR phases of the module behind the preview output. Each dump
//! reads back in the kernel as the same module, validated again. A dump has no
//! acceptance authority: the action accepts exactly the programs that
//! `llvm-check` accepts.
mod common;
use common::{CURRENT_PROTOCOL, Scratch, captured_wire, kernel_with_args, manifest_command, root};
use serde_json::Value;
use std::collections::BTreeSet;

const TRIPLE: &str = "aarch64-apple-darwin";
const LAYOUT: &str = "e-m:o-i64:64-n32:64-S128";
const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_DEPTH: usize = 512;

/// A fixed corpus of packages accepted by the LLVM preview, with the nominal
/// numerical operations that their storage effects must keep.
const PACKAGES: &[(&str, &[&str])] = &[
    ("core/dependency/answers", &[]),
    ("finite-category", &[]),
    ("finite-functor", &[]),
    ("finite-kleisli", &[]),
    ("finite-monad", &[]),
    ("finite-natural-transformation", &[]),
    ("geometry/smooth-differential", &[]),
    ("float-identity", &["run"]),
    ("float-complex-identity", &["run"]),
    ("storage/payloads", &[]),
    ("storage/failed-expect", &[]),
    ("numerical/numerical", &["product"]),
    ("numerical/numerical-declarations", &[]),
    ("numerical/gemm-coefficients", &["product"]),
    ("numerical/generative-owned-map", &[]),
    ("numerical/linear-transforms", &["product"]),
    ("numerical/vector-cells", &[]),
    ("numerical/vector-evaluation", &["evaluation"]),
    ("numerical/tensor-packing", &["contraction"]),
    ("numerical/cached-tensor-packing", &["cached"]),
    ("numerical/contraction-tree", &["tree"]),
    ("numerical/finite_network", &["network"]),
    ("numerical/diagonal-metrics", &["adjoint", "pairing"]),
];

/// Single-file programs for the pure emitters: a table lookup library, an
/// assembled Bool entry, a literal entry and a boxed integer program.
const SOURCES: &[&str] = &[
    "pub indexed finite A { x; y; }
indexed table swap(A) -> A { (y) => x; (x) => y; }
pub fn pick(a: A<>) -> A<> { finite::lookup::<swap>(a) }",
    "fn keep(x: Bool) -> Bool { false }
contribution prefer : keep {
    fn keep(x: Bool) requires (HasEq) -> Bool { x }
}
assemble keep { apply prefer; }
fn main() -> Int { if keep(false) { 314 } else { 9 } }",
    "fn main() -> Int { 42 }",
    "fn twice(x: Int) -> Int { x + x }
fn main() -> Int { twice(21) - 0 }",
];

fn action(wire: &Value, action: &str) -> Value {
    kernel_with_args(wire, &[action, TRIPLE, LAYOUT])
}

fn package_wire(package: &str) -> Value {
    let manifest = root().join(format!("examples/packages/{package}/Vastitas.toml"));
    captured_wire(manifest_command("check", &manifest), CURRENT_PROTOCOL)
}

/// The deepest nesting of arrays and objects in a JSON text, outside strings.
fn depth(text: &str) -> usize {
    let (mut depth, mut deepest, mut string, mut escaped) = (0usize, 0usize, false, false);
    for byte in text.bytes() {
        if string {
            match (escaped, byte) {
                (true, _) => escaped = false,
                (false, b'\\') => escaped = true,
                (false, b'"') => string = false,
                _ => {}
            }
        } else {
            match byte {
                b'"' => string = true,
                b'[' | b'{' => {
                    depth += 1;
                    deepest = deepest.max(depth);
                }
                b']' | b'}' => depth -= 1,
                _ => {}
            }
        }
    }
    deepest
}

/// The constructor name of a derived JSON value: a nullary constructor is a
/// string, any other an object with one key.
fn constructor(value: &Value) -> String {
    match value {
        Value::String(name) => name.clone(),
        Value::Object(fields) if fields.len() == 1 => fields.keys().next().unwrap().clone(),
        other => panic!("not a constructor: {other}"),
    }
}

/// The kind, operations, terminators and nominal storage operations of a module.
struct Shape {
    kind: String,
    ops: BTreeSet<String>,
    terms: BTreeSet<String>,
    meanings: BTreeSet<String>,
}

fn shape(kind: &Value, module: &Value) -> Shape {
    let mut shape = Shape {
        kind: kind.as_str().unwrap().to_owned(),
        ops: BTreeSet::new(),
        terms: BTreeSet::new(),
        meanings: BTreeSet::new(),
    };
    for function in module["functions"].as_array().unwrap() {
        for block in function["blocks"].as_array().unwrap() {
            shape.terms.insert(constructor(&block["term"]));
            for op in block["ops"].as_array().unwrap() {
                let code = &op["code"];
                shape.ops.insert(constructor(code));
                if let Some(meanings) = code.get("storage").and_then(|s| s["meanings"].as_array()) {
                    for placed in meanings {
                        shape.meanings.insert(constructor(&placed[1]));
                    }
                }
            }
        }
    }
    shape
}

/// Both dumps of an accepted program: canonical, versioned, bounded, of the
/// right phase, deterministic, and carrying the same kind and module identity.
fn dumps(wire: &Value, label: &str) -> (Shape, Shape) {
    let checked = action(wire, "llvm-check");
    assert_eq!(checked["ok"], true, "{label}: {checked}");
    let response = action(wire, "midir-dump");
    assert_eq!(response["ok"], true, "{label}: {response}");
    assert_eq!(
        action(wire, "midir-dump")["midir"],
        response["midir"],
        "{label}: deterministic"
    );
    let mut modules = Vec::new();
    for phase in ["optimization", "execution"] {
        let text = response["midir"][phase].as_str().unwrap();
        assert!(
            text.len() <= MAX_BYTES && depth(text) <= MAX_DEPTH,
            "{label}: {phase} bounds"
        );
        let document: Value = serde_json::from_str(text).unwrap();
        // The canonical print has no whitespace and sorted keys.
        assert_eq!(
            serde_json::to_string(&document).unwrap(),
            text,
            "{label}: {phase} canonical"
        );
        assert_eq!(document["format"], "vastitas-midir", "{label}");
        assert_eq!(document["version"], 1, "{label}");
        assert_eq!(document["phase"], phase, "{label}");
        modules.push((document["kind"].clone(), document["module"].clone()));
    }
    let ((kind, optimization), (kind_exe, execution)) = (&modules[0], &modules[1]);
    assert_eq!(kind, kind_exe, "{label}: kind");
    for field in ["revision", "env", "entry", "primitives"] {
        assert_eq!(optimization[field], execution[field], "{label}: {field}");
    }
    let functions = optimization["functions"].as_array().unwrap().len();
    match kind.as_str().unwrap() {
        "program" => assert!(functions >= 1, "{label}"),
        "storage" => assert_eq!(functions, 1, "{label}: one storage main"),
        other => panic!("{label}: kind {other}"),
    }
    (shape(kind, optimization), shape(kind, execution))
}

#[test]
fn preview_programs_dump_both_midir_phases_and_read_back() {
    assert_eq!((PACKAGES.len(), SOURCES.len()), (23, 4));
    for (package, meanings) in PACKAGES {
        let (optimization, execution) = dumps(&package_wire(package), package);
        // A storage program is a storage module; its effects become invokes.
        let storage = optimization.ops.contains("storage");
        assert_eq!(optimization.kind == "storage", storage, "{package}");
        assert_eq!(execution.terms.contains("invoke"), storage, "{package}");
        // Finite tags and lookups become ordinals in the execution phase.
        for (tag, ordinal) in [
            ("finiteTag", "finiteOrdinal"),
            ("lookupTag", "lookupOrdinal"),
        ] {
            assert_eq!(
                optimization.ops.contains(tag),
                execution.ops.contains(ordinal),
                "{package}"
            );
        }
        // Each phase holds only its own operations and terminators.
        for name in ["finiteOrdinal", "lookupOrdinal"] {
            assert!(!optimization.ops.contains(name), "{package}: {name}");
        }
        for name in ["finiteTag", "lookupTag", "storage"] {
            assert!(!execution.ops.contains(name), "{package}: {name}");
        }
        for name in ["invoke", "fail"] {
            assert!(!optimization.terms.contains(name), "{package}: {name}");
        }
        // Each phase keeps the generated reverse functions of a pullback.
        let reverse = *package == "geometry/smooth-differential";
        assert_eq!(optimization.ops.contains("pullback"), reverse, "{package}");
        assert_eq!(execution.ops.contains("pullback"), reverse, "{package}");
        let expected: BTreeSet<String> = meanings.iter().map(|m| m.to_string()).collect();
        assert_eq!(optimization.meanings, expected, "{package}");
    }
    for source in SOURCES {
        let s = Scratch::empty("midir dump");
        s.write_package("app", source, "");
        let (optimization, execution) =
            dumps(&s.captured("app/Vastitas.toml", CURRENT_PROTOCOL), source);
        assert_eq!(optimization.kind, "program", "{source}");
        assert!(
            optimization.meanings.is_empty() && !execution.terms.contains("invoke"),
            "{source}"
        );
    }
}

#[test]
fn a_dump_accepts_exactly_what_the_llvm_preview_accepts() {
    // A program outside the preview has no dump, with the preview's diagnostic.
    for manifest in [
        "examples/packages/storage/runtime-extents/Vastitas.toml",
        "examples/packages/storage/resource-values/Vastitas.toml",
    ] {
        let wire = captured_wire(
            manifest_command("check", root().join(manifest)),
            CURRENT_PROTOCOL,
        );
        let checked = action(&wire, "llvm-check");
        let dumped = action(&wire, "midir-dump");
        assert_eq!(checked["ok"], false, "{manifest}");
        assert_eq!(dumped["ok"], false, "{manifest}");
        assert_eq!(dumped["diagnostics"], checked["diagnostics"], "{manifest}");
        assert!(dumped.get("midir").is_none(), "{manifest}");
    }
    // A dump is not a request: the kernel reads only the protocol-10 wire.
    let wire = package_wire("numerical/diagonal-metrics");
    let text = action(&wire, "midir-dump")["midir"]["optimization"]
        .as_str()
        .unwrap()
        .to_owned();
    let dump: Value = serde_json::from_str(&text).unwrap();
    let rejected = action(&dump, "midir-dump");
    assert_eq!(rejected["ok"], false);
    assert_eq!(rejected["diagnostics"][0]["code"], "E_PROTOCOL");
}
