//! The LLVM modules that the kernel prints for representative packages are
//! pinned byte for byte, for one fixed target. A codegen change is intentional
//! only when a fixture is regenerated with `VASTITAS_UPDATE_EMIT_FIXTURES=1
//! cargo test --test emit_golden` and its diff is reviewed.
//! `scripts/capture_emit.py` does the same for every example without storing
//! the output in the repository.
mod common;
use common::{CURRENT_PROTOCOL, captured_wire, lowered, regenerate_fixture, root};
use serde_json::Value;
use std::collections::BTreeSet;
use std::fs;

/// One fixture per codegen profile: the Stage 1 example and the corpus copy
/// whose entry point also calls the global object and a composite (indexed,
/// indexed-calls), Stage 2 relative maps, coefficients, points, pairs,
/// isomorphisms and Cartesian squares (affine-geometry), `relative_view` (the
/// emit corpus), smooth maps and their equality (smooth-objects), fibers,
/// tapes and pullbacks (smooth-cotangent), metrics with `flat` and `sharp`
/// (smooth-metric), and the standard-library differential profile
/// (stdlib-differential). The generated backward functions of compiled
/// reverse Core (#623) are pinned for the Stage 3 acceptance program
/// (smooth-differential), for maps that a branch chooses (reverse-branch),
/// for sites with several opaque steps (reverse-opaque) and for a tape bound
/// by `let`, returned or passed to a function (reverse-tape). The
/// spectral invariants and observations of Stage 5 (#806), with the compiled
/// reverse Core of the differential of an invariant, are pinned in
/// spectral-primitives.
const CASES: &[(&str, &str, u64)] = &[
    // The Stage 1 example observes its result with `show!` (#836).
    (
        "indexed",
        "examples/packages/geometry/indexed/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "indexed-calls",
        "tests/emit_corpus/indexed-calls/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "affine-geometry",
        "examples/packages/geometry/affine-geometry/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "relative-view",
        "tests/emit_corpus/relative-view/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "smooth-objects",
        "examples/packages/geometry/smooth-objects/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "smooth-cotangent",
        "examples/packages/geometry/smooth-cotangent/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "smooth-metric",
        "examples/packages/geometry/smooth-metric/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "stdlib-differential",
        "examples/packages/stdlib/stdlib-differential/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "smooth-differential",
        "examples/packages/geometry/smooth-differential/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "reverse-branch",
        "tests/emit_corpus/reverse-branch/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "reverse-opaque",
        "tests/emit_corpus/reverse-opaque/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "reverse-tape",
        "tests/emit_corpus/reverse-tape/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "reverse-domain",
        "tests/emit_corpus/reverse-domain/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
    (
        "spectral-primitives",
        "tests/emit_corpus/spectral-primitives/Vastitas.toml",
        CURRENT_PROTOCOL,
    ),
];

/// The frame primitives of Stage 4 (#759) in one program: arrays of vectors
/// and covectors in a constant and a polynomial frame, the matrices of a
/// smooth map in two pairs of frames, a transition, contraction in frames and
/// the observations (frame-primitives). `frame_programs_match_the_emit_fixtures`
/// checks them, apart from `CASES`.
const FRAME_CASES: &[(&str, &str, u64)] = &[(
    "frame-primitives",
    "tests/emit_corpus/frame-primitives/Vastitas.toml",
    CURRENT_PROTOCOL,
)];

/// Every wire operation of an indexed primitive declaration (docs/protocol.md)
/// with the runtime primitive that its lowering calls. The test checks that the
/// list names each family of `common::primitive_operations()` once. The kernel
/// compiles every reverse pass that it can read into Core (#623) and keeps the
/// lowering of the operation elsewhere: `cotangent_pullback` and `differential`
/// at a map through an object outside the cotangent family (reverse-domain),
/// `linearize` and `cotangent_backward` where a function receives the tape
/// (reverse-tape). An opaque step of a compiled pass calls the primitive of
/// `cotangent_pullback` as well, so `tests/reverse_core.rs` counts the compiled
/// and the kept sites of each operation.
const WIRE_OPERATIONS: &[(&str, &str)] = &[
    ("descriptor", "descriptor"),
    ("global", "baseObject"),
    ("origin", "origin"),
    ("identity", "identity"),
    ("dim", "dimension"),
    ("compose", "compose"),
    ("apply", "apply"),
    ("relative_compose", "relativeCompose"),
    ("relative_view", "relativeView"),
    ("relative_equal", "relativeEqual"),
    ("relative_coefficient", "relativeCoefficient"),
    ("relative_int_point", "relativeIntPoint"),
    ("relative_pair", "relativePair"),
    ("smooth_compose", "smoothCompose"),
    ("smooth_equal", "smoothEqual"),
    ("smooth_composite", "smoothComposite"),
    ("smooth_int_point", "smoothIntPoint"),
    ("fiber_vector", "fiberVector"),
    ("fiber_at", "fiberAt"),
    ("fiber_equal", "fiberEqual"),
    ("fiber_component", "fiberComponent"),
    ("fiber_pairing", "fiberPairing"),
    ("cotangent_pullback", "pullback saved"),
    ("differential", "differential"),
    ("linearize", "linearize"),
    ("cotangent_backward", "backward"),
    ("flat", "transform"),
    ("sharp", "transform"),
    // Arrays in a frame are fibers of the smooth runtime, so the frame
    // profile reads them with its vector, component, pairing and point test,
    // and these witnesses are shared with the smooth ops: the bytes of
    // tests/fixtures/emit/frame-primitives.ll pin which op lowers them.
    // `frame_encode` and `frame_decode` are witnessed by their tangent
    // lowering.
    ("frame_encode", "frameEncode vector"),
    ("frame_decode", "frameDecode vector"),
    ("frame_vector", "fiberVector"),
    ("frame_matrix", "frameMatrix"),
    ("frame_transition", "frameTransition"),
    ("frame_apply", "frameApply"),
    ("frame_coapply", "frameCoapply"),
    ("frame_compose", "frameCompose"),
    ("frame_pairing", "fiberPairing"),
    ("frame_component", "fiberComponent"),
    ("frame_entry", "frameEntry"),
    ("frame_equal", "frameEqual"),
    ("frame_at", "fiberAt"),
    ("annihilates", "annihilates"),
    ("action_entry", "actionEntry"),
    ("on_branch", "onBranch"),
    ("branch_differential", "branchDifferential"),
    ("branch_projector", "branchProjector"),
    ("average_at", "averageAt"),
];

/// The `op` of every `primitive` declaration anywhere in a wire request.
fn primitive_operations(value: &Value, found: &mut BTreeSet<String>) {
    match value {
        Value::Object(fields) => {
            if fields.get("kind") == Some(&Value::String("primitive".into()))
                && let Some(op) = fields.get("binding").and_then(|b| b["op"].as_str())
            {
                found.insert(op.to_owned());
            }
            fields
                .values()
                .for_each(|child| primitive_operations(child, found));
        }
        Value::Array(items) => items
            .iter()
            .for_each(|child| primitive_operations(child, found)),
        _ => {}
    }
}

/// The first byte where two texts differ, with its position and a window of
/// each side, for a readable failure on the single-line function bodies.
fn first_difference(expected: &str, actual: &str) -> String {
    let (e, a) = (expected.as_bytes(), actual.as_bytes());
    let index = e
        .iter()
        .zip(a)
        .position(|(x, y)| x != y)
        .unwrap_or(e.len().min(a.len()));
    let line = e[..index].iter().filter(|&&byte| byte == b'\n').count() + 1;
    let column = index
        - e[..index]
            .iter()
            .rposition(|&byte| byte == b'\n')
            .map_or(0, |p| p + 1)
        + 1;
    let window = |bytes: &[u8]| {
        let start = index.saturating_sub(60);
        let end = (index + 60).min(bytes.len());
        String::from_utf8_lossy(&bytes[start..end]).into_owned()
    };
    format!(
        "byte {index} (line {line}, column {column}):\n  fixture: {:?}\n  actual:  {:?}",
        window(e),
        window(a)
    )
}

/// The wire request of a case, captured from `vastitas check`; it must use
/// protocol `version`.
fn request(manifest: &str, version: u64) -> Value {
    captured_wire(
        common::manifest_command("check", root().join(manifest)),
        version,
    )
}

/// Lowers each case with the kernel and compares the LLVM module with its
/// fixture, which `VASTITAS_UPDATE_EMIT_FIXTURES=1` regenerates first. Adds
/// the primitive ops that the cases declare to `declared` and returns the
/// runtime primitives that their modules call.
fn emit_and_compare(
    cases: &[(&str, &str, u64)],
    declared: &mut BTreeSet<String>,
) -> BTreeSet<&'static str> {
    let regenerate = regenerate_fixture("VASTITAS_UPDATE_EMIT_FIXTURES");
    let mut called = BTreeSet::new();
    let mut failures = Vec::new();
    for (name, manifest, version) in cases {
        let wire = request(manifest, *version);
        primitive_operations(&wire, declared);
        let program = lowered(&wire);
        called.extend(program.primitives(&program.ir).iter().map(|call| call.name));
        let path = root().join(format!("tests/fixtures/emit/{name}.ll"));
        if regenerate {
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, &program.ir).unwrap();
        }
        let expected = fs::read_to_string(&path)
            .unwrap_or_else(|_| panic!("{name}: regenerate the emit fixtures as documented"));
        if program.ir != expected {
            failures.push(format!(
                "{name}: the LLVM module differs from tests/fixtures/emit/{name}.ll at {}",
                first_difference(&expected, &program.ir)
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    called
}

/// For each op in `declared`, some module calls the primitive of its lowering.
fn assert_witnessed(declared: &BTreeSet<String>, called: &BTreeSet<&str>) {
    for (op, primitive) in WIRE_OPERATIONS {
        assert!(
            !declared.contains(*op) || called.contains(primitive),
            "no emit fixture lowers {op}: no module calls {primitive}"
        );
    }
}

#[test]
fn llvm_modules_match_the_emit_fixtures() {
    common::prepare_stdlib_package();
    let mut declared = BTreeSet::new();
    let called = emit_and_compare(CASES, &mut declared);
    // `WIRE_OPERATIONS` names each family of the frontend's table once, so a
    // family added to the table without an entry here fails this assertion,
    // and the declaration assertion below then requires a fixture for it.
    let mut listed: Vec<&str> = WIRE_OPERATIONS.iter().map(|(op, _)| *op).collect();
    let table = common::primitive_operations();
    let mut families: Vec<&str> = table.iter().map(String::as_str).collect();
    listed.sort_unstable();
    families.sort_unstable();
    assert_eq!(
        listed, families,
        "WIRE_OPERATIONS must name each family of the primitive table once"
    );
    // The cases together declare every wire primitive, and each case lowers
    // its primitives from an entry point. The declarations are read from the
    // wire that the frontend sends, so the frame cases count here although
    // the frame test checks their modules. The modules of `CASES` call the
    // primitive of each op that they declare. The other ops are the frame ops,
    // whose primitives the frame test checks.
    let mut all = declared.clone();
    for (_, manifest, version) in FRAME_CASES {
        primitive_operations(&request(manifest, *version), &mut all);
    }
    let expected: BTreeSet<String> = WIRE_OPERATIONS
        .iter()
        .map(|(op, _)| (*op).to_owned())
        .collect();
    assert_eq!(
        all, expected,
        "the emit fixtures must declare every wire operation"
    );
    assert!(
        expected
            .difference(&declared)
            .all(|op| op.starts_with("frame_"))
    );
    assert_witnessed(&declared, &called);
}

/// The LLVM modules of the frame cases, and the primitives of the frame ops.
/// With `llvm_modules_match_the_emit_fixtures`, every wire operation is
/// lowered by some fixture.
#[test]
fn frame_programs_match_the_emit_fixtures() {
    common::prepare_stdlib_package();
    let mut declared = BTreeSet::new();
    let called = emit_and_compare(FRAME_CASES, &mut declared);
    let frame_ops: BTreeSet<String> = common::primitive_operations()
        .into_iter()
        .filter(|op| op.starts_with("frame_"))
        .collect();
    assert_eq!(frame_ops.len(), 13);
    for op in &frame_ops {
        assert!(declared.contains(op), "no frame case declares {op}");
    }
    assert_witnessed(&frame_ops, &called);
}
