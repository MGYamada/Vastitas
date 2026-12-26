import tests.common

/-! The LLVM modules that the kernel prints for representative packages are
pinned byte for byte, for one fixed target. A codegen change is intentional
only when a fixture is regenerated with `VASTITAS_UPDATE_EMIT_FIXTURES=1
lake test -- --file emit_golden` and its diff is reviewed.
`scripts/capture_emit.py` does the same for every example without storing
the output in the repository. -/
namespace Vastitas.Test.EmitGolden

open Lean (Json toJson)
open System (FilePath)

/-- One fixture per codegen profile: the Stage 1 example and the corpus copy
whose entry point also calls the global object and a composite (indexed,
indexed-calls), Stage 2 relative maps, coefficients, points, pairs,
isomorphisms and Cartesian squares (affine-geometry), `relative_view` (the
emit corpus), smooth maps and their equality (smooth-objects), fibers,
tapes and pullbacks (smooth-cotangent), metrics with `flat` and `sharp`
(smooth-metric), and the standard-library differential profile
(stdlib-differential). The generated backward functions of compiled
reverse Core (#623) are pinned for the Stage 3 acceptance program
(smooth-differential), for maps that a branch chooses (reverse-branch),
for sites with several opaque steps (reverse-opaque) and for a tape bound
by `let`, returned or passed to a function (reverse-tape). The
spectral invariants and observations of Stage 5 (#806), with the compiled
reverse Core of the differential of an invariant, are pinned in
spectral-primitives. -/
def CASES : Array (String × String × Nat) := #[
    -- The Stage 1 example observes its result with `show!` (#836).
    ("indexed", "examples/packages/geometry/indexed/Vastitas.toml", currentProtocol),
    ("indexed-calls", "tests/emit_corpus/indexed-calls/Vastitas.toml", currentProtocol),
    ("affine-geometry", "examples/packages/geometry/affine-geometry/Vastitas.toml", currentProtocol),
    ("relative-view", "tests/emit_corpus/relative-view/Vastitas.toml", currentProtocol),
    ("smooth-objects", "examples/packages/geometry/smooth-objects/Vastitas.toml", currentProtocol),
    ("smooth-cotangent", "examples/packages/geometry/smooth-cotangent/Vastitas.toml", currentProtocol),
    ("smooth-metric", "examples/packages/geometry/smooth-metric/Vastitas.toml", currentProtocol),
    ("stdlib-differential", "examples/packages/stdlib/stdlib-differential/Vastitas.toml", currentProtocol),
    ("smooth-differential", "examples/packages/geometry/smooth-differential/Vastitas.toml", currentProtocol),
    ("reverse-branch", "tests/emit_corpus/reverse-branch/Vastitas.toml", currentProtocol),
    ("reverse-opaque", "tests/emit_corpus/reverse-opaque/Vastitas.toml", currentProtocol),
    ("reverse-tape", "tests/emit_corpus/reverse-tape/Vastitas.toml", currentProtocol),
    ("reverse-domain", "tests/emit_corpus/reverse-domain/Vastitas.toml", currentProtocol),
    ("spectral-primitives", "tests/emit_corpus/spectral-primitives/Vastitas.toml", currentProtocol)
  ]

/-- The frame primitives of Stage 4 (#759) in one program: arrays of vectors
and covectors in a constant and a polynomial frame, the matrices of a
smooth map in two pairs of frames, a transition, contraction in frames and
the observations (frame-primitives). `frame_programs_match_the_emit_fixtures`
checks them, apart from `CASES`. -/
def FRAME_CASES : Array (String × String × Nat) :=
  #[("frame-primitives", "tests/emit_corpus/frame-primitives/Vastitas.toml", currentProtocol)]

/-- Every wire operation of an indexed primitive declaration (docs/protocol.md)
with the runtime primitive that its lowering calls. The test checks that the
list names each family of `common::primitive_operations()` once. The kernel
compiles every reverse pass that it can read into Core (#623) and keeps the
lowering of the operation elsewhere: `cotangent_pullback` and `differential`
at a map through an object outside the cotangent family (reverse-domain),
`linearize` and `cotangent_backward` where a function receives the tape
(reverse-tape). An opaque step of a compiled pass calls the primitive of
`cotangent_pullback` as well, so `tests/reverse_core.lean` counts the compiled
and the kept sites of each operation. -/
def WIRE_OPERATIONS : Array (String × String) := #[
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
    -- Arrays in a frame are fibers of the smooth runtime, so the frame
    -- profile reads them with its vector, component, pairing and point test,
    -- and these witnesses are shared with the smooth ops: the bytes of
    -- tests/fixtures/emit/frame-primitives.ll pin which op lowers them.
    -- `frame_encode` and `frame_decode` are witnessed by their tangent
    -- lowering.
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
    ("average_at", "averageAt")
  ]

/-- The `op` of every `primitive` declaration anywhere in a wire request. -/
partial def primitiveOperations (value : Json) (found : IO.Ref (Std.TreeSet String)) : IO Unit := do
  match value with
  | .obj fields =>
    if fields["kind"]? == some (Json.str "primitive") then
      if let some op := fields["binding"]?.bind (·["op"].text?) then
        found.set ((← found.get).insert op)
    fields.valuesArray.forM (fun child => primitiveOperations child found)
  | .arr items => items.forM (fun child => primitiveOperations child found)
  | _ => pure ()

/-- The first byte where two texts differ, with its position and a window of
each side, for a readable failure on the single-line function bodies. -/
def firstDifference (expected : String) (actual : String) : String :=
  let (e, a) := (expected.toUTF8, actual.toUTF8)
  let index := ((e.data.zip a.data).findIdx? fun (x, y) => x != y).getD (min e.size a.size)
  let before := (e.data.extract 0 index).toList.splitOn 10
  let (line, column) := (before.length, (before.getLast?.getD []).length + 1)
  let window := fun (bytes : ByteArray) => Host.lossy (bytes.extract (index - 60) (index + 60))
  s!"byte {index} (line {line}, column {column}):\n  fixture: {(window
      e).quote}\n  actual:  {(window a).quote}"

/-- The wire request of a case, captured from `vastitas check`; it must use
protocol `version`. -/
def request (manifest : String) (version : Nat) : IO Json := do
  capturedWire (← manifestCommand "check" ((← root) / manifest)) version

/-- Lowers each case with the kernel and compares the LLVM module with its
fixture, which `VASTITAS_UPDATE_EMIT_FIXTURES=1` regenerates first. Adds
the primitive ops that the cases declare to `declared` and returns the
runtime primitives that their modules call. -/
def emitAndCompare (cases : Array (String × String × Nat)) (declared : IO.Ref (Std.TreeSet String))
    : IO (Std.TreeSet String) := do
  let regenerate ← regenerateFixture "VASTITAS_UPDATE_EMIT_FIXTURES"
  let mut called := {}
  let mut failures := #[]
  for (name, manifest, version) in cases do
    let wire ← request manifest version
    primitiveOperations wire declared
    let program ← lowered wire
    called := called.insertMany ((← program.primitives program.ir).map (·.name))
    let path := (← root) / s!"tests/fixtures/emit/{name}.ll"
    if regenerate then
      IO.FS.createDirAll (← path.parent.must)
      write path program.ir
    let expected ← read path
    if program.ir != expected then
      failures :=
          failures.push
              s!"{name}: the LLVM module differs from tests/fixtures/emit/{name}.ll at {firstDifference
                  expected program.ir}"
  expect! failures.isEmpty, failures.joined "\n"
  return called

/-- For each op in `declared`, some module calls the primitive of its lowering. -/
def assertWitnessed (declared : Std.TreeSet String) (called : Std.TreeSet String) : IO Unit := do
  for (op, primitive) in WIRE_OPERATIONS do
    expect! !declared.contains op || called.contains primitive,
      s!"no emit fixture lowers {op}: no module calls {primitive}"

@[test] def llvm_modules_match_the_emit_fixtures : IO Unit := do
  prepareStdlibPackage
  let declared ← IO.mkRef {}
  let called ← emitAndCompare CASES declared
  -- `WIRE_OPERATIONS` names each family of the frontend's table once, so a
  -- family added to the table without an entry here fails this assertion,
  -- and the declaration assertion below then requires a fixture for it.
  let mut listed := WIRE_OPERATIONS.map (fun (op, _) => op)
  let table ← Test.primitiveOperations
  let mut families := table.map id
  listed := listed.sorted
  families := families.sorted
  expect! listed == families, "WIRE_OPERATIONS must name each family of the primitive table once"
  -- The cases together declare every wire primitive, and each case lowers
  -- its primitives from an entry point. The declarations are read from the
  -- wire that the frontend sends, so the frame cases count here although
  -- the frame test checks their modules. The modules of `CASES` call the
  -- primitive of each op that they declare. The other ops are the frame ops,
  -- whose primitives the frame test checks.
  let all ← IO.mkRef (← declared.get)
  for (_, manifest, version) in FRAME_CASES do
    primitiveOperations (← request manifest version) all
  let expected := Std.TreeSet.ofArray (WIRE_OPERATIONS.map (fun (op, _) => op))
  expect! (← all.get) == expected, "the emit fixtures must declare every wire operation"
  expect! (expected.filter (!(← declared.get).contains ·)).toArray.all (·.startsWith "frame_")
  assertWitnessed (← declared.get) called

/-- The LLVM modules of the frame cases, and the primitives of the frame ops.
With `llvm_modules_match_the_emit_fixtures`, every wire operation is
lowered by some fixture. -/
@[test] def frame_programs_match_the_emit_fixtures : IO Unit := do
  prepareStdlibPackage
  let declared ← IO.mkRef {}
  let called ← emitAndCompare FRAME_CASES declared
  let frameOps := Std.TreeSet.ofArray ((← Test.primitiveOperations).filter (·.startsWith "frame_"))
  expect! frameOps.size == 13
  for op in frameOps do
    expect! (← declared.get).contains op, s!"no frame case declares {op}"
  assertWitnessed frameOps called

end Vastitas.Test.EmitGolden
