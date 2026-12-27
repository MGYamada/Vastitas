import tests.common

/-! Physical indexed definitions through protocol 10. -/
namespace Vastitas.Test.IndexedDefinitionSource

open Lean (Json toJson)
open System (FilePath)

def ROOT : String := "mod defs;
indexed implementation Local(defs::MarkA, linear_descriptor(defs::BaseA, real)) capabilities();
indexed classification Choice {
    parents(defs::RootA, defs::RootB,);
    domain(defs::GridA, defs::GridB,);
};
fn main() -> Int { 10 }
"

def DEFINITIONS : String := "pub indexed marker MarkA;
pub indexed marker MarkB;
pub indexed marker Complex;
pub indexed implementation GridA(MarkA, affine_descriptor) capabilities(origin, dim,);
pub indexed implementation GridB(MarkA, affine_descriptor) capabilities();
pub indexed implementation Scalar(MarkA, scalar_base(scheme, real)) capabilities();
pub indexed global BaseA(Scalar);
pub indexed global BaseB(Scalar);
pub indexed implementation CScalar(Complex, scalar_base(scheme, complex)) capabilities();
pub indexed implementation Smooth(MarkA, smooth_affine) capabilities();
pub indexed implementation Presented(MarkA, presented_affine(rational)) capabilities();
pub indexed classification RootA { parents(); domain(GridA, GridB); };
pub indexed classification RootB { parents(); domain(GridB, GridA); };
"

def FAMILIES : String := "pub indexed classification Chart { parents(); domain(Smooth); };
pub indexed family FrameA(object(Chart)) = frame constraints(canonical(0 ));
pub indexed family FrameB(object(Chart)) = frame constraints(canonical(0 ));
pub indexed family Coordinates(frame(FrameA ),) = frame_vector  ;
pub indexed family Dual(frame(FrameA)) = frame_covector constraints( );
pub indexed family Maps(frame(FrameA), frame(FrameB)) = frame_map;
pub indexed family Empty() = token constraints();
"

def PROFILE_FAMILY : String :=
  "indexed family Profile(domain, marker, natural, object(defs::RootA), object(defs::RootB),)
    = token constraints(over(3,1), same_object(3,4), same_base(4,3), structural(3,4), canonical(3),);
"

def TENSOR_FIXTURE : String := "llvm/fixtures/tensor-column"

def PROFILE : IO String := read "llvm/fixtures/tensor-column/src/profiles/mod.vast"

def PRODUCT : IO String := read "llvm/fixtures/tensor-column/src/product/mod.vast"

def METRIC_FRAME_DEFINITIONS : IO String := read "tests/fixtures/metric-frame-source.vast"

def request (s : Scratch) (root : String) (definitions : String) : IO Json := do
  s.writePackage "app" root ""
  discard <| s.write "app/defs.vast" definitions
  s.captured "app/Vastitas.toml" currentProtocol

def fileMut (wire : Place) (name : String) : IO Place := do
  (← (← wire["root_source"]["files"].items).findM?
      (fun f => do return (← (← f["path"].get).text).endsWith name)).must

def declMut (wire : Place) (name : String) : IO Place := do
  (← (← (← wire["packages"][0]["modules"].items).flatMapM
          (fun m => m["indexed_declarations"].items)).findM?
      (fun d => do return (← d["name"].get) == Json.str name)).must

def assertPhysicalRejection (wire : Json) (beforeToken : String) : IO Unit := do
  let line := (beforeToken.toUTF8.data.filter (fun c => c == 10)).size + 1
  let column := (← (beforeToken.pieces '\n').back?.must).characters.size + 1
  for args in #[
    #["check"],
    #["check-entry"],
    #["function-revision"],
    #["llvm-check", llvmTriple, llvmLayout],
    #["llvm-build", llvmTriple, llvmLayout]] do
    let result ← kernelWithArgs wire args
    assertWireRejected result "E_MODULE_SOURCE"
    let span := result["diagnostics"][0]["span"]
    expect! (span["line"].nat?, span["column"].nat?) == (some line, some column),
      s!"{result.compress}"
    expect! (result.get? "llvm").isNone && (result.get? "function_revision").isNone

def assertFolded (wire : Json) : IO Unit := do
  let checked ← kernelWithArgs wire #["llvm-check", llvmTriple, llvmLayout]
  expect! checked["ok"] == true, s!"{checked.compress}"
  expect! checked["llvm"]["ir"] == (← read "llvm/src/folded-arithmetic.ll")

@[test] def implementation_and_classification_edits_bind_the_source_revision_and_complete_bytes : IO Unit := do
  let s ← Scratch.empty "indexed definition source"
  let original ← request s ROOT DEFINITIONS
  let revision := (← kernelWithArgs original #["function-revision"])["function_revision"]
  expect! revision.isObject, s!"{revision.compress}"
  assertFolded original
  for (file, from', to, token) in #[
    ("defs.vast", "GridA(MarkA", "GridA(MarkB", "MarkB"),
    ("defs.vast", "origin, dim,", "dim, origin,", "dim"),
    ("defs.vast", "scalar_base(scheme, real)", "scalar_base(smooth, real)", "smooth"),
    ("main.vast", "linear_descriptor(defs::BaseA", "linear_descriptor(defs::BaseB", "defs::BaseB"),
    ("main.vast",
     "parents(defs::RootA, defs::RootB,)",
     "parents(defs::RootB, defs::RootA,)",
     "defs::RootB"),
    ("main.vast",
     "domain(defs::GridA, defs::GridB,)",
     "domain(defs::GridB, defs::GridA,)",
     "defs::GridB")] do
    let isRoot := file == "main.vast"
    let source := if isRoot then ROOT else DEFINITIONS
    let edited ← checkedReplace source from' to
    expect! source.utf8ByteSize == edited.utf8ByteSize
    let changed ← if isRoot then
        request s edited DEFINITIONS
      else
        request s ROOT edited
    assertFolded changed
    let replay ← Place.of changed
    replay["expected_function_revision"].set revision
    let rejected ← kernelWithArgs (← replay.get) #["llvm-check", llvmTriple, llvmLayout]
    assertWireRejected rejected "E_FUNCTION_REVISION"
    expect! (rejected.get? "llvm").isNone
    let stale ← Place.of original
    stale["root_source"].set changed["root_source"]
    let offset := (← (source.offset? from').must) + (← (to.offset? token).must)
    let prefix' := edited.cut 0 offset
    assertPhysicalRejection (← stale.get) prefix'

@[test] def a_dependency_alias_resolves_definition_fields_in_their_declaring_package : IO Unit := do
  let s ← Scratch.empty "indexed definition dependency owner"
  s.writePackage "owner" DEFINITIONS ""
  let app ← (ROOT.after? "mod defs;\n").must
  s.writePackage "app" app "defs={path='../owner'}"
  let original ← s.captured "app/Vastitas.toml" currentProtocol
  let reordered ← checkedReplace DEFINITIONS "domain(GridA, GridB);" "domain(GridB, GridA);"
  s.writePackage "owner" reordered ""
  let edited ← s.captured "app/Vastitas.toml" currentProtocol
  assertFolded original
  assertFolded edited
  let stale ← Place.of original
  stale["root_source"].set edited["root_source"]
  let start := (← (reordered.offset? "domain(GridB, GridA);").must) + "domain(".utf8ByteSize
  assertPhysicalRejection (← stale.get) (reordered.cut 0 start)

@[test] def scalar_and_affine_representation_tokens_and_reference_spans_are_checked : IO Unit := do
  let s ← Scratch.empty "indexed definition operands"
  let original ← request s ROOT DEFINITIONS
  for (from', to, bad) in #[
    ("scalar_base(scheme, complex)", "scalar_base(scheme, complez)", "complez"),
    ("smooth_affine", "smooth_affinx", "smooth_affinx"),
    ("presented_affine(rational)", "presented_affine(national)", "national"),
    ("affine_descriptor) capabilities(origin",
     "afine_descriptor ) capabilities(origin",
     "afine_descriptor")] do
    let edited ← checkedReplace DEFINITIONS from' to
    expect! edited.utf8ByteSize == DEFINITIONS.utf8ByteSize
    let stale ← Place.of original
    (← fileMut stale "defs.vast")["text"].set (toJson edited)
    let prefix' := edited.cut 0 (← (edited.offset? bad).must)
    assertPhysicalRejection (← stale.get) prefix'
  for (name, pointer, physical) in #[
    ("Local", "/marker/span", "defs::MarkA"),
    ("Local", "/representation/linear_descriptor/base/span", "defs::BaseA"),
    ("Choice", "/parents/1/span", "defs::RootB"),
    ("Choice", "/domain/1/span", "defs::GridB")] do
    let stale ← Place.of original
    let span ← (← declMut stale name).pointer pointer
    let col ← (← span["column"].get).nat
    span["column"].set (toJson (col + 1))
    let prefix' := ROOT.cut 0 (← (ROOT.offset? physical).must)
    assertPhysicalRejection (← stale.get) prefix'

@[test] def ordered_family_parameters_constraints_and_representation_bind_the_revision : IO Unit := do
  let s ← Scratch.empty "indexed family definition"
  let root := s!"{ROOT}{PROFILE_FAMILY}"
  let defs := s!"{DEFINITIONS}{FAMILIES}"
  let original ← request s root defs
  assertFolded original
  let rev := (← kernelWithArgs original #["function-revision"])["function_revision"]
  expect! rev.isObject
  for (inRoot, from', to, firstDifference) in #[
    (true, "domain, marker, natural", "natural, marker, domain", "natural"),
    (true, "object(defs::RootA)", "object(defs::RootB)", "defs::RootB"),
    (true, "same_object(3,4)", "same_object(4,3)", "4"),
    (true, "same_base(4,3), structural(3,4)", "structural(3,4), same_base(4,3)", "structural"),
    (false, "Coordinates(frame(FrameA ", "Coordinates(frame(FrameB ", "FrameB"),
    (false, "= frame_vector  ;", "= frame_covector;", "frame_covector")] do
    let source := if inRoot then root else defs
    let edited ← checkedReplace source from' to
    let changed ← if inRoot then
        request s edited defs
      else
        request s root edited
    assertFolded changed
    let stale ← Place.of original
    stale["root_source"].set changed["root_source"]
    let offset := (← (edited.offset? to).must) + (← (to.offset? firstDifference).must)
    assertPhysicalRejection (← stale.get) (edited.cut 0 offset)
    let replay ← Place.of changed
    replay["expected_function_revision"].set rev
    assertWireRejected (← kernelWithArgs (← replay.get) #["llvm-check", llvmTriple, llvmLayout])
        "E_FUNCTION_REVISION"

@[test] def family_replay_checks_empty_lists_nested_punctuation_and_decimal_slots : IO Unit := do
  let s ← Scratch.empty "indexed family grammar"
  let padded := s!"{"0".times 70}0"
  let defs :=
      s!"{DEFINITIONS}{FAMILIES}pub indexed family Long(object(RootA)) = token constraints(canonical({padded}));\n"
  let original ← request s ROOT defs
  assertFolded original
  for (from', to, token) in #[
    ("= token constraints();", "= token              ;", ";"),
    (" constraints( );", " constraints(,);", ","),
    ("frame(FrameA ),)", "frame(FrameA,),)", ","),
    ("canonical(0 ));", "canonical(0,));", ",")] do
    let start ← (defs.offset? from').must
    let edited := defs.replaceFirst from' to
    let stale ← Place.of original
    (← fileMut stale "defs.vast")["text"].set (toJson edited)
    assertPhysicalRejection (← stale.get) (edited.cut 0 (start + (← (to.offset? token).must)))
  let stale ← Place.of original
  let edited ← checkedReplace defs padded s!"{"0".times 70}1"
  (← fileMut stale "defs.vast")["text"].set (toJson edited)
  assertPhysicalRejection (← stale.get) (edited.cut 0 (← (defs.offset? padded).must))

@[test] def the_written_index_kinds_check_an_uncalled_function_signature : IO Unit := do
  let package := "examples/packages/geometry/indexed-objects"
  let s ← examplePackage "indexed family signature" package #[]
  success (← s.checkManifest "Vastitas.toml")
  let shapes ← read "examples/packages/geometry/indexed-objects/shapes.vast"
  let swapped ← checkedReplace shapes "object(Shape), marker, natural"
      "object(Shape), natural, marker"
  discard <| s.write "shapes.vast" (← checkedReplace swapped "over(0, 1)" "over(0, 2)")
  let result ← s.checkManifest "Vastitas.toml"
  let diagnostics ← expectCode result "E_TYPE"
  expect! diagnostics.contains "main.vast", diagnostics
  let main ← read "examples/packages/geometry/indexed-objects/main.vast"
  discard <| s.write "main.vast"
      (← checkedReplace main "Label<X, shapes::RationalBase, 7>" "Label<X, 7, shapes::RationalBase>")
  success (← s.checkManifest "Vastitas.toml")

@[test] def package_cases_replay_witness_types_and_ordered_bound_fields : IO Unit := do
  let s ← Scratch.empty "indexed package case source"
  let declarations := "
indexed family Entry(domain, marker, natural, object(defs::RootA), object(defs::Scalar)) = token constraints();
indexed family Empty() = token constraints();
indexed package Hidden {
    case(defs::RootA, defs::MarkA) {
        Entry(domain(defs::RootA), marker(defs::MarkA), 00018446744073709551616, witness, global(defs::BaseA),);
        Empty();
    }
    case(defs::RootB, defs::MarkA) { }
};
"
  let root := s!"{ROOT}{declarations}"
  let original ← request s root DEFINITIONS
  assertFolded original
  let revision := (← kernelWithArgs original #["function-revision"])["function_revision"]
  expect! revision.isObject
  for (from', to, token) in #[
    ("case(defs::RootA", "case(defs::RootB", "defs::RootB"),
    ("defs::MarkA) { }", "defs::MarkB) { }", "defs::MarkB"),
    ("Entry(domain(", "Empty(domain(", "Empty"),
    ("domain(defs::RootA)", "marker(defs::RootA)", "marker"),
    ("marker(defs::MarkA)", "marker(defs::MarkB)", "defs::MarkB"),
    ("00018446744073709551616", "00018446744073709551617", "00018446744073709551617"),
    ("witness, global", "unknown, global", "unknown"),
    ("global(defs::BaseA)", "global(defs::BaseB)", "defs::BaseB"),
    ("Empty();", "Empty(,)", ",")] do
    let edited ← checkedReplace root from' to
    let stale ← Place.of original
    stale["root_source"]["text"].set (toJson edited)
    let offset := (← (root.offset? from').must) + (← (to.offset? token).must)
    assertPhysicalRejection (← stale.get) (edited.cut 0 offset)
  let changed ← Place.of (← request s
      (← checkedReplace root "global(defs::BaseA)" "global(defs::BaseB)") DEFINITIONS)
  assertFolded (← changed.get)
  changed["expected_function_revision"].set revision
  assertWireRejected (← kernelWithArgs (← changed.get) #["llvm-check", llvmTriple, llvmLayout])
      "E_FUNCTION_REVISION"
  let moved ← Place.of original
  let case := (← declMut moved "Hidden")["cases"][0]
  case["fields"][0]["indices"][0]["declaration"]["span"].set
      (← case["witness_type"]["domain"]["span"].get)
  let field ← (root.offset? "Entry(domain(defs::RootA)").must
  assertPhysicalRejection (← moved.get) (root.cut 0 (field + "Entry(domain(".utf8ByteSize))
  let reversed ← Place.of original
  (← declMut reversed "Hidden")["cases"].swap 0 1
  let case ← (root.offset? "case(defs::RootA").must
  assertPhysicalRejection (← reversed.get) (root.cut 0 (case + "case(".utf8ByteSize))
  let swapped ← Place.of original
  (← declMut swapped "Hidden")["cases"][0]["fields"].swap 0 1
  assertPhysicalRejection (← swapped.get) (root.cut 0 field)

@[test] def an_uncalled_pack_body_requires_the_written_field_index : IO Unit := do
  let s ← Scratch.empty "indexed package payload"
  let root := "mod defs;
indexed family Tag(natural) = token constraints();
indexed package Tagged { case(defs::GridA, defs::MarkA) { Tag(7); } };
fn wrap(X: Object<defs::GridA, defs::MarkA>, t: Tag<7>) -> Tagged<defs::GridA, defs::MarkA> {
    pack Tagged<defs::GridA, defs::MarkA> { witness: X, fields: [t] }
}
fn main() -> Int { 10 }"
  s.writePackage "app" root ""
  discard <| s.write "app/defs.vast" DEFINITIONS
  success (← s.checkManifest "app/Vastitas.toml")
  let changed ← checkedReplace root "Tag(7);" "Tag(8);"
  discard <| s.write "app/main.vast" changed
  let output ← s.checkManifest "app/Vastitas.toml"
  let diagnostic ← expectCode output "E_ENDPOINT"
  expect! diagnostic.contains "main.vast:5:5" && diagnostic.contains "Tag<7>", diagnostic
  discard <| s.write "app/main.vast" (← checkedReplace changed "t: Tag<7>" "t: Tag<8>")
  success (← s.checkManifest "app/Vastitas.toml")

@[test] def every_registered_primitive_has_a_physical_program_accepted_by_the_public_checker : IO Unit := do
  let mut observed : Std.TreeSet String := {}
  for package in #[
    "examples/packages/geometry/frames",
    "stdlib/src/geometry",
    "tests/emit_corpus/spectral-primitives",
    "examples/packages/stdlib/stdlib-affine",
    "examples/packages/geometry/smooth-cotangent"] do
    let manifest := (← root) / package / "Vastitas.toml"
    let wire ← capturedWire (← manifestCommand "check" manifest) currentProtocol
    let reply ← kernelWithArgs wire #["check"]
    expect! reply["ok"] == true, s!"{package}: {reply.compress}"
    for package in ← wire["packages"].items do
      for module in ← package["modules"].items do
        let some declarations := module.get? "indexed_declarations" | continue
        for d in ← declarations.items do
          if d["kind"] == "primitive" then
            observed := observed.insert (← d["binding"]["op"].text)
  let registry ← primitiveOperations
  expect! observed == Std.TreeSet.ofArray registry

@[test] def a_primitive_binds_its_qualified_argument_and_revision_even_when_unused : IO Unit := do
  let s ← Scratch.empty "indexed primitive source"
  let root := s!"{ROOT}indexed primitive base = descriptor(defs::GridA);\n"
  let changed ← checkedReplace root "descriptor(defs::GridA)" "descriptor(defs::GridB)"
  let original ← request s root DEFINITIONS
  let current ← Place.of (← request s changed DEFINITIONS)
  for wire in #[original, (← current.get)] do
    assertFolded wire
  current["expected_function_revision"].set
      (← kernelWithArgs original #["function-revision"])["function_revision"]
  assertWireRejected (← kernelWithArgs (← current.get) #["llvm-check", llvmTriple, llvmLayout])
      "E_FUNCTION_REVISION"
  let stale ← Place.of original
  stale["root_source"].set (← current["root_source"].get)
  assertPhysicalRejection (← stale.get) (changed.cut 0 (← (changed.lastOffset? "defs::GridB").must))
  let forged ← Place.of original
  let path := (← declMut forged "base")["binding"]["implementation"]["span"]
  path["end"].set (toJson ((← (← path["end"].get).nat) - 1))
  assertPhysicalRejection (← forged.get) (root.cut 0 (← (root.lastOffset? "defs::GridA").must))

@[test] def a_written_frame_component_selects_the_executed_coordinate : IO Unit := do
  let s ← examplePackage "primitive frame coordinate" "examples/packages/geometry/frames" #[]
  let declarations :=
      (← ((← read "examples/packages/geometry/frames/src/main.vast").splitOnce?
          "fn main() -> Int {").must).1
  let source :=
      s!"{declarations}fn main() -> Int \{ pair_first(first(in_b(plane_at(1, 2), 7, 19))) }\n"
  discard <| s.write "src/main.vast" source
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 7
  let wire ← s.captured "Vastitas.toml" currentProtocol
  let from' := "primitive first = frame_component(Coords, 0)"
  let changed ← checkedReplace source from' "primitive first = frame_component(Coords, 1)"
  let index := (← (source.offset? from').must) + (← (from'.offset? '0').must)
  let stale ← Place.of wire
  stale["root_source"]["text"].set (toJson changed)
  assertPhysicalRejection (← stale.get) (source.cut 0 index)
  discard <| s.write "src/main.vast" changed
  expect! (← s.checkBuildAndRun "Vastitas.toml") == exits 19
  -- Padded values still count every decimal digit against the frontend bound.
  let padded ← checkedReplace source from' (from'.replace "0" s!"{" ".times 64}0")
  discard <| s.write "src/main.vast" padded
  let wire ← Place.of (← s.captured "Vastitas.toml" currentProtocol)
  expect! (← kernelWithArgs (← wire.get) #["check"])["ok"] == true
  wire["root_source"]["text"].set (toJson (padded.replaceFirst s!"{" ".times 64}0" ("0".times 65)))
  assertPhysicalRejection (← wire.get) (padded.cut 0 index)

@[test] def primitive_selectors_coordinates_polynomials_and_pullback_modes_replay : IO Unit := do
  for (package, file, from', to, token) in #[
    ("frames",
     "main.vast",
     "flat(Tangent, Cotangent, using = Skew)",
     "flat(Tangent, Cotangent, other = Skew)",
     "other"),
    ("frames", "main.vast", "source = b, target = l", "source = c, target = l", "c,"),
    ("frames", "profile.vast", "Cotangent, saved)", "Cotangent, saves)", "saves"),
    ("affine-geometry", "main.vast", "DS, Fiber, X::x, e", "DS, Fiber, X::y, e", "X::y"),
    ("affine-geometry", "main.vast", "DS, Fiber, X::x, e", "DS, Fiber, X::x, x", "x)"),
    ("spectral-observations",
     "main.vast",
     "spectrum = STwoI, element = t - 2, f1, f2",
     "spectrum = STwoI, element = t + 2, f1, f2",
     "t + 2"),
    ("spectral-observations",
     "main.vast",
     "p12 = branch_projector(Smooth, Line, branch = B, e1, e2)",
     "p12 = branch_projector(Smooth, Line, branch = B, e1, e1)",
     "e1)"),
    ("indexed-objects", "shapes.vast", "dim((Measured, RationalBase))", "dim((Measured, QP))", "QP")] do
    let manifest := (← root) / "examples/packages/geometry" / package / "Vastitas.toml"
    let wire ← Place.of (← capturedWire (← manifestCommand "check" manifest) currentProtocol)
    let isRoot := file == "main.vast"
    let field ← if isRoot then pure wire["root_source"]["text"] else pure (← fileMut wire file)["text"]
    let source ← (← field.get).text
    let offset ← (source.offset? from').must
    let edited := source.replaceFirst from' to
    let pos := offset + (← ((edited.cut offset).offset? token).must)
    field.set (toJson edited)
    assertPhysicalRejection (← wire.get) (edited.cut 0 pos)

def realProfile : IO String := do
  checkedReplace (← PROFILE)
      "ComplexSmooth(ComplexCoefficients, linear_descriptor(SmoothBase, complex))"
      "ComplexSmooth(RealCoefficients, linear_descriptor(SmoothBase, real))"

def realProduct : IO String := do
  return ((((← PRODUCT).replace "F32<CC>" "F32<RR>").replace "complex32(1,2)"
                  "f32_bits(1065353216)").replace "complex32(3,-4)" "f32_bits(1077936128)").replace
          "complex32(33,6)" "f32_bits(1091567616)"

@[test] def used_linear_implementation_and_tensor_buffers_agree_on_the_gemm_abi : IO Unit := do
  let s ← examplePackage "physical implementation in a tensor contraction" TENSOR_FIXTURE #[]
  let preview := fun () => do
    (← s.command
                "check" "Vastitas.toml").args
            #["--llvm-preview", "--target-triple", llvmTriple, "--data-layout", llvmLayout]
        |>.output
  let original ← preview ()
  success original
  expect! original.stdout == (← IO.FS.readBinFile "llvm/src/tensor-column.ll")
  discard <| s.write "src/profiles/mod.vast" (← realProfile)
  let mismatched ← preview ()
  discard <| expectCode mismatched "E_TENSOR"
  expect! mismatched.stdout.isEmpty
  discard <| s.write "src/product/mod.vast" (← realProduct)
  let real ← preview ()
  success real
  for (output, tag) in #[(original, "3"), (real, "2")] do
    let text ← utf8 output.stdout
    let calls :=
        text.textLines.filterMap (·.splitOnce? "call i32 @vq_storage_gemm(ptr %arena, i64 ")
    expect! ((← calls[0]?.must).2.pieces ',')[0]? == some tag
    expect! calls.size == 1

@[test ignore "requires pinned sequential LP64 OpenBLAS"]
def native_cells_follow_the_written_linear_implementation : IO Unit := do
  let s ← examplePackage "native physical tensor representation" TENSOR_FIXTURE #[]
  let realProfile ← realProfile
  let realProduct ← realProduct
  let options ← numericalBuildOptions
  let check := fun (backend : Array String) => do
    for (profile, product, expected, wrong, observed) in #[
      ((← PROFILE),
       (← PRODUCT),
       "complex32(33,6)",
       "complex32(33,0)",
       "complex32_bits(1107558400, 1086324736)"),
      (realProfile, realProduct, "f32_bits(1091567616)", "f32_bits(0)", "f32_bits(1091567616)")] do
      discard <| s.write "src/profiles/mod.vast" profile
      let bad ← checkedReplace product s!"expect(r,1,0,{expected})" s!"expect(r,1,0,{wrong})"
      for (source, status) in #[(product, 0), (bad, 1)] do
        discard <| s.write "src/product/mod.vast" source
        success
            (← (← s.command "build" "Vastitas.toml").args backend
                |>.args options
                |>.args #["-o", "product"]
                |>.output)
        let output ← (Command.new (s.path / "product")).output
        expect! output.code == some status, s!"{repr output}"
        if status == 1 then
          discard <| expectCode output "E_NATIVE_EXPECT"
          let message := output.err
          expect! message.contains s!"cell (1, 0): holds {observed}", message
  check #[]
  check #["--llvm-preview"]

@[test] def metric_evidence_and_frame_declarations_replay_all_physical_operands : IO Unit := do
  let s ← Scratch.empty "physical metric and frame declarations"
  let root := "mod defs;\nfn main() -> Int { 10 }\n"
  let original ← request s root (← METRIC_FRAME_DEFINITIONS)
  assertFolded original
  for (from', to, token) in #[
    ("gram((2,", "gram((3,", "3"),
    ("Written: G<Plane>", "Written: G<Other>", "Other"),
    ("= riemannian(", "= ritmannian(", "ritmannian"),
    ("nondegenerate(Written)", "nondegenerate(WrittEn)", "WrittEn"),
    ("(x, 1,)", "(y, 1,)", "y"),
    ("(-x, 1,)", "(-y, 1,)", "-y"),
    ("= coordinates", "= coordimates", "coordimates")] do
    let offset ← ((← METRIC_FRAME_DEFINITIONS).offset? from').must
    let edit ← checkedReplace (← METRIC_FRAME_DEFINITIONS) from' to
    let start := offset + (← (to.offset? token).must)
    let stale ← Place.of original
    (← fileMut stale "defs.vast")["text"].set (toJson edit)
    assertPhysicalRejection (← stale.get) (edit.cut 0 start)
  let old ← kernelWithArgs original #["function-revision"]
  let changed ← checkedReplace (← METRIC_FRAME_DEFINITIONS) "gram((2," "gram((3,"
  let refreshed ← request s root changed
  assertFolded refreshed
  let new ← kernelWithArgs refreshed #["function-revision"]
  expect! old["function_revision"].isObject && new["function_revision"].isObject
  expect! new["function_revision"] != old["function_revision"]

@[test] def a_written_metric_and_frame_column_determine_the_native_gram_entry : IO Unit := do
  let s ← examplePackage "native metric and frame source" "examples/packages/geometry/frames" #[]
  let declarations :=
      (← ((← read "examples/packages/geometry/frames/src/main.vast").splitOnce?
          "fn main() -> Int {").must).1
  let original :=
      s!"{declarations}fn main() -> Int \{ pair_first(cofirst(gram_column(plane_at(1, 2), 1, 0))) }\n"
  -- The observed entry is b_0ᵀ G b_0 for the first written frame column.
  let metric ← checkedReplace original "gram((2, 1), (1, 1))" "gram((3, 1), (1, 1))"
  let frame ← checkedReplace original "b: Frame<Plane> = columns((1, 0)"
      "b: Frame<Plane> = columns((1, 1)"
  for (source, expected) in #[(original, 2), (metric, 3), (frame, 5)] do
    discard <| s.write "src/main.vast" source
    expect! (← s.checkBuildAndRun "Vastitas.toml") == exits expected

def replayStaleRecords (example' : String) (changes : Array (String × String × String))
    : IO Unit := do
  let manifest := (← root) / "examples/packages" / example' / "Vastitas.toml"
  let mut command ← cli
  command := command.args #["check", "--manifest-path"] |>.arg manifest
  let original ← capturedWire command currentProtocol
  expect! (← kernelWithArgs original #["check"])["ok"] == true
  let source ← original["root_source"]["text"].text
  for (before, after, token) in changes do
    expect! source.count before == 1, before
    expect! before.utf8ByteSize == after.utf8ByteSize
    let offset := (← (source.offset? before).must) + (← (after.offset? token).must)
    let stale ← Place.of original
    let edited := source.replaceFirst before after
    stale["root_source"]["text"].set (toJson edited)
    assertPhysicalRejection (← stale.get) (edited.cut 0 offset)

@[test] def physical_dimensions_replay_scales_exponents_and_readings : IO Unit := do
  replayStaleRecords "nature/physical-dimensions"
      #[
        ("Frequency = T^-1;", "Frequency = T^-2;", "^"),
        ("x: Length, t: Time", "x: Length, t: Timo", "Timo"),
        ("scale l0 = 3 of", "scale l0 = 4 of", "4"),
        ("gram((l0^-2, 0)", "gram((l0^-3, 0)", "^"),
        ("normalized(x: l0, t: t0)", "normalized(x: t0, t: t0)", "t0"),
        ("(0, -c^2)), value = L^2", "(0, -c^2)), value = T^2", "T^2")]

@[test] def spectral_models_and_measurements_replay_their_written_fields : IO Unit := do
  replayStaleRecords "nature/two-level"
      #[
        ("basis(g, e);", "basis(e, g);", "e, g"),
        ("frac(-1, 2) * delta)) of", "frac(-1, 2) * omega)) of", "frac"),
        ("eigen(H, t);", "eigen(H, u);", "u"),
        ("witness = 2 * t, exponent = 1", "witness = 3 * t, exponent = 1", "3"),
        ("exponent = 1);", "exponent = 2);", "2"),
        ("transition_average(B, from = g, to = e)",
         "transition_average(B, from = e, to = e)",
         "e, to"),
        ("c = hbar_one;", "c = hbar_onE;", "hbar_onE"),
        ("assume(\"rotating-wave", "assume(\"rotating-Wave", "\"rotating"),
        ("method = type_b, reference", "method = type_a, reference", "type_a"),
        ("revision = \"2026-11-16\"", "revision = \"2026-11-17\"", "\"2026"),
        ("frac(43, 100), u = frac(1, 50)", "frac(43, 100), u = frac(2, 50)", "frac(2"),
        ("fingerprint = \"fnv1a64:fd1", "fingerprint = \"fnv1a64:fd2", "\"fnv1")]

@[test] def gluing_witnesses_bind_each_ordered_chart_and_polynomial : IO Unit := do
  replayStaleRecords "geometry/projective-line"
      #[
        ("glue(U1, U2) by", "glue(U2, U1) by", "U2,"),
        ("cover(Line, Dt, Dmt) by(1, 1)", "cover(Line, Dt, Dmt) by(1, 2)", "2)"),
        ("separated(P) by(xi -> L2::y)", "separated(P) by(xi -> L1::y)", "L1"),
        ("manifold(RP1, 1)", "manifold(RP1, 2)", "2)"),
        ("chart(L2, t, y) inverse(y -> s)", "chart(L2, t, y) inverse(y -> t)", "t)")]

@[test] def the_written_matrix_and_ordered_basis_select_the_action_entry : IO Unit := do
  let s ← Scratch.empty "source spectral action"
  let original ← read "tests/fixtures/spectral-action-source.vast"
  let changed ← checkedReplace original "rows((2, 1)" "rows((2, 7)"
  let transposed ← checkedReplace changed "t - 2, f1, f2" "t - 2, f2, f1"
  for (source, value) in #[(original, 1), (changed, 7), (transposed, 0)] do
    s.writePackage "action" source ""
    expect! (← s.checkBuildAndRun "action/Vastitas.toml") == exits value

end Vastitas.Test.IndexedDefinitionSource
