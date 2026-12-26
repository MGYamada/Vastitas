import tests.common

namespace Vastitas.Test.FiniteIso

open Lean (Json toJson)
open System (FilePath)

def GROUP : IO String := read "llvm/fixtures/finite-iso/main.vast"

def MANIFEST : String := "app/Vastitas.toml"

def app : IO Scratch := do
  let p ← Scratch.empty "finite isomorphism"
  p.copyStdlib stdlibPackages #[]
  p.writePackage "app" (← GROUP) "std={path='../stdlib'}"
  return p

@[test] def both_isomorphism_projections_are_executable_in_their_own_hom_fibers : IO Unit := do
  let p ← app
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  let ir ← (← p.command "check" MANIFEST).args
          #[
            "--llvm-preview",
            "--target-triple",
            "x86_64-unknown-linux-gnu",
            "--data-layout",
            "e-p:64:64"]
      |>.output
  success ir
  expect! (← utf8 ir.stdout).contains "define i32 @main() {"
  do
    let build ← (← p.command "build" MANIFEST).args #["--llvm-preview", "-o", "iso-native"]
        |>.output
    success build
    let status ← (Command.new (p.path / "iso-native")).output
    expect! status.code == some 42
  for (from', to, code) in #[
    ("C, A, B, go, back", "C, A, B, go, go", "E_ISO"),
    ("C, A, B, go, back", "C, B, A, go, back", "E_ISO"),
    ("C, A, B, go, back", "C, A, B, ids, back", "E_ISO"),
    ("I : Iso", "I : Category", "E_ISO"),
    ("finite::lookup::<I::forward>()", "finite::lookup::<go>()", "E_TYPE"),
    ("finite::lookup::<I::inverse>()", "finite::lookup::<I::forward>()", "E_TYPE")] do
    discard <| p.write "app/main.vast" (← checkedReplace (← GROUP) from' to)
    discard <| expectCode (← p.checkManifest MANIFEST) code
  -- The two copies deliberately use exactly the same tables.
  let graph := "indexed instance C : Category = finite_graph(Obj, Arr, s, t, ids, comp);"
  let other ← checkedReplace (← GROUP) graph s!"{graph}\n{graph.replace " C :" " D :"}"
  discard <| p.write "app/main.vast" (← checkedReplace other "finite_iso(C," "finite_iso(D,")
  discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"

@[test] def a_one_sided_inverse_is_rejected_even_when_the_instance_is_unused : IO Unit := do
  let p ← app
  let (decls, _) ← ((← GROUP).splitOnce? "fn forwardArrow").must
  -- Two objects and a retraction. The extra endomorphism of b is the
  -- idempotent go after back, distinct from b's identity.
  let mut retraction := decls
  for (from', to) in #[
    ("aa; ab; ba; bb;", "aa; ab; ba; bb; proj;"),
    ("(bb) => b; }", "(bb) => b; (proj) => b; }"),
    ("(ab, ba) => bb;", "(ab, ba) => proj;"),
    ("(bb, bb) => bb;",
     "(bb, bb) => bb; (proj, ab) => ab; (ba, proj) => ba; (bb, proj) => proj; (proj, bb) => proj; (proj, proj) => proj;")] do
    expect! retraction.contains from'
    retraction := retraction.replace from' to
  let unusedMain := "fn main() -> Int { 0 }"
  let (categoryOnly, _) ← (retraction.splitOnce? "indexed instance I :").must
  discard <| p.write "app/main.vast" s!"{categoryOnly}{unusedMain}"
  success (← p.checkManifest MANIFEST)
  for (selection, failedComposite) in #[
    ("C, A, B, go, back", "forward after inverse must be the identity of the target"),
    ("C, B, A, back, go", "inverse after forward must be the identity of the source")] do
    let altered := retraction.replace "C, A, B, go, back" selection
    discard <| p.write "app/main.vast" s!"{altered}{unusedMain}"
    expect! (← expectCode (← p.checkManifest MANIFEST) "E_ISO").contains failedComposite

@[test] def the_wire_rechecks_the_named_inverse_and_rejects_supplied_law_evidence : IO Unit := do
  let p ← app
  let wire ← p.captured MANIFEST 10
  for (field, code) in #[("inverse", "E_ISO"), ("laws", "E_PROTOCOL")] do
    let forged ← Place.of wire
    let d ← (← forged["packages"].first? fun part => part["name"] == "I" && part["iso"].isObject).must
    if field == "inverse" then
      expect! (← d["iso"][field]["path"].get) == json% ["back"]
      d["iso"][field]["path"].set (json% ["go"])
    else
      d["iso"][field].set (json% true)
    assertWireRejected (← kernel (← forged.get) "check-entry") code
  let revision := (← kernel wire "function-revision")["function_revision"]
  let other ← checkedReplace (← GROUP) "indexed instance I :"
      "indexed table otherBack() -> Arr { () => ba; }\nindexed instance I :"
  discard <| p.write "app/main.vast" (← checkedReplace other "B, go, back);" "B, go, otherBack);")
  let changed ← Place.of (← p.captured MANIFEST 10)
  expect! (← kernel (← changed.get) "check")["ok"] == true
  changed["expected_function_revision"].set revision
  assertWireRejected (← kernel (← changed.get) "check-entry") "E_FUNCTION_REVISION"

end Vastitas.Test.FiniteIso
