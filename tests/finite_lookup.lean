import tests.common

/-! Lookup uses a checked nominal table, its ordered arguments and its selected category. -/
namespace Vastitas.Test.FiniteLookup

open Lean (Json toJson)
open System (FilePath)

def BITS : String := "pub indexed finite Bit { high; low; }
pub indexed finite Empty {}
pub indexed table reset() -> Bit { () => low; }
pub indexed table choose(Bit, Bit) -> Bit {
    (low, low) => high; (high, high) => high;
    (low, high) => high; (high, low) => low;
}
pub indexed table vacuous(Empty) -> Empty {}
fn empty(x: Empty<>) -> Empty<> { finite::lookup::<vacuous>(x) }"

def APP : String := "use lib::choose as pick;
fn main() -> Int {
  let x = finite::lookup::<lib::reset>();
  if finite::lookup::<pick>(lib::Bit::high, x) == lib::Bit::low
     && finite::lookup::<pick>(x, lib::Bit::high) == lib::Bit::high { 42 } else { 1 }
}"

def S3 : IO String := read "examples/packages/finite-category/src/main.vast"

def MANIFEST : String := "app/Vastitas.toml"

@[test] def standard_category_composes_an_applications_noncommuting_arrows : IO Unit := do
  let (graph, _) ← ((← S3).splitOnce? "fn composeArrow").must
  let graph :=
      (graph.replace "indexed schema GroupCategory = finite_category;"
              "use std::category::Category;").replace "S3 : GroupCategory" "S3 : Category"
  let application := s!"{graph}
use std::category::compose;
fn main() -> Int \{
    let after = std::category::compose::<S3, Obj::o, Obj::o, Obj::o>(S3::p021, S3::p102);
    let before = compose(S3::p102, S3::p021);
    let independent = fn(ok: Bool) -> Bool \{
        ok && compose::<S3, Obj::o, Obj::o, Obj::o>(S3::p021, S3::p102) == S3::p201
    };
    if after == S3::p201 && before == S3::p120 && independent(true) \{ 42 } else \{ 1 }
}"
  let p ← Scratch.empty "standard finite category"
  p.copyStdlib stdlibPackages #[]
  p.writePackage "app" application "std={path='../stdlib'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  for (result, code) in #[("S3::missing", "E_TYPE"), ("after", "E_CAPTURE")] do
    let changed ← checkedReplace application "== S3::p201\n" s!"== {result}\n"
    discard <| p.write "app/main.vast" changed
    discard <| expectCode (← p.checkManifest MANIFEST) code

@[test] def imported_total_tables_execute_in_cartesian_order : IO Unit := do
  let p ← Scratch.empty "finite lookup"
  p.writePackage "lib" BITS ""
  p.writePackage "app" APP "lib={path='../lib'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42

def replaceTable (value : Place) (path : Json) : IO Bool := do
  let some lookup ← value.first? fun part =>
    part["kind"] == "finite_lookup" && part["table"]["path"] == json% ["pick"] | return false
  lookup["table"]["path"].set path
  return true

@[test] def lookup_checks_argument_arity_and_nominal_owner_in_both_kernel_modes : IO Unit := do
  let p ← Scratch.empty "forged lookup"
  p.writePackage "lib" BITS ""
  p.writePackage "other" BITS ""
  p.writePackage "app" APP "lib={path='../lib'}\nother={path='../other'}"
  let wire ← p.captured MANIFEST 10
  for (path, code) in #[
    (json% ["other", "choose"], "E_TYPE"),
    (json% ["lib", "reset"], "E_ARITY"),
    (json% ["lib", "Bit"], "E_FINITE_TABLE")] do
    let changed ← Place.of wire
    expect! (← replaceTable changed path)
    for mode in #["check-entry", "check"] do
      assertWireRejected (← kernel (← changed.get) mode) code

@[test] def noncommuting_homs_execute_only_through_the_selected_composition : IO Unit := do
  let p ← Scratch.empty "noncommuting Hom"
  p.writePackage "app" (← S3) ""
  expect! (← p.checkBuildAndRun MANIFEST) == exits 0
  for (bad, code) in #[
    ((← S3).replace "lookup::<S3::composition>" "lookup::<comp>", "E_FINITE_TABLE"),
    ((← S3).replace ">(g, f)" ">(Arr::p021, Arr::p102)", "E_TYPE"),
    (((← S3).replace "fn composeArrow"
             "indexed instance Other : GroupCategory = finite_graph(Obj, Arr, sourceOf, targetOf, ids, comp);\nfn composeArrow").replace
         "lookup::<S3::composition>" "lookup::<Other::composition>",
     "E_TYPE")] do
    p.writePackage "app" bad ""
    assertWireRejected (← kernel (← p.captured MANIFEST 10) "check") code

end Vastitas.Test.FiniteLookup
