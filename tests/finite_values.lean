import tests.common

/-! A finite tag keeps its declaring carrier across argument passing and comparison. -/
namespace Vastitas.Test.FiniteValues

open Lean (Json toJson)
open System (FilePath)

def LIB : String := "pub indexed finite Bit { off; on; }
pub fn flip(x: Bit<>) -> Bit<> { if x == Bit::on { Bit::off } else { Bit::on } }"

def APP : String := "use left::Bit as Bit; use left::flip as flip;
fn main() -> Int { if flip(Bit::off) == Bit::on && flip(Bit::on) != Bit::on { 42 } else { 1 } }"

def MANIFEST : String := "left={path='../left'}\nright={path='../right'}"

def buildSource (src : String) : IO Scratch := do
  let p ← Scratch.empty "finite tag values"
  p.writePackage "left" LIB ""
  p.writePackage "right" LIB ""
  p.writePackage "app" src MANIFEST
  return p

@[test] def native_branch_compares_members_of_a_visible_carrier : IO Unit := do
  let p ← buildSource APP
  expect! (← p.checkBuildAndRun "app/Vastitas.toml") == exits 42

@[test] def finite_value_has_no_integer_or_cross_owner_conversion : IO Unit := do
  for (bad, code) in #[
    (APP.replace "flip(Bit::off)" "flip(0)", "E_TYPE"),
    (APP.replace "flip(Bit::off)" "flip(right::Bit::off)", "E_TYPE"),
    (APP.replace "== Bit::on" "== right::Bit::on", "E_TYPE"),
    (APP.replace "flip(Bit::off)" "flip(Bit::bad)", "E_TYPE"),
    (APP.replace "flip(Bit::off)" "(Bit::off + Bit::on)", "E_OPERATOR"),
    (s!"fn unused(x: left::Bit<>) -> left::Bit<> \{ 1 }\n{APP}", "E_TYPE")] do
    let p ← buildSource bad
    let output ← p.checkManifest "app/Vastitas.toml"
    discard <| expectCode output code

def forge (value : Place) : IO Bool := do
  let some variable' ← value.first? fun part => part["kind"] == "variable" && part["name"] == "Bit::on"
    | return false
  variable'["name"].set "Bit::forged"
  return true

@[test] def changing_a_member_in_the_wire_reaches_the_independent_checker : IO Unit := do
  let p ← buildSource APP
  let req ← Place.of (← p.captured "app/Vastitas.toml" currentProtocol)
  expect! (← forge req)
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← req.get) mode) "E_TYPE"

end Vastitas.Test.FiniteValues
