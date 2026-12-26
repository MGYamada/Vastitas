import tests.common

/-! Edition syntax and the native comparison corpus share the public compiler path. -/
namespace Vastitas.Test.EditionFamilies

open Lean (Json toJson)
open System (FilePath)

@[test] def implicit_overloads_select_static_targets_in_both_branches : IO Unit := do
  let source ← read "tests/fixtures/FamilyComparison.vast"
  native source #[] (exits 0) "FamilyComparison.vast"

@[test] def static_family_values_are_selected_by_argument_key : IO Unit := do
  let declarations := "fn step(x: Nat) -> Nat { x - 1 } fn step(x: Int) -> Int { x + 1 }"
  native
      s!"{declarations} fn call(f: Fn<(Int), Int>) -> Int \{ f(40) } fn main() -> Int \{ let n: Nat = 2; let go = step; int(go(n)) + call(step) }"
      #[] (exits 42) "static.vast"
  let bad :=
      s!"{declarations} fn call(f: Fn<(Int), Bool>) -> Bool \{ f(0) } fn main() -> Int \{ if call(step) \{ 1 } else \{ 0 } }"
  expect! !(← check bad "result.vast").success

@[test] def retired_spellings_do_not_silently_register_a_family : IO Unit := do
  for old in #[
    "generic step(x) { domain (Int); }",
    "method step(x: Int) -> Int { x }",
    "abstract method step(x: Int) -> Int { domain (Int); }"] do
    discard <| reject old "E_PARSE" "legacy.vast"

end Vastitas.Test.EditionFamilies
