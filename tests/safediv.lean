import tests.common

/-! Public package check, native execution of exact rational division and single-error Kleisli composition. -/
namespace Vastitas.Test.Safediv

open Lean (Json toJson)
open System (FilePath)

@[test] def rational_division_and_maybe_composition_execute : IO Unit := do
  let work ← Scratch.empty "rational safediv"
  let manifest := (← root) / "examples/packages/safediv/Vastitas.toml"
  expect! (← work.checkBuildAndRun manifest.toString) == exits 0

end Vastitas.Test.Safediv
