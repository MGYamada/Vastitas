import tests.common

/-! Flat-mode name resolution stays linear in local bindings (#552). This is a
separate test binary, so no concurrent test perturbs the timing. -/
namespace Vastitas.Test.ResolverScaling

open Lean (Json toJson)
open System (FilePath)

-- Entering a block, branch or lambda once copied the whole enclosing scope, so
-- resolving n block-valued lets took quadratic time. Only the frontend runs;
-- the kernel's per-function budget would reject such a body later. Plain lets
-- are the machine-speed control: at this size the old copies cost several times
-- more than parsing and resolving every binding.
@[test] def flat_scope_resolution_is_linear_in_local_bindings : IO Unit := do
  let count := 90000
  let program := fun (binding : Nat → IO String) => do
    let mut source := "fn main() -> Int {\n"
    for i in [0:count] do
      source := source ++ (← binding i)
    source := source ++ "a0\n}\n"
    return source
  let plain ← program (fun i => do return s!"let a{i}: Int = 0;\n")
  let scoped' ← program (fun i => do match i % 3 with
        | 0 => pure s!"let a{i}: Int = \{ 0 };\n"
        | 1 => pure s!"let a{i}: Int = if true \{ 0 } else \{ 1 };\n"
        | _ => pure s!"let a{i} = fn(x: Int) -> Int \{ x };\n")
  let time := fun (source : String) => do
    let scratch ← Scratch.empty "resolver scaling"
    discard <| scratch.write "lets.vast" source
    let mut command ← scratch.cli
    command := command.args #["check", "lets.vast"]
    let start ← IO.monoMsNow
    let wire ← capturedBytes command
    let elapsed := ((← IO.monoMsNow) - start)
    -- Count the binding records outside the timed region, without
    -- decoding tens of megabytes into another tree.
    let json ← utf8 wire
    expect! json.count r#""kind":"let""# == count
    return elapsed
  -- Alternate the measurements and keep the fastest of each.
  let mut (fastestPlain, fastestScoped) := (← time plain, ← time scoped')
  fastestPlain := min fastestPlain (← time plain)
  fastestScoped := min fastestScoped (← time scoped')
  IO.eprintln s!"{count} plain lets: {repr fastestPlain}; block-valued lets: {repr fastestScoped}"
  expect! fastestScoped < fastestPlain * 4,
    s!"{count} block-valued lets took {repr fastestScoped}; plain lets took {repr fastestPlain}"

end Vastitas.Test.ResolverScaling
