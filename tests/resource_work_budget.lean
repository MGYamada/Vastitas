import tests.common

namespace Vastitas.Test.ResourceWorkBudget

open Lean (Json toJson)
open System (FilePath)

def fixture (runtime : Bool) (depth : Nat) (called : Bool) : IO Scratch := do
  let project ← Scratch.empty "resource work budget"
  discard <| project.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='work'\nversion='0.1.0'\nroot='main.vast'\n"
  let mut source := "resource fn leaf() -> Unit {\n"
  if runtime then
    source := source ++ "runtime_allocate d: F64<RR>[1] runtime_layout(1,1,1,false);\n"
    source :=
        source ++ "runtime_borrow w = write(d); runtime_fill(w, f64_bits(0)); runtime_release(w);\n"
  else
    source := source ++ "allocate d: F64<RR>[1]; borrow w = write(d, layout(0,1,1,1,false));\n"
    source := source ++ "fill(w, f64_bits(0)); release(w);\n"
  let prefix' := if runtime then "runtime_" else ""
  let view := if runtime then "" else ", layout(0,1,1,1,false)"
  for i in [0:200] do
    source := source ++ s!"{prefix'}borrow r{i} = read(d{view});\n"
  for i in (Array.range 200).reverse do
    source := source ++ s!"{prefix'}release(r{i});\n"
  source := source ++ s!"{prefix'}drop(d); value \{ () } }\n"
  let mut callee := "leaf"
  for i in [0:depth] do
    source :=
        source ++ s!"resource fn wrap{i}() -> Unit \{ call {callee}() -> (); value \{ () } }\n"
    callee := s!"wrap{i}"
  source := source ++ "resource fn main() -> Int { "
  if called then
    source := source ++ s!"call {callee}() -> (); "
  source := source ++ "value { 0 } }\n"
  discard <| project.write "main.vast" source
  return project

@[test] def live_reads_through_thirty_forwarding_functions_fit_the_request_budget : IO Unit := do
  for runtime in #[false, true] do
    let project ← fixture runtime 30 true
    success
        (← (← cli).args #["check", "--manifest-path"]
            |>.arg (project.path / "Vastitas.toml")
            |>.output)

@[test] def unused_probes_share_the_request_budget_under_check_and_build : IO Unit := do
  for (runtime, mode) in #[(false, "check"), (true, "build")] do
    let project ← fixture runtime 90 false
    let mut command ← cli
    command := command.args #[mode, "--manifest-path"] |>.arg (project.path / "Vastitas.toml")
    let product := project.path / "program"
    discard <| project.write "program" "existing output"
    if mode == "build" then
      command := command.arg "-o" |>.arg product
    let output ← command.output
    expect! !output.success
    let diagnostic := output.err
    assertFirstCode diagnostic "E_LIMIT"
    expect! diagnostic.contains "program-wide resource checking", diagnostic
    expect! (← IO.FS.readBinFile product) == "existing output".toUTF8

end Vastitas.Test.ResourceWorkBudget
