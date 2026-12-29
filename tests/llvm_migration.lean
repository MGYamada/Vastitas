import tests.common

/-! The public compiler has one executable path. Entry checking never renders Lean. -/
namespace Vastitas.Test.LlvmMigration

open Lean (Json toJson)
open System (FilePath)

@[test] def default_and_compatibility_builds_execute_the_same_llvm_program : IO Unit := do
  let scratch ← Scratch.empty "LLVM default"
  for inputs in #[
    #["tests/fixtures/llvm-cli/main.vast"],
    #["--manifest-path", "tests/fixtures/llvm-cli/Vastitas.toml"]] do
    for flags in #[#[], #["--llvm-preview"]] do
      let output := scratch.path / "answer"
      let result ← (← cli).arg "build"
          |>.args inputs
          |>.args flags
          |>.arg "-o"
          |>.arg output
          |>.env "PATH" "/usr/bin:/bin"
          |>.output
      success result
      expect! (← (Command.new output).output).code == some 42

@[test] def an_explicit_kernel_needs_no_root_for_builds_without_proof_replay : IO Unit := do
  let scratch ← Scratch.empty "direct kernel"
  for flags in #[#[], #["--llvm-preview"]] do
    let output := scratch.path / "answer"
    let result ← (← cli).args #["build", "tests/fixtures/llvm-cli/main.vast", "--native-cc", "cc"]
        |>.args flags
        |>.arg "-o"
        |>.arg output
        |>.env "VASTITAS_KERNEL" (← kernelPath)
        |>.env "VASTITAS_KERNEL_ROOT" (scratch.path / "absent")
        |>.output
    success result
    expect! (← (Command.new output).output).code == some 42

@[test] def refused_builds_have_no_lean_fallback_and_preserve_output : IO Unit := do
  let scratch ← Scratch.empty "LLVM refusal"
  let source := beyondTheBlockSlots
  let flat ← scratch.write "main.vast" source
  scratch.writePackage "app" source ""
  let manifest := scratch.path / "app/Vastitas.toml"
  for inputs in #[#[flat], #["--manifest-path", manifest.toString]] do
    success (← (← cli).arg "check" |>.args (inputs.map (·.toString)) |>.output)
    for flags in #[#[], #["--mode=fast"], #["--mode", "official"], #["--llvm-preview"]] do
      let output ← scratch.write "program" "old"
      let result ← (← cli).arg "build"
          |>.args (inputs.map (·.toString))
          |>.args flags
          |>.arg "-o"
          |>.arg output
          |>.env "PATH" ""
          |>.output
      discard <| expectCode result "E_LIMIT"
      expect! result.stdout.isEmpty
      expect! (← IO.FS.readBinFile output) == "old".toUTF8

@[test] def retired_emit_is_rejected_and_entry_checks_return_no_source : IO Unit := do
  let wire ← request "fn main() -> Int { 42 }" "answer.vast"
  assertWireRejected (← kernel wire "emit") "E_ARGUMENT"
  let response ← kernel wire "check-entry"
  expect! response["ok"] == true
  for key in #["lean_source", "storage_runtime", "numerical_runtime", "llvm"] do
    expect! (response.get? key).isNone

@[test] def missing_standard_descriptors_do_not_change_cli_results : IO Unit := do
  let scratch ← Scratch.empty "closed standard streams"
  let good := "tests/fixtures/llvm-cli/main.vast"
  discard <| scratch.write "bad.vast" "fn main() -> Int { true }"
  let bad := scratch.path / "bad.vast"
  for closed in #[#[1], #[2], #[1, 2], #[0, 1, 2]] do
    for (args, code) in #[
      (#["--help"], 0),
      (#["vdts", "--help"], 0),
      (#["contract", "--help"], 0),
      (#["--version"], 0),
      (#["check"], 1),
      (#["check", good], 0),
      (#["check", bad.toString], 1),
      (#["build", good], 0)] do
      let mut command ← cli
      command := command.args args
      let program := scratch.path / s!"program-{closed.toList}"
      if (← args[0]?.must) == "build" then
        command := command.arg "-o" |>.arg program
      let result ← (command.prepared s!"for stream in {closed.toList}: os.close(stream)").output
      expect! result.code == some code, s!"{repr closed} {repr args}: {repr result}"
      if (← args[0]?.must) == "build" then
        expect! (← (Command.new program).output).code == some 42

/-- The Python statements that make a stream of the program a pipe that nobody
reads. -/
def closedPipe (stream : Nat) : String :=
  s!"reader, writer = os.pipe()\nos.close(reader)\nos.dup2(writer, {stream})"

@[test] def a_closed_pipe_is_an_output_error_without_aborting_or_undoing_a_build : IO Unit := do
  let scratch ← Scratch.empty "closed pipe"
  let good := "tests/fixtures/llvm-cli/main.vast"
  let program := scratch.path / "program"
  for args in #[#[], #["--help"], #["check", "--help"], #["--version"],
      #["vdts", "--help"], #["contract", "--help"],
      #["contract", "check", "examples/contracts/weak.spec"],
      #["contract", "compare", "examples/contracts/strong.spec", "examples/contracts/weak.spec"],
      #["check", good], #["build", good]] do
    let mut command := (← cli).args args
    if args[0]? == some "build" then
      command := command.arg "-o" |>.arg program
    let result ← (command.prepared (closedPipe 1)).output
    expect! result.code == some 1, s!"{repr args}: {repr result}"
    let stderr := result.err
    expect! !stderr.contains "panic" && !stderr.contains "uncaught", stderr
    discard <| expectCode result "E_OUTPUT"
  expect! (← (Command.new program).output).code == some 42
  for args in #[#["check"], #["check", "missing.vast"]] do
    let result ← ((← cli).args args |>.prepared (closedPipe 2)).output
    expect! result.code == some 1

end Vastitas.Test.LlvmMigration
