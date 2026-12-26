import cli.Build
import cli.Kernel
import tests.common.Probes

/-! Processes that the compiler starts: their input and output, and the end of
their process groups. -/
namespace Vastitas.Test.Process

open Vastitas.Host
open Vastitas.Host.Process (Output Failure Retention)

private def capture (command : Array String) (how : Retention) (input : ByteArray := .empty) :
    IO (Except Failure Output) :=
  (Host.Process.capture (command.map String.toUTF8) how (input := input)).toBaseIO

private def output (command : Array String) (how : Retention) (input : ByteArray := .empty) :
    IO Output := do
  match ← capture command how input with
  | .ok output => return output
  | .error e => throw <| IO.userError (Kernel.subprocessError "test" false e)

private def failure (command : Array String) (how : Retention) : IO String := do
  match ← capture command how with
  | .ok _ => throw <| IO.userError "expected an error"
  | .error e => return Kernel.subprocessError "test" false e

@[test] def capture_when_group_listing_fails : IO Unit := do
  let before ← observations
  let command := #["sh", "-c", "printf answer; printf diagnostic >&2; exit 17"]
  let result ← withoutListing (capture command (.complete 64))
  let after ← observations
  expect! after.1 > before.1
  if System.Platform.isOSX then
    let .error e := result | throw <| IO.userError "expected an error"
    let message := Kernel.subprocessError "test" false e
    expect! message.contains "I/O failed", message
    expect! after.2 > before.2, "a failed probe must not skip cleanup"
  else
    let .ok output := result | throw <| IO.userError "expected output"
    expect! Process.status output.status == "exit status: 17"
    expect! output.stdout == "answer".toUTF8
    expect! output.stderr == "diagnostic".toUTF8
    expect! after.2 - before.2 == 2

@[test] def capture_preserves_multimegabyte_input_and_output : IO Unit := do
  -- Distinct, unaligned bands expose dropped or duplicated bytes at both
  -- capacity changes and at the partial final read.
  let size := 16 * 1024 * 1024 + 137
  let mut data := ByteArray.emptyWithCapacity size
  for i in [0:size] do data := data.push (i / 4093 % 251).toUInt8
  let output ← output #["cat"] (.complete size) data
  expect! output.status == 0
  expect! output.stdout == data
  expect! output.stderr.isEmpty

/-- The number of a reaped leader may belong to another group. -/
@[test] def cleanup_cannot_follow_a_reused_group_before_its_first_probe : IO Unit := do
  let child ← IO.Process.spawn { cmd := "true", setsid := true }
  let group := child.pid
  while !(← Host.Process.exited group) do IO.sleep 1
  expect! ← Host.Process.exited group, "the observation must not reap"
  expect! (← child.wait) == 0
  let before ← observations
  -- A zero signal is safe even if the system has already reused the number.
  Host.Process.signal group 0
  expect! (← observations) == before

/-- The direct child exits only after a descendant has left its process group
and still holds the pipes. The group has no other member, so cleanup must not
send a signal to it. -/
@[test] def cleanup_never_signals_an_emptied_process_group : IO Unit := scratch "group" fun directory => do
  let marker := directory / "escaped"
  -- The wait for the marker is bounded (#678). If the Python child never
  -- writes it, or the directory is gone, the shell gives up after 6000 polls,
  -- at least 60 s. A killed run then leaves no shell that polls forever.
  let script := s!"MARKER='{marker}'; export MARKER
python3 -c 'import os, sys, time; os.setsid(); print(os.getpid(), file=open(os.environ[\"MARKER\"] + \".tmp\", \"w\")); os.rename(os.environ[\"MARKER\"] + \".tmp\", os.environ[\"MARKER\"]); time.sleep(4)' &
polls=0
while [ ! -f \"$MARKER\" ]; do
if [ \"$polls\" -ge 6000 ] || [ ! -d \"$\{MARKER%/*}\" ]; then exit 1; fi
polls=$((polls + 1))
sleep 0.01
done
exit 0
"
  let before ← observations
  let (error,elapsed) ← timed (failure #["sh", "-c", script] (.tail 1024))
  let after ← observations
  discard <| IO.Process.output { cmd := "kill", args := #["-9", toString (← pidIn marker)] }
  expect! error.contains "forced cleanup", error
  expect! elapsed < 4000, s!"{elapsed} ms"
  expect! after.1 > before.1, "must probe for remaining members"
  expect! after.2 == before.2

@[test] def capture_bounds_retained_output : IO Unit := do
  let output ← output #["sh", "-c",
    "head -c 3000000 /dev/zero | tr '\\0' a; head -c 3000000 /dev/zero | tr '\\0' b >&2; printf end >&2"]
    (.tail 1000)
  expect! output.status == 0
  expect! output.stdout == ("[2999000 earlier bytes omitted]\n" ++ "".pushn 'a' 1000).toUTF8
  let omitted := s!"[{3000003 - Process.tailLimit} earlier bytes omitted]\n"
  let stderr := lossy output.stderr
  expect! stderr.startsWith omitted
  expect! stderr.length == omitted.length + Process.tailLimit
  expect! stderr.endsWith "bbbend"
  let (error,elapsed) ← timed (failure #["sh", "-c", "exec yes"] (.complete (1024 * 1024)))
  expect! error == "E_BUILD: test wrote more than 1 MiB to standard output"
  expect! elapsed < 10000, s!"{elapsed} ms"

/-- A relative path is resolved where `vastitas` runs. A bare name keeps the
search in `PATH`. -/
@[test] def native_compiler_paths_are_resolved_where_the_cli_runs : IO Unit := do
  let here := (← IO.currentDir).toString
  let resolve := fun (path : String) => lossy <$> Build.invocationCompiler path.toUTF8
  for path in ["cc", "clang-19", "/usr/bin/cc"] do expect! (← resolve path) == path
  for path in ["./localcc", "tools/cc", "../cc"] do expect! (← resolve path) == s!"{here}/{path}"

end Vastitas.Test.Process
