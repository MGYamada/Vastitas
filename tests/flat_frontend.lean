import tests.common

/-! The original 2371a5c2 fixture now exercises rejection of direct output.
flat-v017 reuses its libraries and pins the checked StdIO request and the
matching --print-function-revision stdout, including the trailing newline. -/
namespace Vastitas.Test.FlatFrontend

open Lean (Json toJson)
open System (FilePath)

def ENTRY : IO String := read "tests/fixtures/flat-v017/main.vast"

def COMPUTE : IO String := read "tests/fixtures/flat-v012/compute.vast"

def TWICE : IO String := read "tests/fixtures/flat-v012/twice.vast"

def REQUEST : IO String := read "tests/fixtures/flat-v017/request.json"

def REVISION : IO String := read "tests/fixtures/flat-v017/revision.json"

def unit : IO Scratch := do
  let s ← Scratch.empty "Lean flat frontend"
  discard <| s.write "main.vast" (← ENTRY)
  discard <| s.write "compute.vast" (← COMPUTE)
  discard <| s.write "twice.vast" (← TWICE)
  return s

def command (s : Scratch) (action : String) : IO Command := do
  let mut cmd ← s.cli
  cmd := cmd.args #[action, "main.vast", "--lib", "compute.vast", "--lib", "twice.vast"]
  if action == "build" then
    cmd := cmd.args #["-o", "program"]
  return cmd

@[test] def direct_output_in_the_retired_flat_fixture_is_rejected_on_both_sides : IO Unit := do
  let s ← unit
  discard <| s.write "main.vast" (← read "tests/fixtures/flat-v012/main.vast")
  let bytes ← IO.FS.readBinFile "tests/fixtures/flat-v012/request.json"
  for action in #["check", "build"] do
    let msg ← expectCode (← (← command s action).output) "E_EFFECT"
    expect! msg.contains "StdIO<Int>" && msg.contains "use monad::io::show;"
  for mode in #["check", "check-entry"] do
    assertWireRejected (← parseBytes (← kernelBytes mode bytes).stdout) "E_UNSUPPORTED"

@[test] def check_and_build_send_one_identical_flat_request_for_independent_replay : IO Unit := do
  let s ← unit
  let bytes ← capturedBytes (← command s "check")
  expect! (← utf8 bytes) == (← REQUEST)
  expect! (← capturedBytes (← command s "build")) == bytes
  let checked ← kernelBytes "check" bytes
  success checked
  expect! (← parseBytes checked.stdout)["ok"] == true
  let request ← parseBytes bytes
  for (pointer, value, code) in #[
    ("/root_source/files/2/offset", json% 0, "E_PROTOCOL"),
    ("/root_source/files/2/text", toJson ((← TWICE).replace "x + x" "x - x"), "E_ASSEMBLY"),
    ("/packages/0/modules/0/functions/1/body/result/args/0/right/value",
     json% "2",
     "E_FUNCTION_SOURCE")] do
    let tampered ← Place.of request
    (← tampered.pointer pointer).set value
    assertWireRejected (← kernel (← tampered.get) "check") code

@[test] def the_checked_function_revision_replays_through_both_commands : IO Unit := do
  let s ← unit
  let printed ← (← command s "check").arg "--print-function-revision" |>.output
  success printed
  expect! (← utf8 printed.stdout) == (← REVISION)
  discard <| s.write "revision.json" (← REVISION)
  let pinned := fun action => do
    (← command
                s action).args #["--expect-function-revision", "revision.json"] |>.output
  success (← pinned "check")
  success (← pinned "build")
  let binary := s.path / "program"
  let run ← (Command.new binary).output
  expect! run.code == some 42
  expect! run.stdout == "42\n".toUTF8
  expect! run.stderr == "compute( 20) = 42\n".toUTF8
  let original ← IO.FS.readBinFile binary
  discard <| s.write "twice.vast" ((← TWICE).replace "x + x" "x - x")
  for action in #["check", "build"] do
    discard <| expectCode (← pinned action) "E_FUNCTION_REVISION"
  expect! (← IO.FS.readBinFile binary) == original

@[test] def library_parse_and_resolution_errors_stay_local_and_never_reach_the_kernel : IO Unit := do
  let s ← unit
  discard <| s.write "program" "preserved"
  for (source, location, code) in #[
    ("// π\nfn twice(x: Int) -> Int { missing }", "2:27", "E_NAME"),
    ("fn twice(x: Int) -> Int { compute(x) }", "2:1", "E_RECURSION"),
    ("fn main() -> Int { 0 }", "1:1", "E_DUPLICATE"),
    ("// π\nfn twice(x: Int) -> Int {", "2:26", "E_PARSE")] do
    discard <| s.write "twice.vast" source
    let file := if code == "E_RECURSION" then "compute.vast" else "twice.vast"
    let fail := fun action => do
      let result ← (← command s action).env "VASTITAS_KERNEL" (s.path / "absent") |>.output
      let message ← expectCode result code
      expect! message.startsWith s!"{file}:{location}: {code}:", message
      return message
    expect! (← fail "check") == (← fail "build")
    expect! (← IO.FS.readBinFile (s.path / "program")) == "preserved".toUTF8

@[test] def a_call_chain_can_span_the_full_file_budget : IO Unit := do
  let COUNT := 8192
  let s ← Scratch.empty "file budget"
  discard <| s.write "0.vast" "fn main() -> Int { f1() }"
  let mut offset := "fn main() -> Int { f1() }".utf8ByteSize + 1
  for i in [1:COUNT - 1] do
    let text := s!"fn f{i}() -> Int \{ f{i + 1}() }"
    discard <| s.write s!"{i}.vast" text
    offset := offset + (text.utf8ByteSize + 1)
  discard <| s.write "8191.vast" "fn f8191() -> Int { 42 }"
  let command := fun () => do
    let mut command ← s.cli
    command := command.args #["check", "0.vast"]
    for i in [1:COUNT] do
      command := command.arg "--lib" |>.arg s!"{i}.vast"
    return command
  let wire ← capturedBytes (← command ())
  let json ← utf8 wire
  expect! json.count r#""params":[]"# == COUNT
  expect! json.contains s!"\"path\":\"8191.vast\",\"offset\":{offset},"
  discard <| s.write "8191.vast" "fn f8191() -> Int { missing() }"
  let message ← expectCode (← (← command ()).output) "E_NAME"
  expect! message.startsWith "8191.vast:1:21: E_NAME:", message
  expect! message.textLines.size == 1, message
  -- One more file is beyond the limit.
  discard <| s.write "8192.vast" ""
  let mut beyond ← command ()
  beyond := beyond.args #["--lib", "8192.vast"]
  let message ← expectCode (← beyond.output) "E_LIMIT"
  expect! message.contains "8192 files", message

@[test] def source_text_keeps_embedded_nuls_and_non_ascii_scalars_across_the_host_call : IO Unit := do
  let text := s!"// {"a".times 65536}\x00λ🪐\\\"\t\r\n\t fn main() -> Int \{ 42 }"
  let request ← request text "main.vast"
  expect! request["root_source"]["text"] == text
  let span := request["packages"][0]["modules"][0]["functions"][0]["span"]
  expect! span["start"] == (← (text.offset? "fn main").must)
  expect! span["line"] == 2
  expect! span["column"] == 3

@[test] def a_library_scalar_can_cross_a_read_boundary_but_must_be_complete : IO Unit := do
  let s ← unit
  discard <| s.write "program" "preserved"
  let file := s.path / "twice.vast"
  let mut bytes := ("//" ++ "a".times 65533 ++ "🪐\n").toUTF8
  bytes := bytes ++ (← TWICE).toUTF8
  IO.FS.writeBinFile file bytes
  success (← (← command s "check").output)
  -- The first byte of the four-byte scalar is in the first 64 KiB block.
  bytes := bytes.extract 0 65537
  IO.FS.writeBinFile file bytes
  for action in #["check", "build"] do
    let out ← (← command s action).env "VASTITAS_KERNEL" (s.path / "absent") |>.output
    let message ← expectCode out "E_INPUT"
    expect! message.contains "twice.vast" && message.contains "65535", message
  expect! (← IO.FS.readBinFile (s.path / "program")) == "preserved".toUTF8

end Vastitas.Test.FlatFrontend
