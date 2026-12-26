import tests.common.Compiler

/-! Wire requests, the built kernel and the assertions on its responses. -/
namespace Vastitas.Test

open Lean (Json)
open System (FilePath)

/-- The macOS arm64 target of the retained LLVM modules in `llvm/src`. -/
def llvmTriple := "arm64-apple-darwin27.2.0"
def llvmLayout := "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
def llvmCheck := #["llvm-check", llvmTriple, llvmLayout]

/-- The wire schema epoch (#533): the one protocol that the frontend writes and
the kernel accepts. -/
def currentProtocol : Nat := 10

/-- The kernel's one definition of the epoch, read from its source:
`def currentProtocol : Nat := N` in `VastitasKernel/Protocol.lean`. -/
def kernelProtocol : IO Nat := do
  let source ← read "lean-kernel/VastitasKernel/Protocol.lean"
  let values := source.textLines.filterMap (·.after? "def currentProtocol : Nat := ")
  expect! values.size == 1, "one definition of currentProtocol"
  (← values[0]?.must).trimmed.toNat?.must

/-- The kernel's message for a request at `version`, which is not
`currentProtocol` (`unsupportedProtocolVersion`). -/
def otherProtocolMessage (version : Nat) : String :=
  s!"IR protocol version {version} is not protocol {currentProtocol} of this kernel; \
    the compiler and the kernel must come from the same Vastitas build: rebuild them together"

def kernelPath : IO FilePath :=
  return (← root) / "lean-kernel/.lake/build/bin/vastitas-kernel"

/-- Run the built kernel on the bytes `input`, as a tampered or truncated
request would arrive, under the 60-second deadline of the regressions. -/
def kernelBytesWithArgs (args : Array String) (input : ByteArray) : IO Output := do
  let path ← kernelPath
  unless ← path.pathExists do
    throw <| IO.userError "Build backend first: lake -d lean-kernel build vastitas-kernel"
  (((Command.new path).args args).stdin input).output (seconds := some 60)

def kernelBytes (mode : String) (input : ByteArray) : IO Output := kernelBytesWithArgs #[mode] input

/-- The response of the built kernel to the wire request `request`, whose
success must agree with the exit status. -/
def kernelWithArgs (request : Json) (args : Array String) (place : String := by exact here%) : IO Json := do
  let output ← kernelBytesWithArgs args request.compress.toUTF8
  let response ← match (String.fromUTF8? output.stdout).map Json.parse with
    | some (.ok response) => pure response
    | _ => Harness.fail place s!"invalid response: {output.out.cut 0 400}; {output.err}"
  unless output.success == (response["ok"] == true) do Harness.fail place response.compress
  return response

def kernel (request : Json) (mode : String) (place : String := by exact here%) : IO Json :=
  kernelWithArgs request #[mode] place

private initialize identity : IO.Ref (Option String) ← IO.mkRef none

/-- The `kernel` build identity (JSON object text) that the built kernel reports
in every response. The driver rejects success responses without it, so mock
backends must echo it. -/
def kernelIdentity : IO String := do
  if let some known ← identity.get then return known
  let response ← parseBytes (← kernelBytes "check" "{}".toUTF8).stdout
  expect! response["kernel"].isObject, response.compress
  identity.set response["kernel"].compress
  return response["kernel"].compress

/-- A kernel response must be a failure whose first diagnostic has exactly
`code`, and no generated Lean source escapes with it. -/
def assertWireRejected (response : Json) (code : String) (place : String := by exact here%) : IO Unit := do
  unless response["ok"] == false && response["diagnostics"][0]["code"] == code &&
      (response.get? "lean_source").isNone do
    Harness.fail place s!"expected {code}: {response.compress}"
  assertSourceNames response["diagnostics"].compress place

private def captureWire (command : Command) (version : Nat) (place : String) : IO Scratch := do
  let capture ← Scratch.empty "capture"
  let stub := capture.path / "capture"
  executable stub s!"#!/bin/sh\ncat > \"$(dirname \"$0\")/wire.json\"\nprintf '%s\\n' '\{\"version\":{version},\"ok\":false,\"diagnostics\":[\{\"code\":\"E_CAPTURED\",\"message\":\"captured\"}]}'\nexit 1\n"
  let stderr ← expectCode (← (command.env "VASTITAS_KERNEL" stub).output) "E_CAPTURED" place
  if stderr.contains "incompatible backend protocol version" then
    Harness.fail place s!"captured request does not use protocol {version}: {stderr}"
  return capture

/-- The request of `command` with its order of fields, its spelling of numbers
and its escapes of strings. -/
def capturedBytes (command : Command) (place : String := by exact here%) : IO ByteArray := do
  IO.FS.readBinFile ((← captureWire command currentProtocol place).path / "wire.json")

/-- Runs `command` against a capture backend and returns the exact wire request
the frontend sent. The stub answers with a protocol-`version` failure and
has no acceptance authority; callers mutate the captured wire and submit it
to the real kernel. The captured request must use `version`. -/
def capturedWire (command : Command) (version : Nat) (place : String := by exact here%) : IO Json := do
  let capture ← captureWire command version place
  let wire ← parseBytes (← IO.FS.readBinFile (capture.path / "wire.json")) place
  expect! wire["version"] == version, "captured protocol version"
  return wire

/-- The wire request that checking the package of `manifest` sends, which must
use protocol `version`. -/
def Scratch.captured (s : Scratch) (manifest : String) (version : Nat) (place : String := by exact here%) :
    IO Json := do
  capturedWire (← s.command "check" manifest) version place

/-- An error of the frontend at its place in a flat unit. -/
structure Located where
  code : String
  message : String
  /-- The source from the place on. -/
  rest : String
  deriving Repr

/-- The errors of the frontend for the single file `source`. The command has
no kernel, so each of them is found before the kernel would run. -/
def flatErrors (source filename : String) (place : String := by exact here%) : IO (Array Located) := do
  let scratch ← Scratch.empty "flat errors"
  discard <| scratch.write filename source
  let command := (← scratch.cli).args #["check", filename]
  let output ← (command.env "VASTITAS_KERNEL" (scratch.path / "absent")).output
  if output.success then Harness.fail place s!"accepted {source.quote}"
  let stderr ← utf8 output.stderr place
  stderr.textLines.mapM fun line => do
    let rest ← (line.after? s!"{filename}:").mustOr s!"no place in {stderr}"
    let (row, rest) ← (rest.splitOnce? ":").must
    let (column, rest) ← (rest.splitOnce? ":").must
    let (code, message) ← (rest.splitOnce? ":").must
    let lines := (source.pieces "\n").take ((← row.toNat?.must) - 1)
    let start := lines.foldl (init := 0) fun n line => n + line.utf8ByteSize + 1
    let ahead := (source.cut start).characters.take ((← column.toNat?.must) - 1)
    return { rest := source.cut (ahead.foldl (init := start) fun n c => n + c.utf8Size),
             code := code.trimmed, message := message.trimmed }

/-- The operations of the frontend's table of indexed primitives, which
`scripts/check_primitive_table.py` compares with the kernel's. -/
def primitiveOperations : IO (Array String) := do
  let source ← read "cli/Frontend/Indexed.lean"
  let (_, table) ← (source.splitOnce? "def primitives : ").must
  let (table, _) ← (table.splitOnce? "\n\n").must
  let operations := table.textLines.filterMap fun line => do
    let entry ← line.after? "  [(\"" <|> line.after? "   (\""
    return (← entry.splitOnce? "\"").1
  expect! operations.size > 40, s!"{operations}"
  return operations

/-- The request that `vastitas check` writes for the single file `source`,
named `filename`: a single package with `legacy_geometry`. Its declarations are
in `flatModule`. -/
def request (source filename : String) (place : String := by exact here%) : IO Json := do
  let scratch ← Scratch.empty "flat request"
  discard <| scratch.write filename source
  capturedWire ((← scratch.cli).args #["check", filename]) currentProtocol place

/-- Replays the request of the single file `source` under the kernel watchdog.
It goes from file to file, so that a large graph needs no copy in the test
process. -/
def checkWireFile (source filename : String) (place : String := by exact here%) : IO Output := do
  let scratch ← Scratch.empty "scale check"
  discard <| scratch.write filename source
  let capture ← captureWire ((← scratch.cli).args #["check", filename]) currentProtocol place
  let replay := (Command.new "sh").args #["-c", "exec \"$0\" check < \"$1\"", (← kernelPath).toString,
    (capture.path / "wire.json").toString]
  replay.output (seconds := some 60)

/-- The root module of the request of a flat unit (`request`): its functions,
generics, methods and abstract declarations. -/
def flatModule (request : Place) : Place := request["packages"][0]["modules"][0]

partial def withoutSpans : Json → Json
  | .obj fields => Json.mkObj <| (fields.erase "span").toList.map fun (name, value) => (name, withoutSpans value)
  | .arr items => .arr (items.map withoutSpans)
  | j => j

def removeSpans (value : Place) : IO Unit := value.modify withoutSpans

def assertRejected (request : Json) (code : String) (place : String := by exact here%) : IO Json := do
  let response ← kernel request "check-entry" place
  assertWireRejected response code place
  return response

/-- The result of `main` on both sides of the reverse transformation. -/
def reverseResults (wire : Json) (place : String := by exact here%) : IO (Int × Int) := do
  let accepted ← kernel wire "check-entry" place
  unless accepted["ok"] == true do Harness.fail place accepted.compress
  let probe := (Command.new "lean").args #["--run", "tests/ReverseResults.lean"]
  let probe := probe.env "LEAN_PATH" ((← root) / "lean-kernel/.lake/build/lib/lean")
  let output ← (probe.stdin wire.compress.toUTF8).output (seconds := some 60)
  success output place
  let results ← parseBytes output.stdout place
  return (← results["executable"].int, ← results["compiled"].int)

/-- Mutate only one nested module in the saved physical file table. Equal byte
lengths preserve every enclosing span and isolate the changed operand. -/
def assertStaleModuleRejected (wire : Json) (suffix : String) (edits : Array (String × String))
    (place : String := by exact here%) : IO Unit := do
  let files ← wire["root_source"]["files"].items
  let found ← files.enumerated.filterM fun (_, file) => return (← file["path"].text).endsWith suffix
  let #[(index, file)] := found | Harness.fail place s!"expected one module ending in {suffix}"
  let source ← file["text"].text
  for (from', to) in edits do
    let changed := source.replaceFirst from' to
    expect! source != changed, from'
    expect! source.utf8ByteSize == changed.utf8ByteSize, from'
    let stale ← Place.of wire
    stale["root_source"]["files"][index]["text"].set changed
    for mode in #["check", "check-entry"] do
      let response ← kernel (← stale.get) mode place
      assertWireRejected response "E_RESOURCE_SOURCE" place
      let line ← response["diagnostics"][0]["span"]["line"].nat
      expect! (← changed.textLines[line - 1]?.must).contains to, s!"{from'}: {response.compress}"

end Vastitas.Test
