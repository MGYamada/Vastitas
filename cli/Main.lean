import cli.Audit
import cli.Host

namespace Vastitas.CLI

def usage (version : String) : String :=
  "vastitas " ++ version ++ "

Usage:
  vastitas check INPUT.vast [--lib LIBRARY.vast]... [CHECK-OPTIONS]
  vastitas build INPUT.vast [--lib LIBRARY.vast]... -o OUTPUT [BUILD-OPTIONS]
  vastitas check --manifest-path Vastitas.toml [CHECK-OPTIONS]
  vastitas build --manifest-path Vastitas.toml -o OUTPUT [BUILD-OPTIONS]
  vastitas audit-lean LEAN4EXPORT.ndjson

CHECK-OPTIONS include --native, or one of --llvm-preview, --llvm-proof-input and --mode=fast|official with --target-triple TRIPLE --data-layout LAYOUT.
BUILD-OPTIONS include [--llvm-preview] [--mode=fast|official] [--openblas-prefix PREFIX] [--native-cc COMPILER].

--lib adds explicitly selected source libraries to the same checked compilation unit.
Manifest mode accepts local path packages and cannot be mixed with INPUT.vast or --lib.
Numerical builds need sequential LP64 OpenBLAS 0.3.34: --openblas-prefix, or the copy bundled in a native qualification archive.
--native-cc explicitly selects the compiler/linker for native builds (for example cc on Linux).
check --print-function-revision prints checked JSON; check/build --expect-function-revision FILE rechecks it.
check --native also checks the LLVM module that build makes for this computer. It links and installs nothing.
check --llvm-preview --target-triple TRIPLE --data-layout LAYOUT writes the modeled LLVM bytes.
check --llvm-proof-input with the same target writes one JSON object containing the LLVM artifact and full function revision.
check --mode=fast|official with the same target proves the LLVM module and replays the proof with nanoda or the official Lean kernel.
build uses LLVM for the native target. --llvm-preview is accepted for compatibility.
build --mode=fast|official proves the linked LLVM module the same way before it installs OUTPUT.
Build from source: lake build
"

/-- Paths are indices into the original Unix argv, never decoded paths. -/
structure Request where
  mode : String
  input : Option Nat := none
  manifest : Option Nat := none
  libraries : Array Nat := #[]
  output : Option Nat := none
  openblas : Option Nat := none
  nativeCC : Option Nat := none
  expectedRevision : Option Nat := none
  verification : Option String := none
  triple : Option Nat := none
  layout : Option Nat := none
  deriving BEq, Repr

/-- This small private JSON record contains only
    fixed ASCII action names and argv indices. No free-form user text enters it,
    even for target strings that the parser has already validated as UTF-8. -/
private def Request.encode (r : Request) : String :=
  let index := fun (n : Option Nat) => (n.map toString).getD "null"
  let libs := String.intercalate "," (r.libraries.toList.map toString)
  let fields := [
    ("mode", r.mode.quote), ("verification", (r.verification.map String.quote).getD "null"),
    ("input", index r.input), ("manifest", index r.manifest), ("libraries", "[" ++ libs ++ "]"),
    ("output", index r.output), ("openblas", index r.openblas), ("nativeCC", index r.nativeCC),
    ("expectedRevision", index r.expectedRevision), ("triple", index r.triple), ("layout", index r.layout)]
  "{" ++ String.intercalate "," (fields.map fun (k,v) => k.quote ++ ":" ++ v) ++ "}"

inductive Command where
  | help
  | version
  | run (request : Request)
  deriving BEq, Repr

inductive UsageError where
  | invalid
  | audit
  deriving BEq, Repr

def UsageError.render (error : UsageError) (version : String) : String :=
  match error with
  | .audit => "E_USAGE: expected vastitas audit-lean LEAN4EXPORT.ndjson"
  | .invalid => "E_USAGE: invalid arguments\n" ++ usage version

private def text (bytes : ByteArray) : String :=
  (String.fromUTF8? bytes).getD ""

private def isFlag (bytes : ByteArray) : Bool := bytes[0]? == some '-'.toUInt8

def parse (args : Array ByteArray) : Except UsageError Command := do
  if args.isEmpty then return .help
  let cmd := text args[0]!
  if args.size == 1 && cmd == "--version" then return .version
  if (args.size == 1 || (args.size == 2 && #["check", "build", "audit-lean"].contains cmd)) &&
      #["--help", "-h"].contains (text args.back!) then return .help
  if cmd == "audit-lean" then
    if args.size != 2 then throw .audit
    return .run { mode := cmd, input := some 1 }
  let build := cmd == "build"
  unless build || cmd == "check" do throw .invalid
  let mut req : Request := { mode := if build then "llvm-build" else "check" }
  let mut printRevision := false
  let mut llvm := none
  let mut skip := false
  for i in [1:args.size] do
    if skip then
      skip := false
      continue
    let bytes := args[i]!
    if !isFlag bytes then
      if req.input.isSome then throw .invalid
      req := { req with input := some i }
      continue
    let flag := text bytes
    if flag == "--print-function-revision" then
      if build || printRevision then throw .invalid
      printRevision := true
    else if flag == "--llvm-preview" || flag == "--llvm-proof-input" || flag == "--native" then
      if llvm.isSome || (build && flag != "--llvm-preview") then throw .invalid
      llvm := some (if build then "llvm-build" else if flag == "--llvm-preview" then
        "llvm-check" else if flag == "--native" then "native-check" else "llvm-proof-input")
    else if flag == "--mode" || flag.startsWith "--mode=" then
      skip := flag == "--mode"
      let value := if skip then (args[i + 1]?.map text).getD "" else (flag.drop "--mode=".length).toString
      if req.verification.isSome || !(#["fast", "official"].contains value) then throw .invalid
      req := { req with verification := some value }
    else
      let j := i + 1
      let some value := args[j]? | throw .invalid
      if isFlag value then throw .invalid
      skip := true
      match flag with
      | "--lib" => req := { req with libraries := req.libraries.push j }
      | "--manifest-path" =>
        if req.manifest.isSome then throw .invalid
        req := { req with manifest := some j }
      | "-o" =>
        if !build || req.output.isSome then throw .invalid
        req := { req with output := some j }
      | "--openblas-prefix" =>
        if !build || req.openblas.isSome || value.isEmpty then throw .invalid
        req := { req with openblas := some j }
      | "--native-cc" =>
        if !build || req.nativeCC.isSome || value.isEmpty then throw .invalid
        req := { req with nativeCC := some j }
      | "--expect-function-revision" =>
        if req.expectedRevision.isSome || value.isEmpty then throw .invalid
        req := { req with expectedRevision := some j }
      | "--target-triple" =>
        if req.triple.isSome || (text value).isEmpty then throw .invalid
        req := { req with triple := some j }
      | "--data-layout" =>
        if req.layout.isSome || (text value).isEmpty then throw .invalid
        req := { req with layout := some j }
      | _ => throw .invalid
  if (build && req.output.isNone) || req.input.isSome == req.manifest.isSome ||
      (req.manifest.isSome && !req.libraries.isEmpty) then throw .invalid
  if req.expectedRevision.isSome && (printRevision || llvm == some "llvm-proof-input") then
    throw .invalid
  if req.verification.isSome then
    if !build then
      if llvm.isSome || printRevision then throw .invalid
      llvm := some "llvm-proof-input"
    if req.expectedRevision.isSome then throw .invalid
  let needsTarget := !build && llvm.isSome && llvm != some "native-check"
  if needsTarget != req.triple.isSome || needsTarget != req.layout.isSome ||
      (printRevision && llvm.isSome) then throw .invalid
  let mode := if printRevision then "function-revision" else llvm.getD req.mode
  return .run { req with mode }

@[extern "vastitas_args"] opaque arguments : IO (Array ByteArray)
@[extern "vastitas_protocol"] opaque protocol : IO String
@[extern "vastitas_version"] opaque version : IO String
@[extern "vastitas_execute"] opaque execute (request : @& String) : IO UInt32

end Vastitas.CLI

open Vastitas.CLI in
def main : IO UInt32 := do
  try
    let args ← arguments
    match parse args with
    | .ok .help => IO.print (usage (← version))
    | .ok .version => IO.println s!"vastitas {← version} (wire protocol {← protocol})"
    | .ok (.run req) =>
      try
        Vastitas.Host.context Vastitas.Host.installHandlers fun _ =>
          "E_BACKEND: cannot install signal handlers"
        if req.mode == "audit-lean" then
          let some path := req.input.bind (args[·]?)
            | throw (IO.userError "E_USAGE: expected vastitas audit-lean LEAN4EXPORT.ndjson")
          Vastitas.Host.Audit.audit path
          return 0
        let status ← execute req.encode
        let sig ← Vastitas.Host.interrupted
        return if status != 0 && sig != 0 then 128 + sig else status
      catch e =>
        IO.eprintln (toString e)
        let sig ← Vastitas.Host.interrupted
        return if sig == 0 then 1 else 128 + sig
    | .error reason =>
      IO.eprintln (reason.render (← version))
      return 1
    (← IO.getStdout).flush
    return 0
  catch _ => return 1
