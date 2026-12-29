import cli.Audit
import cli.Driver
import cli.Contract
import cli.VDTS

/-! The commands of the compiler and their arguments. -/
namespace Vastitas.CLI

open Vastitas.Host

def usage (version : String) : String :=
  "vastitas " ++ version ++ "

Usage:
  vastitas check INPUT.vast [--lib LIBRARY.vast]... [--dep NAME=PATH]... [CHECK-OPTIONS]
  vastitas build INPUT.vast [--lib LIBRARY.vast]... [--dep NAME=PATH]... -o OUTPUT [BUILD-OPTIONS]
  vastitas check --manifest-path Vastitas.toml [CHECK-OPTIONS]
  vastitas build --manifest-path Vastitas.toml -o OUTPUT [BUILD-OPTIONS]
  vastitas audit-lean LEAN4EXPORT.ndjson

CHECK-OPTIONS include --native, or one of --llvm-preview, --llvm-proof-input and --mode=fast|official with --target-triple TRIPLE --data-layout LAYOUT.
BUILD-OPTIONS include [--llvm-preview] [--mode=fast|official] [--openblas-prefix PREFIX] [--native-cc COMPILER].

--lib adds explicitly selected source libraries to the same checked compilation unit.
--dep adds a named dependency on a directory containing Vastitas.toml.
Manifest mode accepts local path packages and cannot be mixed with INPUT.vast, --lib or --dep.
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

inductive Command where
  | help
  | version
  | vdtsHelp
  | vdts (path : Path) (replay : Option Path)
  | vdtsCompile (path : Path) (target : Target) (emitProof : Bool)
  | contractHelp
  | contract (left : Path) (right : Option Path)
  | audit (path : Path)
  | run (request : Request)
  deriving BEq

inductive UsageError where
  | invalid
  | audit
  deriving BEq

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
  if cmd == "vdts" then
    if args.size == 2 && #["--help", "-h"].contains (text args.back!) then
      return .vdtsHelp
    if h : args.size = 3 then
      if text args[1] == "prove" then return .vdts args[2] none
    if h : args.size = 4 then
      if text args[1] == "replay" then return .vdts args[2] (some args[3])
    if h : 7 ≤ args.size then
      if text args[1] == "compile" && text args[3] == "--target-triple" &&
          text args[5] == "--data-layout" && (args.size == 7 ||
            (args.size == 8 && text args.back! == "--emit-proof")) then
        let triple := text args[4]
        let layout := text args[6]
        if triple.isEmpty || layout.isEmpty then throw .invalid
        return .vdtsCompile args[2] ⟨triple,layout⟩ (args.size == 8)
    throw .invalid
  if cmd == "contract" then
    if args.size == 2 && #["--help", "-h"].contains (text args.back!) then
      return .contractHelp
    if h : args.size = 3 then
      if text args[1] == "check" then return .contract args[2] none
    if h : args.size = 4 then
      if text args[1] == "compare" then return .contract args[2] (some args[3])
    throw .invalid
  if cmd == "audit-lean" then
    if h : args.size = 2 then return .audit args[1]
    throw .audit
  let build := cmd == "build"
  unless build || cmd == "check" do throw .invalid
  let mut input := none
  let mut manifest := none
  let mut libraries := #[]
  let mut triple := none
  let mut layout := none
  let mut req : Request := { mode := if build then "llvm-build" else "check", program := .files .empty #[] }
  let mut printRevision := false
  let mut llvm := none
  let mut skip := false
  for i in [1:args.size] do
    if skip then
      skip := false
      continue
    let bytes := args[i]!
    if !isFlag bytes then
      if input.isSome then throw .invalid
      input := some bytes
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
      let value := if skip then args[i + 1]?.getD .empty else (flag.drop "--mode=".length).toString.toUTF8
      let some mode := (Verification.Mode.ofName value).toOption | throw .invalid
      if req.verification.isSome then throw .invalid
      req := { req with verification := some mode }
    else
      let some value := args[i + 1]? | throw .invalid
      if isFlag value then throw .invalid
      skip := true
      match flag with
      | "--lib" => libraries := libraries.push value
      | "--dep" =>
        if value.isEmpty then throw .invalid
        req := { req with dependencies := req.dependencies.push value }
      | "--manifest-path" =>
        if manifest.isSome then throw .invalid
        manifest := some value
      | "-o" =>
        if !build || req.output.isSome then throw .invalid
        req := { req with output := some value }
      | "--openblas-prefix" =>
        if !build || req.openblas.isSome || value.isEmpty then throw .invalid
        req := { req with openblas := some value }
      | "--native-cc" =>
        if !build || req.nativeCC.isSome || value.isEmpty then throw .invalid
        req := { req with nativeCC := some value }
      | "--expect-function-revision" =>
        if req.expectedRevision.isSome || value.isEmpty then throw .invalid
        req := { req with expectedRevision := some value }
      | "--target-triple" =>
        if triple.isSome || (text value).isEmpty then throw .invalid
        triple := some (text value)
      | "--data-layout" =>
        if layout.isSome || (text value).isEmpty then throw .invalid
        layout := some (text value)
      | _ => throw .invalid
  if build && req.output.isNone then throw .invalid
  let program ← match input, manifest with
    | some file, none => pure (.files file libraries)
    | none, some file => if libraries.isEmpty && req.dependencies.isEmpty then pure (.package file) else throw .invalid
    | _, _ => throw .invalid
  if req.expectedRevision.isSome && (printRevision || llvm == some "llvm-proof-input") then
    throw .invalid
  if req.verification.isSome then
    if !build then
      if llvm.isSome || printRevision then throw .invalid
      llvm := some "llvm-proof-input"
    if req.expectedRevision.isSome then throw .invalid
  if printRevision && llvm.isSome then throw .invalid
  let target ← match !build && llvm.isSome && llvm != some "native-check", triple, layout with
    | true, some name, some data => pure (some ⟨name,data⟩)
    | false, none, none => pure none
    | _, _, _ => throw .invalid
  let mode := if printRevision then "function-revision" else llvm.getD req.mode
  return .run { req with mode, program, target }

@[extern "vastitas_args"] opaque arguments : BaseIO (Array ByteArray)

end Vastitas.CLI

open Vastitas.CLI Vastitas.Host in
def main : IO UInt32 := do
  let act (work : IO Unit) : IO UInt32 := do
    try
      context installHandlers fun _ => "E_BACKEND: cannot install signal handlers"
      work
      return 0
    catch e =>
      IO.eprintln (toString e)
      let signal ← interrupted
      return if signal == 0 then 1 else 128 + signal
  try
    let version := (← Embedded.identity).version
    match parse (← arguments) with
    | .ok .help => return ← act (say (usage version).toUTF8 "cannot write help")
    | .ok .version =>
      let text := s!"vastitas {version} (wire protocol {Vastitas.Frontend.Wire.protocol})\n"
      return ← act (say text.toUTF8 "cannot write the version")
    | .ok .vdtsHelp =>
      let text := "vastitas vdts prove INPUT.vdts > Proof.lean\n" ++
        "vastitas vdts replay INPUT.vdts Proof.lean\n" ++
        "vastitas vdts compile INPUT.vdts --target-triple TRIPLE --data-layout LAYOUT [--emit-proof]\n"
      return ← act (say text.toUTF8 "cannot write help")
    | .ok (.vdts path proof) => return ← act (Vastitas.VDTS.run path proof)
    | .ok (.vdtsCompile path target emitProof) =>
      return ← act (Vastitas.VDTS.run path none (some target) emitProof)
    | .ok .contractHelp =>
      let text := "vastitas contract check SPEC\nvastitas contract compare A B  (does A refine B?)\n"
      return ← act (say text.toUTF8 "cannot write help")
    | .ok (.contract a b) => return ← act (Vastitas.Contract.run a b)
    | .ok (.audit path) => return ← act (Audit.audit path)
    | .ok (.run request) => return ← act (run request)
    | .error reason =>
      IO.eprintln (reason.render version)
      return 1
  catch _ => return 1
