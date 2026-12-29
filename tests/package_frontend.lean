import tests.common

/-! The fixtures pin the public CLI on 38f89d9a, the last compiler with a Rust
parser for packages. `request.json` is the kernel's stdin for the package
`app`, and `revision.json` is its `--print-function-revision` output.
`programs.json` holds small programs that together have every form of
request and every diagnostic that the test suite of that compiler had,
each with the SHA-256 of its request or with its diagnostics. One of them
declares every primitive, and others call each primitive with a missing, an
additional or an unnamed argument. A diagnostic that depends on the file
system of the host is not among them. The two reserved-marker diagnostics
use CInfReal because ordinary coefficient module names are legal. The v0.1.7
overlay lists the exact rejections of retired output forms and pins the
equivalent callback inputs. -/
namespace Vastitas.Test.PackageFrontend

open Lean (Json toJson)
open System (FilePath)

partial def copy (from' : FilePath) (to : FilePath) : IO Unit := do
  IO.FS.createDirAll to
  for entry in ← from'.readDir do
    let target := to / entry.fileName
    if ← entry.path.isDir then copy entry.path target else copyFile entry.path target

/-- A copy of the packages `app`, `edits` and `library`. -/
def packages : IO Scratch := do
  let s ← Scratch.empty "Lean package frontend"
  for package in #["app", "edits", "library"] do
    let fixture := (← root) / "tests/fixtures/packages-v013" / package
    copy
        fixture (s.path / package)
  return s

def REQUEST : IO String := read "tests/fixtures/packages-v013/request.json"

def REVISION : IO String := read "tests/fixtures/packages-v013/revision.json"

def PROGRAMS : IO String := read "tests/fixtures/packages-v013/programs.json"

@[test] def check_and_build_send_one_identical_package_request_for_independent_replay : IO Unit := do
  let s ← packages
  let manifest := s.path / "app/Vastitas.toml"
  let bytes ← capturedBytes (← manifestCommand "check" manifest)
  expect! (← utf8 bytes) == (← REQUEST)
  let mut build ← manifestCommand "build" manifest
  build := build.arg "-o" |>.arg (s.path / "program")
  expect! (← capturedBytes build) == bytes
  success (← kernelBytes "check" bytes)
  let request ← parseBytes bytes
  let place := fun (suffix : String) => do
    let files ← request["root_source"]["files"].items
    let file ← (← files.findIdxM?
        (fun file => do return (← file["path"].text).endsWith suffix)).mustOr s!"no file {suffix}"
    return s!"/root_source/files/{file}"
  let library ← place "library@1.0.0-rc.1/src/lib.vast"
  let text ← request.pointer s!"{library}/text"
  let changed := (← text.text).replace "to edits" "to other"
  expect! text != changed
  let target := fun (edge : Nat) => s!"/packages/2/dependencies/{edge}/target"
  let targets ← #[0, 1].mapM (fun edge => request.pointer (target edge))
  for changes in #[
    #[(s!"{library}/text", toJson changed)],
    #[(s!"{library}/offset", json% 0)],
    #[(target 0, (← targets[1]?.must)), (target 1, (← targets[0]?.must))],
    #[(target 0, (← targets[1]?.must))],
    #[("/packages/2/dependencies", json% [])],
    #[("/packages/0/version", json% "9.0.0")],
    #[("/packages/1/name", json% "other")]] do
    let tampered ← Place.of request
    for (pointer, value) in changes do
      let field ← tampered.pointer pointer
      expect! (← field.get) != value, pointer
      field.set value
    let response ← kernel (← tampered.get) "check"
    expect! response["ok"] == false, s!"accepted {repr changes}"
  let retired ← Place.of request
  retired["version"].set (toJson (currentProtocol - 1))
  assertWireRejected (← kernel (← retired.get) "check") "E_PROTOCOL"

@[test] def the_previous_package_revision_replays_and_covers_every_package : IO Unit := do
  let s ← packages
  let manifest := s.path / "app/Vastitas.toml"
  let printed ← (← manifestCommand "check" manifest).arg "--print-function-revision" |>.output
  success printed
  expect! (← utf8 printed.stdout) == (← REVISION)
  let revision := s.path / "revision.json"
  write revision (← REVISION)
  let program := s.path / "program"
  let pinned := fun action => do
    let mut command ← manifestCommand action manifest
    command := command.arg "--expect-function-revision" |>.arg revision
    if action == "build" then
      command := command.arg "-o" |>.arg program
    command.output
  success (← pinned "check")
  -- The build with the matching revision runs the resource entry of `app`,
  -- whose last statement is `value { 7 }`.
  success (← pinned "build")
  let result ← (Command.new program).output
  expect! (← ran result) == exits 7
  write program "installed"
  let edits := s.path / "edits/main.vast"
  let original ← read edits
  write edits (original.replace "x + y" "x - y")
  for action in #["check", "build"] do
    discard <| expectCode (← pinned action) "E_FUNCTION_REVISION"
  expect! (← IO.FS.readBinFile program) == "installed".toUTF8

/-- The frontend and the kernel do not import each other. -/
@[test] def the_frontend_reserves_the_strict_keywords_of_the_kernel : IO Unit := do
  let words := fun (file : String) (name : String) => show IO (Array String) from do
    let module ← read ((← root) / file)
    let list := (module.pieces s!"def {name} : List String :=")[1]?
    let list ← list.mustOr s!"{file} has no list {name}"
    let list ← (list.pieces ']')[0]?.must
    let parts := list.pieces "\""
    return ((Array.range (parts.size / 2)).filterMap (parts[2 * · + 1]?)).sorted
  let kernel ← words "lean-kernel/VastitasKernel/Keywords.lean" "strictKeywords"
  expect! kernel.size == 21
  expect! (← words "cli/Frontend/Parser.lean" "keywords") == kernel

/-- Every program gives the request or the diagnostics of the Rust frontend.
The words of `indexed` declarations have a meaning only at their own places
and name modules, functions and parameters elsewhere. -/
@[test] def the_words_of_indexed_declarations_are_ordinary_names : IO Unit := do
  let WORDS := #[
    "affine",
    "basis",
    "branch",
    "calibration",
    "comparison",
    "cotangent",
    "dataset",
    "endomorphism",
    "family",
    "frame",
    "frame_covector",
    "frame_map",
    "frame_vector",
    "free_module",
    "marker",
    "metric_form",
    "model",
    "morphism",
    "physical_metric",
    "primitive",
    "reading",
    "smooth",
    "spectrum",
    "tangent",
    "transition_average"]
  let mut source := ""
  let mut parameters := "mod parameters {\n"
  let mut sum := "0"
  for (i, word) in WORDS.enumerated do
    source := source ++ s!"mod {word} \{ pub fn {word}(x: Int) -> Int \{ x } }\n"
    parameters := parameters ++ s!"pub fn f{i}({word}: Int) -> Int \{ {word} }\n"
    sum := sum ++ s!" + {word}::{word}(parameters::f{i}(1))"
  source := source ++ s!"{parameters}}\nfn main() -> Int \{ {sum} }\n"
  let s ← Scratch.empty "indexed words"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"app\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"
  discard <| s.write "main.vast" source
  success (← s.checkManifest "Vastitas.toml")

@[test] def recorded_programs_keep_their_requests_and_diagnostics : IO Unit := do
  let originals ← (← parseJson (← PROGRAMS)).items
  let output ← parseJson (← read "tests/fixtures/packages-v017/output.json")
  let mut programs := #[]
  for program in originals, i in [:originals.size] do
    if let some why := output["retired"][toString i].text? then
      expect! why.contains "E_EFFECT"
      programs := programs.push (Json.mkObj [("manifest", program["manifest"]),
        ("files", program["files"]), ("error", toJson why)])
    else if let some message := output["resource_diagnostics"][toString i].text? then
      -- A scalar slot now also accepts represented reals and complex values.
      -- Keep the location and code of each rejection in the original corpus.
      let (prefix', _) ← ((← program["error"].text).splitOnce? ": resource ").must
      expect! message.startsWith (prefix' ++ ": resource ")
      programs := programs.push (program.setObjVal! "error" (toJson message))
    else if let some digest := output["accepted"][toString i].text? then
      -- The original syntax of a String initializer is now supported.
      expect! program["error"].text?.any (·.contains "string literals")
      programs := programs.push (program.setObjVal! "request_sha256" (toJson digest))
    else programs := programs.push program
  let migrated ← output["migrated"].items
  expect! originals.size == 497 && migrated.size == 8
  programs := programs ++ migrated
  let run := fun (program : Json) => show IO (Option String) from do
    let s ← Scratch.empty "pinned program"
    for (name, text) in ← program["files"].fields do
      let path := s.path / name
      IO.FS.createDirAll (← path.parent.must)
      write path (← text.text)
    let mut command ← s.cli
    command := command.args #["check", "--manifest-path"]
    command := command.arg (← program["manifest"].text)
    if let some digest := program["request_sha256"].text? then
      let request ← capturedBytes command
      let found := s!"{(← sha256 request)}"
      if found != digest then
        return some s!"another request for {program.compress}:\n{Host.lossy request}"
      return none
    let output ← command.env "VASTITAS_KERNEL" (s.path / "absent") |>.output
    let base := s!"{(← IO.FS.realPath s.path)}/"
    let stderr ← utf8 output.stderr
    let expected ← program["error"].text
    if output.success || stderr.replace base "{root}/" != expected then
      return some s!"another error for {program.compress}:\n{stderr}"
    return none
  let workers ← (programs.chunks (programs.size / 6 + 1)).mapM fun part =>
    IO.asTask (prio := .dedicated) (part.filterMapM run)
  let failures := (← workers.mapM fun worker => IO.ofExcept worker.get).flatten
  expect! failures.isEmpty, failures.joined "\n"

/-- Reading a decimal number takes quadratic time in its length. A number with
a bound is therefore refused by its length: these ran for minutes otherwise. -/
@[test] def long_numbers_are_refused_before_they_are_read : IO Unit := do
  let digits := "9".times 4000000
  let started ← IO.monoMsNow
  for slots in #[s!"{digits}, 1", s!"0, {digits}"] do
    let s ← Scratch.empty "long constraint slot"
    s.writePackage "app"
        s!"indexed family Same(object(Grid), object(Grid)) = token constraints(same_object({slots}));"
        ""
    let output ← (← manifestCommand "check" (s.path / "app/Vastitas.toml")).output
    let error ← expectCode output "E_LIMIT"
    expect! error.contains "constraint slot exceeds the supported range", error
  let elapsed := (← IO.monoMsNow) - started
  expect! elapsed < 20000, s!"{elapsed} ms"

end Vastitas.Test.PackageFrontend
