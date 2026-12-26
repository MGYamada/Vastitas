import tests.common.Diagnostics

/-! The compiler, the packages that it checks and the programs that it builds. -/
namespace Vastitas.Test

open Lean (Json)
open System (FilePath)

/-- The compiler that `lake build` makes, or the one that `VASTITAS_TEST_CLI`
names. `lake build vastitas-check` makes one without LLVM, which is enough
for the tests that only check programs and proofs. -/
def compilerPath : IO FilePath := do
  if let some path ← IO.getEnv "VASTITAS_TEST_CLI" then return path
  let path := (← root) / "target/lake/release/vastitas"
  unless ← path.pathExists do throw <| IO.userError "run `lake build` before the tests"
  return path

/-- The compiler without LLVM. -/
def checkOnlyCompiler : IO Command := do
  let path := (← root) / "target/lake/release/vastitas-check"
  unless ← path.pathExists do throw <| IO.userError "run `lake build vastitas-check` before the tests"
  return .new path

/-- The compiler, without the kernel selection of the environment that runs the
tests: `VASTITAS_KERNEL` and `VASTITAS_KERNEL_ROOT` are removed, so the
compiler uses the built kernel unless a test sets them on the command. -/
def cli : IO Command :=
  return ((Command.new (← compilerPath)).without "VASTITAS_KERNEL").without "VASTITAS_KERNEL_ROOT"

/-- `vastitas <mode> --manifest-path <manifest>`, with `manifest` as given:
absolute, or relative to the directory that runs the tests. -/
def manifestCommand [ToString α] (mode : String) (manifest : α) : IO Command :=
  return ((← cli).args #[mode, "--manifest-path"]).arg manifest

/-- The version of the package, as `lakefile.lean` states it. -/
def packageVersion (place : String := by exact here%) : IO String := do
  let line := (← read "lakefile.lean").textLines.find? (·.contains "version := v!")
  ((line.map (·.pieces '"')).bind (·[1]?)).mustOr s!"{place}: lakefile.lean states no version"

namespace Scratch

/-- Writes package `name` as `<name>/Vastitas.toml` with root `main.vast`. -/
def writePackage (s : Scratch) (name source dependencies : String) : IO Unit := do
  discard <| s.write s!"{name}/Vastitas.toml"
    s!"[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}\n"
  discard <| s.write s!"{name}/main.vast" source

/-- The compiler, run in this directory. -/
def cli (s : Scratch) : IO Command := return (← Test.cli).within s.path

/-- `vastitas <mode> --manifest-path <manifest>`, run in this directory, so that
`manifest` and every path the command prints are relative to it. -/
def command (s : Scratch) (mode manifest : String) : IO Command :=
  return (← manifestCommand mode manifest).within s.path

/-- Checks the package of `manifest`, relative to this directory. -/
def checkManifest (s : Scratch) (manifest : String) : IO Output := do (← s.command "check" manifest).output

/-- Builds the package of `manifest` to `program` in this directory and runs
it. The build must succeed; returns what the program did. -/
def buildAndRun (s : Scratch) (manifest : String) (place : String := by exact here%) : IO Run := do
  success (← ((← s.command "build" manifest).args #["-o", "program"]).output) place
  ran (← (Command.new (s.path / "program")).output) place

/-- `buildAndRun` after a successful check of `manifest`. -/
def checkBuildAndRun (s : Scratch) (manifest : String) (place : String := by exact here%) : IO Run := do
  success (← s.checkManifest manifest) place
  s.buildAndRun manifest place

end Scratch

/-- Read the installed linker's section with the qualified SDK, independently of
the driver's record writer. objcopy writes its output to a scratch copy. -/
def nativeBuildRecord (program : FilePath) : IO Json := do
  let directory ← program.parent.must
  let sdk : FilePath ← (← IO.getEnv "LLVM_SYS_231_PREFIX").mustOr "qualified LLVM SDK"
  let part := if System.Platform.isOSX then "__TEXT,__vastitas" else ".vastitas.build"
  let dump := (Command.new (sdk / "bin/llvm-objcopy")).args
    #["--dump-section", s!"{part}=native-build.json", program.toString, "objcopy-program"]
  success (← (dump.within directory).output)
  parseBytes (← IO.FS.readBinFile (directory / "native-build.json"))

/-- The TOML file `path` as JSON, read by Python's `tomllib`. -/
def toml (path : FilePath) : IO Json := do
  let code := "import json, sys, tomllib; json.dump(tomllib.load(sys.stdin.buffer), sys.stdout)"
  let output ← (((Command.new "python3").args #["-c", code]).stdin (← IO.FS.readBinFile path)).output
  success output
  parseBytes output.stdout

def check (source filename : String) : IO Output := do
  let scratch ← Scratch.empty "check"
  (((← cli).arg "check").arg (← scratch.write filename source)).output

def reject (source code filename : String) (place : String := by exact here%) : IO String := do
  let output ← check source filename
  if output.success then Harness.fail place s!"accepted invalid source: {source}"
  let message ← expectCode output code place
  unless message.contains s!"{filename}:" do Harness.fail place s!"missing source location: {message}"
  return message

/-- True when `variable=1` asks a golden test to rewrite its fixture. Refused
under CI: the test would then compare the fixture only with itself. -/
def regenerateFixture (variable' : String) : IO Bool := do
  let requested := (← IO.getEnv variable') == some "1"
  expect! !(requested && (← IO.getEnv "CI").isSome),
    s!"{variable'}=1 is refused under CI; regenerate fixtures locally and commit them"
  return requested

/-- Replaces `from'` with `to`, failing if `from'` is absent. A silent no-op
replacement would turn a mutation or equivalence test vacuous. -/
def checkedReplace (source from' to : String) (place : String := by exact here%) : IO String := do
  unless source.contains from' do Harness.fail place s!"replacement target is absent: {from'.quote}"
  return source.replace from' to

/-- The pinned OpenBLAS prefix that the numerical CI jobs name in
`VASTITAS_TEST_OPENBLAS_PREFIX`. The tests that need it are ignored
elsewhere. -/
def openblasPrefix : IO String := do
  (← IO.getEnv "VASTITAS_TEST_OPENBLAS_PREFIX").mustOr "VASTITAS_TEST_OPENBLAS_PREFIX names no OpenBLAS prefix"

/-- `--native-cc` with the native compiler that a numerical CI job names in
`VASTITAS_TEST_NATIVE_CC`; no option where the job names none. -/
def nativeCcOptions : IO (Array String) := do
  let cc := (← IO.getEnv "VASTITAS_TEST_NATIVE_CC").filter (· != "")
  return (cc.map fun cc => #["--native-cc", cc]).getD #[]

/-- The build options of a numerical package in the numerical CI jobs: the
pinned OpenBLAS prefix and the native compiler that the job names. -/
def numericalBuildOptions : IO (Array String) :=
  return #["--openblas-prefix", ← openblasPrefix] ++ (← nativeCcOptions)

/-- Port a binary64 fixture whose component values also have exact binary32
encodings. Layout offsets, when present, are byte counts chosen by the caller. -/
def binary32Fixture (source : String) : IO String := do
  let mut source := source.replace "F64<" "F32<"
  for (wide, narrow) in #[("f64_bits(", "f32_bits("), ("complex_bits(", "complex32_bits(")] do
    let first :: parts := (source.pieces wide).toList | continue
    source := first
    for part in parts do
      let (components, after') ← (part.splitOnce? ")").must
      let words ← (components.pieces ",").mapM fun component => do
        let bits ← component.trimmed.toNat?.must
        let value := (Float.ofBits bits.toUInt64).toFloat32
        expect! value.toFloat.toBits.toNat == bits, "inexact fixture component"
        return toString value.toBits
      source := source ++ narrow ++ words.joined ", " ++ ")" ++ after'
  return source

/-- Builds the flat program `source` with `libraries` and runs it; it must do
what `expected` says. -/
def native (source : String) (libraries : Array FilePath) (expected : Run) (filename : String)
    (place : String := by exact here%) : IO Unit := do
  let scratch ← Scratch.empty "native"
  let program := scratch.path / "native program"
  let build := (((← cli).arg "build").arg (← scratch.write filename source)).args #["-o", program.toString]
  success (← (libraries.foldl (init := build) fun build library => (build.arg "--lib").arg library).output) place
  let result ← ran (← (Command.new program).output) place
  unless result == expected do Harness.fail place s!"{repr result}, not {repr expected}: {source}"

/-- A program that the checker accepts and that the build refuses with
`E_LIMIT`: one block of it needs more than 4096 SSA slots. The entry returns 0. -/
def beyondTheBlockSlots : String :=
  let steps := (List.range' 1 4089).map fun i => s!"let x{i} = x{i - 1} + 1;\n"
  "fn main() -> Int {\nlet x0 = 1;\n" ++ String.join steps ++ "if x4089 == 4090 { 0 } else { 1 }\n}"

/-- A build that ends with the diagnostic `code` and leaves the file at its
output path as it was. Refusal is a build outcome, never a successful
execution. -/
def refusedBuild (build : Command) (program : FilePath) (code : String) (place : String := by exact here%) :
    IO String := do
  IO.FS.writeFile program "previous executable"
  let result ← (build.args #["-o", program.toString]).output
  let diagnostic ← expectCode result code place
  expect! result.stdout.isEmpty
  expect! (← IO.FS.readFile program) == "previous executable"
  return diagnostic

end Vastitas.Test
