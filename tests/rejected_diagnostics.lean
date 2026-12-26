import tests.common

/-! The packages under `tests/emit_corpus/rejected/` pass the frontend and are
rejected by the kernel. This test runs `vastitas check` on each one with the
built kernel and pins the exit code, standard output and standard error
(code, message and notes) in `tests/fixtures/rejected/<package>.txt`. The
format is the `cli.txt` that `scripts/capture_emit.py` writes, with the
checkout root written as `<ROOT>`. A diagnostic change is intentional only
when the expectations are regenerated with
`VASTITAS_UPDATE_REJECTED_FIXTURES=1 lake test -- --file rejected_diagnostics`
and their diff is reviewed. -/
namespace Vastitas.Test.RejectedDiagnostics

open Lean (Json toJson)
open System (FilePath)

def CORPUS : String := "tests/emit_corpus/rejected"

def EXPECTED : String := "tests/fixtures/rejected"

/-- The checkout root written as `<ROOT>`, as `normalize` in
`scripts/capture_emit.py` does. The driver reports canonical paths, so the
canonical root is replaced before the root as Cargo spells it. -/
def normalize (bytes : ByteArray) : IO String := do
  let canonical ← IO.FS.realPath (← root)
  return ((Host.lossy bytes).replace canonical.toString "<ROOT>").replace (← root).toString "<ROOT>"

/-- The names in `directory` of the entries that `keep` selects, sorted. -/
def names (directory : FilePath) (keep : FilePath → IO (Option String))
    : IO (Std.TreeSet String) := do
  return Std.TreeSet.ofArray (← (← directory.readDir).filterMapM (fun entry => keep entry.path))

@[test] def rejected_primitive_calls_keep_their_diagnostics : IO Unit := do
  expect! (← (← kernelPath).isFile),
    "Build backend first: lake -d lean-kernel build vastitas-kernel"
  let regenerate ← regenerateFixture "VASTITAS_UPDATE_REJECTED_FIXTURES"
  let packages ← names ((← root) / CORPUS) fun path =>
    return if ← (path / "Vastitas.toml").isFile then path.fileName else none
  expect! !packages.isEmpty, s!"no package under {CORPUS}"
  let mut failures := #[]
  for name in packages do
    let manifest := (← root) / CORPUS / name / "Vastitas.toml"
    -- The frontend accepts the package: with no executable at the
    -- configured kernel path, `check` fails only when it starts the kernel.
    let absent ← Scratch.empty "rejected backend"
    let output ← (← cli).args #["check", "--manifest-path"]
        |>.arg manifest
        |>.env "VASTITAS_KERNEL" (absent.path / "no kernel")
        |>.output
    assertFirstCode output.err "E_BACKEND"
    let output ← (← cli).args #["check", "--manifest-path"]
        |>.arg manifest
        |>.env "VASTITAS_KERNEL" (← kernelPath)
        |>.output
    let stderr ← normalize output.stderr
    expect! !output.success && !(diagnosticCodes stderr).isEmpty,
      s!"{name}: the kernel must reject the package with a diagnostic\n{stderr}"
    assertSourceNames stderr
    let code ← output.code.mustOr s!"{name}: check ended by a signal"
    let actual :=
        s!"exit {code}\n--- stdout ---\n{(← normalize output.stdout)}--- stderr ---\n{stderr}"
    let path := (← root) / EXPECTED / s!"{name}.txt"
    if regenerate then
      IO.FS.createDirAll (← path.parent.must)
      write path actual
    let expected ← read path
    if actual != expected then
      failures := failures.push s!"{name}: `check` output differs from {EXPECTED}/{name}.txt\n\
                 expected:\n{expected}actual:\n{actual}"
  expect! failures.isEmpty, failures.joined "\n"
  -- An expectation without a package would pin nothing.
  let expectations ← names ((← root) / EXPECTED) fun path =>
    return if path.extension == some "txt" then path.fileStem else none
  expect! expectations == packages,
    s!"{EXPECTED} must hold one expectation for each package under {CORPUS}"

end Vastitas.Test.RejectedDiagnostics
