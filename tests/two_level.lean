import tests.common

/-! The Stage 6 acceptance program (#841), `examples/packages/nature/two-level/`, as
an application of copies of the standard library and of `nature`: it
checks, builds and shows the exact prediction of its model at each data
point; a changed calibration makes its comparison stale (C9), the std
code stays the same without its `nature` declarations, and the
comparison recorded again is accepted; and each mutation of a value that
`main` expects, of the verdict or of a measured value is caught. -/
namespace Vastitas.Test.TwoLevel

open Lean (Json toJson)
open System (FilePath)

def EXAMPLE : String := "examples/packages/nature/two-level/src/main.vast"

def MANIFEST : String :=
  "[package]\nedition = \"2026\"\nname = \"two_level\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n\n[dependencies]\nstd = { path = \"../stdlib\" }\nnature = { path = \"../nature\" }\n"

/-- The fingerprint that the example records for its calibration. -/
def FINGERPRINT : String := "fnv1a64:fd1f7edd812db49f"

/-- The values that `main` expects, as it writes them, and the line that it
shows for each: the average Ω²/(2(Δ² + Ω²)) at Ω = 5/2, which is
25/(8Δ² + 50), for Δ = 0, 1, 2, −1 and 5/2. -/
def EXPECTED : Array (String × String) :=
  #[
    ("reads(resonance, 1, 2)", "avg(at(0, 5)) = (1, 2)"),
    ("reads(one, 25, 58)", "avg(at(2, 5)) = (25, 58)"),
    ("reads(two, 25, 82)", "avg(at(4, 5)) = (25, 82)"),
    ("reads(minus_one, 25, 58)", "avg(at(-2, 5)) = (25, 58)"),
    ("reads(five_halves, 1, 4)", "avg(at(5, 5)) = (1, 4)")]

def source : IO String := do
  read ((← root) / EXAMPLE)

/-- The application `main` in `app/`, with copies of the stdlib and of
`nature`, as in the repository. -/
def app (main : String) : IO Scratch := do
  let s ← stdlibApp "two level" MANIFEST main #[]
  s.copyNature
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def shown : Run := shows (EXPECTED.map (fun (_, line) => line))

/-- The LLVM module that the kernel prints for the application of `s`. -/
def generatedIn (s : Scratch) : IO String := do
  let wire ← s.captured "app/Vastitas.toml" currentProtocol
  return (← lowered wire).ir

/-- The LLVM module that the kernel prints for the application. -/
def generated (main : String) : IO String := do
  generatedIn (← app main)

/-- The text from the line that begins with `start` through the next line
that ends with `;`: one declaration of the example. -/
def declaration (source : String) (start : String) : IO String := do
  let from' ← (source.offset? start).mustOr s!"no `{start}`"
  let to := from' + (← ((source.cut from').offset? ";\n").must) + 2
  return source.cut from' to

/-- The fingerprint that `E_STALE` names as the current one. -/
def currentFingerprint (stderr : String) : IO String := do
  let marker := "its current fingerprint is `"
  let start := (← (stderr.offset? marker).mustOr stderr) + marker.utf8ByteSize
  let end' := (← ((stderr.cut start).offset? '`').must) + start
  return stderr.cut start end'

@[test] def the_acceptance_program_checks_builds_and_shows_the_exact_predictions : IO Unit := do
  let main ← source
  expect! main.contains s!"fingerprint = \"{FINGERPRINT}\""
  expect! (← (← app main).checkBuildAndRun "app/Vastitas.toml") == shown

/-- C9 end to end. A changed calibration makes the recorded comparison stale,
and the diagnostic names the current fingerprint. Without the comparison
the program is accepted, and the generated code is byte identical with
the example's and with that of the program without any `nature`
declaration: the model and the data change no std code. Recorded again
with the current fingerprint, the comparison is accepted. -/
@[test] def a_changed_calibration_is_stale_and_changes_no_std_code : IO Unit := do
  let main ← source
  let changed ← checkedReplace main "measured(frac(5, 2), u = frac(1, 20))"
      "measured(frac(5, 2), u = frac(1, 25))"
  let stderr ← expectCode (← check (← app changed)) "E_STALE"
  let current ← currentFingerprint stderr
  expect! current != FINGERPRINT
  expect! stderr.contains
        s!"the comparison `two_level::C` records the fingerprint `{FINGERPRINT}` of the calibration \
             `two_level::K`, but its current fingerprint is `{current}`",
    stderr
  let comparison ← declaration changed "indexed comparison C"
  let withoutComparison ← checkedReplace changed comparison ""
  success (← check (← app withoutComparison))
  -- The application without its nature declarations and imports.
  let mut stdOnly := main
  for start in #[
    "indexed quantity Frequency",
    "indexed reading r",
    "indexed convention c",
    "indexed model M",
    "indexed calibration K",
    "indexed dataset D",
    "indexed comparison C"] do
    let text ← declaration stdOnly start
    stdOnly := (← checkedReplace stdOnly text "")
  for import' in #[
    "use nature::dimension::Reading;\n",
    "use nature::dimension::T;\n",
    "use nature::model::Model;\n",
    "use nature::errorbar::Calibration;\n",
    "use nature::errorbar::Dataset;\n",
    "use nature::errorbar::Comparison;\n"] do
    stdOnly := (← checkedReplace stdOnly import' "")
  expect! !stdOnly.contains "nature::"
  let example' ← generated main
  expect! (← generated withoutComparison) == example'
  expect! (← generated stdOnly) == example'
  -- Without the dependency on `nature` too.
  let alone ← app stdOnly
  discard <| alone.write "app/Vastitas.toml"
      (← checkedReplace MANIFEST "nature = { path = \"../nature\" }\n" "")
  expect! (← generatedIn alone) == example'
  expect! (← (← app stdOnly).checkBuildAndRun "app/Vastitas.toml") == shown
  let recorded ← checkedReplace changed s!"fingerprint = \"{FINGERPRINT}\""
      s!"fingerprint = \"{current}\""
  expect! (← (← app recorded).checkBuildAndRun "app/Vastitas.toml") == shown

/-- Each mutation is caught. A wrong expected value makes `main` exit with
status 1 after it shows the same lines. The recorded verdict
`inconsistent` is `E_ERRORBAR`. A measured value moved outside its
coverage interval makes the verdict `consistent` wrong (`E_ERRORBAR`) and
`inconsistent` right, under the same fingerprint, since the dataset is
not part of the calibration. -/
@[test] def each_mutation_of_an_expected_value_or_the_verdict_is_caught : IO Unit := do
  let main ← source
  let program ← app main
  let run ← program.checkBuildAndRun "app/Vastitas.toml"
  expect! run == shown
  for (checkText, _) in EXPECTED do
    let wrong := checkText.replaceFirst ", " ", 1 + "
    discard <| program.write "app/main.vast" (← checkedReplace main checkText wrong)
    let mutated ← program.checkBuildAndRun "app/Vastitas.toml"
    expect! mutated.status == 1, wrong
    expect! mutated.stdout == run.stdout, wrong
    expect! mutated.stderr == run.stderr, wrong
  let verdict ← checkedReplace main "verdict = consistent" "verdict = inconsistent"
  let stderr ← expectCode (← check (← app verdict)) "E_ERRORBAR"
  expect! stderr.contains
        "records the verdict `inconsistent`, but every point of the dataset `two_level::D` is consistent",
    stderr
  -- At resonance the prediction is 1/2; 3/5 lies outside 1/2 ± 2·(1/50)
  -- and the propagated uncertainty of omega, which is 0 there.
  let outlier ← checkedReplace main "(delta = 0, value = measured(frac(1, 2), u = frac(1, 50)))"
      "(delta = 0, value = measured(frac(3, 5), u = frac(1, 50)))"
  discard <| expectCode (← check (← app outlier)) "E_ERRORBAR"
  let recorded ← checkedReplace outlier "verdict = consistent" "verdict = inconsistent"
  success (← check (← app recorded))

end Vastitas.Test.TwoLevel
