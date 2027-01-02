import tests.common

/-! The Stage 6 (#841) source forms through the public source path:
the transition average of `std::linalg::spectral` and its observation
`average_at`, the convention and the model of `nature::model`, and the
calibration, the dataset and the comparison of `nature::errorbar`. The
frontend parses each form into the wire record that the kernel decodes;
these tests capture the wire, check its records, submit it to the kernel
and forge it, and check, build and run the two-level model of the plan:
H = (Δ/2)σz + (Ω/2)σx on
Affine(2)[delta, omega], prepared in g and observed in e, with the
average Ω²/(2(Δ² + Ω²)), calibrated at Ω = 5/2 ± 1/20 and compared with
two points. -/
namespace Vastitas.Test.PhysicalModels

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String :=
  "[package]\nedition = \"2026\"\nname = \"two_level\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"

/-- The objects, the families and the `std` declarations of the model. -/
def STD : String := "// The two-level field of Stage 6 (#841).
indexed marker CInfReal;
indexed implementation SmoothR(CInfReal, smooth_affine) capabilities();
indexed classification CInfAffine { parents(); domain(SmoothR); };
indexed family Smooth(object(CInfAffine), object(CInfAffine))
    = smooth constraints(canonical(0), canonical(1));
indexed family FreeModule(object(CInfAffine)) = free_module constraints(canonical(0));
indexed family Endomorphism(object(CInfAffine)) = endomorphism constraints(canonical(0));
indexed family Spectrum(object(CInfAffine)) = spectrum constraints(canonical(0));
indexed family Branch(object(CInfAffine)) = branch constraints(canonical(0));
indexed family TransitionAverage(object(CInfAffine)) = transition_average constraints(canonical(0));
indexed family Reading(object(CInfAffine)) = reading constraints(canonical(0));
indexed family Model(object(CInfAffine)) = model constraints(canonical(0));
indexed family Calibration(object(CInfAffine)) = calibration constraints(canonical(0));
indexed family Dataset(object(CInfAffine)) = dataset constraints(canonical(0));
indexed family Comparison(object(CInfAffine)) = comparison constraints(canonical(0));
indexed affine Pt(SmoothR) = Affine(0)[];
indexed affine Line(SmoothR) = Affine(1)[s];
indexed affine P(SmoothR) = Affine(2)[delta, omega];

indexed free_module V: FreeModule<P> = basis(g, e);
indexed endomorphism H: Endomorphism<P> =
    rows((frac(1, 2) * delta, frac(1, 2) * omega), (frac(1, 2) * omega, -frac(1, 2) * delta)) of V symmetric;
indexed spectrum S: Spectrum<P> = eigen(H, t);
indexed branch B: Branch<P> = simple(S, localize = delta^2 + omega^2, witness = 2 * t, exponent = 1);
indexed average A: TransitionAverage<P> = transition_average(B, from = g, to = e) = ratio(frac(1, 2) * omega^2, delta^2 + omega^2);
indexed primitive plane_at = smooth_int_point(Smooth, P, Pt);
indexed primitive avg = average_at(Smooth, Line, average = A);
"

/-- The declarations of `nature`: the reading, the convention, the model, the
calibration, the dataset and the comparison, whose fingerprint is
`FINGERPRINT`. -/
def NATURE : String := r#"
indexed base_dimension T;
indexed quantity Frequency = T^-1;
indexed reading r: Reading<P> = (delta: Frequency, omega: Frequency);
indexed convention c = hbar_one;
indexed model M: Model<P> = model(hamiltonian = H, reading = r, convention = c, prepare = g, observe = e,
    predicts = A, regime = assume("rotating-wave approximation, drive far below the transition frequency"));
indexed calibration K: Calibration<P> = calibrate(omega = measured(frac(5, 2), u = frac(1, 20)),
    method = type_b, reference = "JCGM 100:2008", revision = "rev-1");
indexed dataset D: Dataset<P> = measure(model = M, calibration = K, coverage = 2,
    points = [(delta = 0, value = measured(frac(1, 2), u = frac(1, 50))),
              (delta = 1, value = measured(frac(9, 20), u = frac(1, 50)))]);
indexed comparison C: Comparison<P> = compare(D, calibration = K, fingerprint = "FINGERPRINT", verdict = consistent);
"#

/-- The entry point: the exact average at (1, 2), at resonance (0, 5) and at
the origin, which is off the chart. -/
def MAIN : String := "
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let near = log.show_or_exit(avg(plane_at(1, 2)));
        let resonance = log.show_or_exit(avg(plane_at(0, 5)));
        let off = log.show_or_exit(avg(plane_at(0, 0)));
        0
    })
}
"

/-- What `MAIN` shows. -/
def shown : Run :=
  shows
      #[
        "avg(plane_at(1, 2)) = (2, 5)",
        "avg(plane_at(0, 5)) = (1, 2)",
        "avg(plane_at(0, 0)) = (0, 0)"]

def package (main : String) : IO Scratch := do
  let s ← Scratch.empty "physical models"
  discard <| s.write "Vastitas.toml" MANIFEST
  discard <| s.write "main.vast" main
  return s

def check (s : Scratch) : IO Output := do
  s.checkManifest "Vastitas.toml"

/-- The program with `nature` as given and `fingerprint` recorded. -/
def program (nature : String) (fingerprint : String) : IO String := do
  return s!"{STD}{(← checkedReplace nature "FINGERPRINT" fingerprint)}{MAIN}"

/-- The current fingerprint of the calibration of `nature`, which the
kernel names in the `E_STALE` of a comparison that records another one. -/
def fingerprint (nature : String) : IO String := do
  let stderr ← expectCode (← check (← package (← program nature "stale"))) "E_STALE"
  let start :=
      (← (stderr.offset? "its current fingerprint is `").mustOr stderr) +
          "its current fingerprint is `".utf8ByteSize
  let end' := (← ((stderr.cut start).offset? '`').must) + start
  return stderr.cut start end'

/-- The accepted program, with the current fingerprint. -/
def accepted : IO String := do
  program NATURE (← fingerprint NATURE)

/-- The declaration `name` of the one module of a captured request. -/
def declaration (wire : Json) (name : String) : IO Json := do
  ((← wire["packages"][0]["modules"][0]["indexed_declarations"].items).find?
      (fun (d : Json) => d["name"] == name)).mustOr s!"no declaration {name}"

def withoutSpans (value : Json) : IO Json := do
  let value ← Place.of value
  removeSpans value
  value.get

def p (name : String) : Json := json% {"path": [$(name)]}

def n (value : String) : Json := json% {"op": "natural", "value": $(value)}

def frac (numerator : String) (denominator : String) : Json :=
  json% {"op": "fraction", "numerator": $(numerator), "denominator": $(denominator)}

def pow (name : String) : Json :=
  json% {"op": "pow", "base": {"op": "coordinate", "name": $(name)}, "exponent": "2"}

/-- A program with a Stage 6 form is a request of the one wire protocol, as
every request is (#533): a convention alone, which is no algebraic form,
is accepted. Every form serializes to the record that the kernel decodes. -/
@[test] def the_stage6_forms_serialize_to_their_records : IO Unit := do
  let alone ← package "indexed convention c = hbar_one;\nfn main() -> Int { 0 }\n"
  let wire ← alone.captured "Vastitas.toml" currentProtocol
  expect! wire["version"] == currentProtocol
  expect! (← declaration wire "c")["kind"] == "convention"
  expect! (← declaration wire "c")["value"] == "hbar_one"
  expect! (← kernel wire "check")["ok"] == true
  let source ← accepted
  let fingerprint ← fingerprint NATURE
  let wire ← (← package source).captured "Vastitas.toml" currentProtocol
  let record := fun (name : String) => do
    let record ← Place.of (← withoutSpans (← declaration wire name))
    let object := record
    discard <| object.erase "name"
    discard <| object.erase "public"
    return record
  expect! (← (← record "A").get) ==
      json% {"kind": "transition_average",
       "family": $(p "TransitionAverage"),
       "indices": [$(p "P")],
       "branch": $(p "B"),
       "from": "g",
       "to": "e",
       "numerator": {"op": "product", "factors": [$(frac "1" "2"), $(pow "omega")]},
       "denominator": {"op": "sum", "terms": [$(pow "delta"), $(pow "omega")]}}
  expect! (← (← record "avg").get) ==
      json% {"kind": "primitive",
       "binding": {"op": "average_at",
        "map_family": $(p "Smooth"),
        "line": $(p "Line"),
        "average": $(p "A")}}
  expect! (← (← record "M").get) ==
      json% {"kind": "model",
       "family": $(p "Model"),
       "indices": [$(p "P")],
       "hamiltonian": $(p "H"),
       "reading": $(p "r"),
       "convention": $(p "c"),
       "prepare": "g",
       "observe": "e",
       "predicts": $(p "A"),
       "regime": "rotating-wave approximation, drive far below the transition frequency"}
  expect! (← (← record "K").get) ==
      json% {"kind": "calibration",
       "family": $(p "Calibration"),
       "indices": [$(p "P")],
       "parameters": [{"coordinate": "omega",
         "value": $(frac "5" "2"),
         "uncertainty": $(frac "1" "20")}],
       "method": "type_b",
       "reference": "JCGM 100:2008",
       "revision": "rev-1"}
  expect! (← (← record "D").get) ==
      json% {"kind": "dataset",
       "family": $(p "Dataset"),
       "indices": [$(p "P")],
       "model": $(p "M"),
       "calibration": $(p "K"),
       "coverage": $(n "2"),
       "points": [{"coordinates": [{"coordinate": "delta", "value": $(n "0")}],
         "value": $(frac "1" "2"),
         "uncertainty": $(frac "1" "50")},
        {"coordinates": [{"coordinate": "delta", "value": $(n "1")}],
         "value": $(frac "9" "20"),
         "uncertainty": $(frac "1" "50")}]}
  expect! (← (← record "C").get) ==
      json% {"kind": "comparison",
       "family": $(p "Comparison"),
       "indices": [$(p "P")],
       "dataset": $(p "D"),
       "calibration": $(p "K"),
       "fingerprint": $(fingerprint),
       "verdict": "consistent"}
  expect! (← kernel wire "check")["ok"] == true

/-- The two-level model is accepted, and its program shows the exact average
on the chart and the failure value off it. -/
@[test] def the_two_level_model_checks_builds_and_runs : IO Unit := do
  let fingerprint ← fingerprint NATURE
  expect! fingerprint.startsWith "fnv1a64:", fingerprint
  expect! fingerprint.utf8ByteSize == "fnv1a64:".utf8ByteSize + 16, fingerprint
  expect! (← (← package (← accepted)).checkBuildAndRun "Vastitas.toml") == shown

/-- C9: a changed calibration makes the recorded comparison stale, and the
diagnostic names the current fingerprint; without the comparison the
program is accepted, and its generated code is that of the program
without any `nature` declaration; recorded again it is accepted. -/
@[test] def a_changed_calibration_makes_the_comparison_stale : IO Unit := do
  let old ← fingerprint NATURE
  let changed ← checkedReplace NATURE "measured(frac(5, 2), u = frac(1, 20))"
      "measured(3, u = frac(1, 20))"
  let current ← fingerprint changed
  expect! old != current
  let stderr ← expectCode (← check (← package (← program changed old))) "E_STALE"
  expect! stderr.contains
        s!"E_STALE: the comparison `two_level::C` records the fingerprint `{old}` of the calibration \
             `two_level::K`, but its current fingerprint is `{current}`",
    stderr
  let comparison ← (changed.textLines.find? (·.startsWith "indexed comparison")).must
  let without ← checkedReplace changed comparison ""
  let emitted := fun (source : String) => do
    let response ← lowered (← (← package source).captured "Vastitas.toml" currentProtocol)
    return response.ir
  expect! (← emitted s!"{STD}{without}{MAIN}") == (← emitted s!"{STD}{MAIN}")
  expect! (← (← package (← program changed current)).checkBuildAndRun "Vastitas.toml") == shown

/-- The kernel recomputes the verdict: a consistent dataset recorded as
inconsistent is `E_ERRORBAR`, and so is an inconsistent point recorded as
consistent, which the diagnostic names. -/
@[test] def a_wrong_verdict_is_rejected : IO Unit := do
  let fingerprint ← fingerprint NATURE
  let inconsistent ← checkedReplace NATURE "verdict = consistent" "verdict = inconsistent"
  let stderr ← expectCode (← check (← package (← program inconsistent fingerprint))) "E_ERRORBAR"
  expect! stderr.contains
        "records the verdict `inconsistent`, but every point of the dataset `two_level::D` is consistent",
    stderr
  let far ← checkedReplace NATURE "measured(frac(9, 20), u = frac(1, 50))"
      "measured(frac(3, 5), u = frac(1, 50))"
  let stderr ← expectCode (← check (← package (← program far fingerprint))) "E_ERRORBAR"
  expect! stderr.contains
        "records the verdict `consistent`, but the point 2 of the dataset `two_level::D`",
    stderr
  let recorded ← checkedReplace far "verdict = consistent" "verdict = inconsistent"
  success (← check (← package (← program recorded fingerprint)))

/-- A dataset of more than `datasetPoints` points is the frontend's `E_LIMIT`
at its points, before the request is written; a forged request beyond
the limit is the kernel's `E_LIMIT`. -/
@[test] def the_points_of_a_dataset_are_bounded : IO Unit := do
  let points := fun (count : Nat) =>
    (Array.replicate count "(delta = 0, value = measured(frac(1, 2), u = frac(1, 50)))").joined ", "
  let dataset := fun (count : Nat) => do
    return s!"{STD}{(← checkedReplace (NATURE.replace "FINGERPRINT" "x")
            "points = [(delta = 0, value = measured(frac(1, 2), u = frac(1, 50))),\n              (delta = 1, value = measured(frac(9, 20), u = frac(1, 50)))]"
            s!"points = [{points count}]")}{MAIN}"
  let stderr ← expectCode (← check (← package (← dataset 65))) "E_LIMIT"
  expect! stderr.contains "main.vast:" &&
        stderr.contains
            "E_LIMIT: a dataset has at most 64 points (`datasetPoints`), but this one has 65",
    stderr
  -- At the limit the program is accepted with the current fingerprint of its
  -- calibration.
  let atLimit ← checkedReplace NATURE
      "points = [(delta = 0, value = measured(frac(1, 2), u = frac(1, 50))),\n              (delta = 1, value = measured(frac(9, 20), u = frac(1, 50)))]"
      s!"points = [{points 64}]"
  success (← check (← package (← program atLimit (← fingerprint atLimit))))
  -- A forged request with one more point is the kernel's limit.
  let wire ← (← package (← dataset 64)).captured "Vastitas.toml" currentProtocol
  let forged ← Place.of wire
  let index ← ((← wire["packages"][0]["modules"][0]["indexed_declarations"].items).findIdx?
      (fun (d : Json) => d["name"] == "D")).must
  let points ← forged.pointer s!"/packages/0/modules/0/indexed_declarations/{index}/points"
  points.push (← points[0].get)
  assertWireRejected (← kernel (← forged.get) "check") "E_LIMIT"

/-- The kernel judges every record of the wire again: a forged fingerprint is
stale, a forged verdict and a forged closed form are rejected, a
certificate, a trace or an embedded declaration on the wire is an unknown
field, and a recorded text that no string literal of the frontend gives is
a protocol error. -/
@[test] def forged_stage6_records_are_rejected_by_the_kernel : IO Unit := do
  let wire ← (← package (← accepted)).captured "Vastitas.toml" currentProtocol
  let index := fun (name : String) => do
    ((← wire["packages"][0]["modules"][0]["indexed_declarations"].items).findIdx?
        (fun (d : Json) => d["name"] == name)).must
  let forged := fun (name : String) (field : String) (value : Json) => do
    let changed ← Place.of wire
    let target := s!"/packages/0/modules/0/indexed_declarations/{(← index name)}"
    (← changed.pointer target)[field].set value
    kernel (← changed.get) "check"
  assertWireRejected (← forged "C" "fingerprint" (json% "fnv1a64:0000000000000000")) "E_STALE"
  assertWireRejected (← forged "C" "verdict" (json% "inconsistent")) "E_ERRORBAR"
  assertWireRejected (← forged "A" "numerator" (pow "omega")) "E_SPECTRAL"
  assertWireRejected (← forged "M" "prepare" (json% "e")) "E_MODEL"
  assertWireRejected (← forged "D" "coverage" (n "0")) "E_ERRORBAR"
  for (name, field) in #[
    ("A", "certificate"),
    ("A", "trace"),
    ("K", "fingerprint"),
    ("C", "points"),
    ("M", "basis")] do
    assertWireRejected (← forged name field (json% [])) "E_PROTOCOL"
  assertWireRejected (← forged "C" "verdict" (json% "stale")) "E_PROTOCOL"
  -- A measured value is a rational literal: a tower of powers of a 64-digit
  -- fraction, a few hundred bytes whose value has tens of millions of bits,
  -- is rejected before any value is computed, and so is a literal beyond
  -- the digit bound.
  let tower ← Place.of (frac s!"1{"0".times 62}1" s!"{"9".times 62}7")
  for _ in [0:4] do
    tower.set (json% {"op": "pow", "base": $((← tower.get)), "exponent": "16"})
  let started ← IO.monoMsNow
  assertWireRejected
      (← forged "K" "parameters"
          (json% [{"coordinate": "omega",
            "value": $((← tower.get)),
            "uncertainty": $(frac "1" "20")}])) "E_PROTOCOL"
  expect! ((← IO.monoMsNow) - started) < 2000, s!"{repr ((← IO.monoMsNow) - started)}"
  let long :=
      json% [{"coordinate": "omega", "value": $(n ("1".times 65)), "uncertainty": $(frac "1" "20")}]
  assertWireRejected (← forged "K" "parameters" long) "E_PROTOCOL"
  assertWireRejected (← forged "c" "value" (json% "hbar_two")) "E_PROTOCOL"
  let bytes := 256
  for (name, field, text) in #[
    ("C", "fingerprint", "fnv1a64:\\0000000000000000"),
    ("K", "reference", "JCGM\n100"),
    ("K", "revision", "\"r\""),
    ("M", "regime", "Ω >> 1"),
    ("M", "regime", "a".times (bytes + 1))] do
    assertWireRejected (← forged name field (toJson text)) "E_PROTOCOL"
  let maximum := "~".times bytes
  assertWireRejected (← forged "M" "regime" (toJson maximum)) "E_MODULE_SOURCE"
  let target := s!"/packages/0/modules/0/indexed_declarations/{(← index "M")}/regime"
  let previous ← (← wire.pointer target).text
  let source ← checkedReplace (← accepted) previous maximum
  let atLimit ← (← package source).captured "Vastitas.toml" currentProtocol
  expect! atLimit.pointer? target == some (toJson maximum)
  let response ← kernel atLimit "check"
  expect! response["ok"] == true, s!"{response.compress}"

/-- The syntax errors of the Stage 6 forms are the frontend's, at their place;
`/` and `@` keep their errors everywhere, and a recorded text has at most
`recordTextBytes` bytes. -/
@[test] def stage6_syntax_errors_are_reported_at_their_place : IO Unit := do
  let longReference :=
      s!"indexed calibration K: Calibration<P> = calibrate(method = type_a, reference = \"{"a".times
          257}\", revision = \"r\");\n"
  let cases :=
      #[
        ("indexed average A: TransitionAverage<P> = transition_average(B, to = e) = ratio(1, 2);\n",
         "main.vast:1:63: E_PARSE: `transition_average` needs an explicit source vector: write `from = …`"),
        ("indexed average A: TransitionAverage<P> = transition_average(B, from = g, to = e) = 1;\n",
         "main.vast:1:85: E_PARSE: the closed form of `transition_average` is `ratio(N, D)` of two polynomials"),
        ("indexed average A: TransitionAverage<P> = transition_average(B, from = g, to = e) = 1 / 2;\n",
         "main.vast:1:87: E_UNSUPPORTED: division is not supported"),
        ("indexed comparison C: Comparison<P> = compare(D, calibration = K, verdict = consistent);\n",
         "main.vast:1:65: E_PARSE: `compare` needs the recorded fingerprint of its calibration: write `fingerprint = …`"),
        ("indexed comparison C: Comparison<P> = compare(D, calibration = K @ \"f\", verdict = consistent);\n",
         "main.vast:1:66: E_LEX:"),
        (longReference,
         "main.vast:1:80: E_LIMIT: the reference of `calibrate` has at most 256 bytes (`recordTextBytes`), but this one has 257"),
        -- A recorded text without a closing quote has the error of a recorded text, at the literal.
        ("indexed calibration K: Calibration<P> = calibrate(method = type_a, reference = \"JCGM, revision = r);\n",
         "main.vast:1:80: E_PARSE: the reference of `calibrate` holds printable ASCII characters other than `\\` " ++
           "between double quotes"),
        ("indexed convention c = hbar_two;\n",
         "main.vast:1:24: E_TYPE: a convention is `hbar_one`, the one convention of the profile"),
        ("fn half(n: Int) -> Int { n /= 2 }\n",
         "main.vast:1:28: E_UNSUPPORTED: division assignment is not supported")]
  for (source, expected) in cases do
    let stderr := (← check (← package s!"{source}fn main() -> Int \{ 0 }\n")).err
    expect! stderr.contains expected, s!"{source}\n{stderr}"

/-- With the libraries: the families come from `std::linalg::spectral`,
`nature::dimension`, `nature::model` and `nature::errorbar` of copies of
the stdlib and of `nature`, and the program checks, builds and runs. -/
@[test] def the_model_uses_the_families_of_the_libraries : IO Unit := do
  let imports := "use std::geometry::smooth::affine::SmoothR;
use std::geometry::smooth::affine::Smooth;
use std::geometry::smooth::affine::Pt;
use std::geometry::smooth::affine::Line;
use std::linalg::spectral::FreeModule;
use std::linalg::spectral::Endomorphism;
use std::linalg::spectral::Spectrum;
use std::linalg::spectral::Branch;
use std::linalg::spectral::TransitionAverage;
use nature::dimension::Reading;
use nature::dimension::T;
use nature::model::Model;
use nature::errorbar::Calibration;
use nature::errorbar::Dataset;
use nature::errorbar::Comparison;
"
  -- The program without its own objects and families, which the libraries
  -- supply, and without its own base dimension.
  let declarations :=
      String.join ((STD.textLines.dropWhile (fun line => !line.startsWith "indexed affine P(")).map
          (fun line => s!"{line}\n")).toList
  let nature ← checkedReplace NATURE "indexed base_dimension T;\n" ""
  let manifest :=
      "[package]\nedition = \"2026\"\nname = \"two_level\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n\n[dependencies]\nstd = { path = \"../stdlib\" }\nnature = { path = \"../nature\" }\n"
  let source := fun (fingerprint : String) => do
    return s!"{imports}{declarations}{(← checkedReplace nature "FINGERPRINT" fingerprint)}{MAIN}"
  let s ← stdlibApp "physical models" manifest (← source "stale") #[]
  s.copyNature
  let stderr ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_STALE"
  let start :=
      (← (stderr.offset? "its current fingerprint is `").must) +
          "its current fingerprint is `".utf8ByteSize
  let end' := (← ((stderr.cut start).offset? '`').must) + start
  discard <| s.write "app/main.vast" (← source (stderr.cut start end'))
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == shown

end Vastitas.Test.PhysicalModels
