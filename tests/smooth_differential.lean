import tests.common

/-! Smooth objects and smooth maps through the public source path.
`Affine(n)[...]` declares a smooth real affine space; `Smooth<X, Y>` maps
are exact QQ polynomial maps. The kernel elaborates and checks every map;
these tests exercise acceptance, native execution, rejections and forged
wire. The last section runs the Stage 3 acceptance
program, `examples/packages/geometry/smooth-differential`. -/
namespace Vastitas.Test.SmoothDifferential

open Lean (Json toJson)
open System (FilePath)

def PROFILE : IO String := read "examples/packages/geometry/smooth-objects/src/profile.vast"

def MAIN : IO String := read "examples/packages/geometry/smooth-objects/src/main.vast"

/-- The presented Stage 2 profile, declared next to the smooth one. -/
def PRESENTED : String := "indexed marker QQ;
indexed implementation AffineQQ(QQ, presented_affine(rational)) capabilities();
indexed classification AffineScheme { parents(); domain(AffineQQ); };
indexed affine SpecQQ(AffineQQ) = spec[];
indexed affine QLine(AffineQQ) = spec[t] over SpecQQ;"

-- Covectors, vectors, tapes and the reverse pass. The example
-- checks the roadmap identity and its failure cases natively.
def COTANGENT_PROFILE : IO String :=
  read "examples/packages/geometry/smooth-cotangent/src/profile.vast"

def COTANGENT_MAIN : IO String := read "examples/packages/geometry/smooth-cotangent/src/main.vast"

def SHORT_DEPTH : Nat := 5

def SHORT_POWER : Nat := 8

def SHORT_DEGREE : Nat := 1

-- Metrics, evidence, flat and sharp. The differential needs no
-- metric; a gradient is an ordinary function that applies sharp to it.
def METRIC_PROFILE : IO String := read "examples/packages/geometry/smooth-metric/src/profile.vast"

def METRIC_MAIN : IO String := read "examples/packages/geometry/smooth-metric/src/main.vast"

/-- A 64-digit decimal literal. -/
def BIG : String := "1000000000000000000000000000000000000000000000000000000000000007"

def BOTH_KINDS : Array String := #["nondegenerate", "riemannian"]

def MATRIX_LIMIT : String :=
  "exceeds the matrix limit: the product of the norms of its rows, cleared of denominators, and of its largest row denominator has more than 16384 bits"

def check (s : Scratch) : IO Output := do
  s.checkManifest "Vastitas.toml"

def cotangentFixture (main : String) : IO Scratch := do
  let s ← Scratch.empty "smooth cotangent"
  discard <| s.write "Vastitas.toml"
      (← read "examples/packages/geometry/smooth-cotangent/Vastitas.toml")
  discard <| s.write "src/main.vast" main
  discard <| s.write "src/profile.vast" (← COTANGENT_PROFILE)
  return s

def rejectsCotangent (main : String) (code : String) : IO String := do
  expectCode (← check (← cotangentFixture main)) code

/-- The cotangent example with extra items inserted before its helpers. -/
def withCotangent (extra : String) : IO String := do
  expect! (← COTANGENT_MAIN).contains "fn verdict("
  return (← COTANGENT_MAIN).replaceFirst "fn verdict(" s!"{extra}\nfn verdict("

@[test] def cotangent_operations_reject_wrong_objects_variances_and_points : IO Unit := do
  -- When no operand role is at fault, the endpoint error lists the operand
  -- types. The family of an operand comes before the number of its indices.
  -- Other role failures are covered by smooth_endpoint_errors_name_the_failing_role.
  for (label, body, message) in #[
    ("a point whose source object is 1-dimensional",
     "fn bad() -> Bool { lies_over(pullback(sq(), sq(), dline(line_at(9), 1)), line_at(3)) }",
     "Smooth<Line, Line>, Smooth<Line, Line>, Cotangent<Line>"),
    ("a covector in the point slot",
     "fn bad() -> Bool { lies_over(pullback(sq(), dline(line_at(3), 1), dline(line_at(9), 1)), line_at(3)) }",
     "pullback requires a point of family Smooth, but the supplied point has family Cotangent")] do
    let stderr ← rejectsCotangent (← withCotangent body) "E_ENDPOINT"
    expect! stderr.contains message, s!"{label}: {stderr}"
  -- An operand with one index in a slot from which the checker reads the
  -- result's objects (the map of a pullback, the tape of a backward pass) is
  -- a type error.
  for body in #[
    "fn bad() -> Bool { lies_over(backward(dline(line_at(3), 1), dline(line_at(9), 1)), line_at(3)) }",
    "fn bad() -> Bool { lies_over(pullback(dline(line_at(3), 1), line_at(3), dline(line_at(9), 1)), line_at(3)) }"] do
    let stderr ← rejectsCotangent (← withCotangent body) "E_TYPE"
    expect! stderr.contains "primitive operand shape mismatch", s!"{body}: {stderr}"
  -- A tape is built only by linearize.
  discard <| rejectsCotangent (← withCotangent "fn bad() -> profile::Tape<Line, Line> { sq() }")
      "E_TYPE"
  discard <| rejectsCotangent
      (← withCotangent "fn bad() -> Bool { lies_over(dline(line_at(3), 1, 2), line_at(3)) }")
      "E_ARITY"

def request (s : Scratch) : IO Json := do
  s.captured "Vastitas.toml" currentProtocol

def fixture (main : String) : IO Scratch := do
  let s ← Scratch.empty "smooth objects"
  discard <| s.write "Vastitas.toml"
      (← read "examples/packages/geometry/smooth-objects/Vastitas.toml")
  discard <| s.write "src/main.vast" main
  discard <| s.write "src/profile.vast" (← PROFILE)
  return s

@[test] def smooth_programs_lower_to_the_shared_smooth_runtime : IO Unit := do
  let raw ← request (← fixture (← MAIN))
  let program ← lowered raw
  expect! program.links "primitive", s!"{repr program.runtime}"
  for name in #["smoothCompose", "smoothComposite", "smoothIntPoint"] do
    expect! (← program.uses name) > 0, s!"{name}\n{program.ir}"

@[test] def cotangent_programs_lower_to_the_shared_smooth_runtime : IO Unit := do
  let raw ← request (← cotangentFixture (← COTANGENT_MAIN))
  let program ← lowered raw
  expect! program.links "primitive", s!"{repr program.runtime}"
  for expected in #[
    -- Every reverse pass is compiled into Core (#623): the forward images
    -- and the Jacobian steps along the declared maps.
    "smoothApply",
    "jacobianStep",
    -- The composite as one map is a step whose structure the compilation
    -- does not open: the runtime reverse pass, with saved forward values.
    "pullback saved",
    "fiberVector",
    "fiberComponent",
    "fiberPairing",
    "fiberAt",
    "fiberEqual"
  ] do
    expect! (← program.uses expected) > 0, s!"{expected}\n{program.ir}"
  -- No pass runs the routines that the compiled Core replaces.
  for absent in #["pullback recomputed", "differential", "linearize", "backward"] do
    expect! (← program.uses absent) == 0, s!"{absent}\n{program.ir}"

def metricFixtureWith (profile : String) (main : String) : IO Scratch := do
  let s ← Scratch.empty "smooth metric"
  discard <| s.write "Vastitas.toml"
      (← read "examples/packages/geometry/smooth-metric/Vastitas.toml")
  discard <| s.write "src/main.vast" main
  discard <| s.write "src/profile.vast" profile
  return s

/-- A program that uses only the differential, with and without metric
declarations. -/
def differentialProgram (withMetrics : Bool) : IO Scratch := do
  let profile ← if withMetrics then
      METRIC_PROFILE
    else
      checkedReplace (← METRIC_PROFILE)
          "pub indexed family MetricForm(object(CInfAffine)) = metric_form constraints(canonical(0));\n"
          ""
  let metrics := if withMetrics then "use profile::MetricForm;
indexed metric Euclid: MetricForm<Plane> = euclidean;
indexed metric Skew: MetricForm<Plane> = gram((2, 1), (1, 1));
indexed evidence EuclidInvertible = nondegenerate(Euclid);
indexed evidence SkewInvertible = nondegenerate(Skew);
indexed evidence SkewPositive = riemannian(Skew);
indexed primitive flat_skew = flat(Tangent, Cotangent, using = Skew);
indexed primitive sharp_skew = sharp(Cotangent, Tangent, using = Skew, evidence = SkewInvertible);
indexed primitive sharp_euclid = sharp(Cotangent, Tangent, using = Euclid, evidence = EuclidInvertible);" else ""
  let main := s!"mod profile;
use profile::Smooth;
use profile::Cotangent;
use profile::Tangent;
use profile::Plane;
use profile::Line;
use profile::plane_at;
use profile::differential;
use profile::same_covector;
{metrics}
indexed primitive dplane = fiber_vector(Cotangent, Smooth, Plane);
indexed morphism g: Smooth<Plane, Line> = pullback(t -> x^2 + y);
fn main() -> Int \{
    if same_covector(differential(g(), plane_at(1, 2)), dplane(plane_at(1, 2), 2, 1)) \{ 42 } else \{ 1 }
}
"
  metricFixtureWith profile main

def run (s : Scratch) : IO Run := do
  s.checkBuildAndRun "Vastitas.toml"

@[test] def differential_is_unchanged_by_metric_declarations : IO Unit := do
  let free ← differentialProgram false
  let metric ← differentialProgram true
  let freeProgram ← lowered (← request free)
  -- The differential is compiled into Core (#623): the unit covector at
  -- g(1, 2), pulled back by the Jacobian table of g. No metric enters it.
  expect! (← freeProgram.uses "jacobianStep") > 0, freeProgram.ir
  expect! (← freeProgram.uses "differential") == 0, freeProgram.ir
  expect! freeProgram.ir == (← lowered (← request metric)).ir
  expect! (← run free) == exits 42
  expect! (← run metric) == exits 42

def metricFixture (main : String) : IO Scratch := do
  metricFixtureWith (← METRIC_PROFILE) main

def rejectsMetric (main : String) (code : String) : IO String := do
  expectCode (← check (← metricFixture main)) code

/-- The metric example with one declaration replaced. -/
def replacingMetric (from' : String) (to : String) : IO String := do
  checkedReplace (← METRIC_MAIN) from' to

/-- The metric example with extra items inserted before its helpers. -/
def withMetric (extra : String) : IO String := do
  expect! (← METRIC_MAIN).contains "fn verdict("
  return (← METRIC_MAIN).replaceFirst "fn verdict(" s!"{extra}\nfn verdict("

@[test] def metric_declarations_reject_malformed_metrics_and_evidence_with_specific_codes : IO Unit := do
  for (from', to, code, message) in #[
    ("gram((2, 1), (1, 1))",
     "gram((2, 1), (0, 1))",
     "E_METRIC",
     "the metric `smooth_metric::Skew` is not symmetric"),
    ("gram((2, 1), (1, 1))",
     "gram((2, 1, 0), (1, 1, 0), (0, 0, 1))",
     "E_METRIC",
     "needs 2 rows of 2 entries, but it has 3 rows"),
    ("gram((2, 1), (1, 1))",
     "gram((2, 1), (1))",
     "E_METRIC",
     "needs 2 entries in each row, but row 2 has 1"),
    ("gram((2, 1), (1, 1))",
     "gram((2, x), (x, 1))",
     "E_METRIC",
     "the Gram entry in row 1, column 2 is not constant"),
    ("gram((2, 1), (1, 1))", "gram((2, z), (z, 1))", "E_AFFINE_COORDINATE", "unknown coordinate z"),
    -- diag(1, -1) has an inverse but no positive LDLᵀ factorization.
    ("indexed evidence SkewPositive = riemannian(Skew);",
     "indexed evidence SkewPositive = riemannian(Lorentz);",
     "E_METRIC",
     "the metric `smooth_metric::Lorentz` is not positive definite, so it has no Riemannian evidence"),
    ("indexed evidence SkewInvertible = nondegenerate(Skew);",
     "indexed evidence SkewInvertible = nondegenerate(Plane);",
     "E_METRIC",
     "evidence names a metric, but `smooth_metric::profile::Plane` is not a metric"),
    -- sharp with another metric's evidence, or with the wrong kind.
    ("using = Skew, evidence = SkewInvertible",
     "using = Skew, evidence = EuclidInvertible",
     "E_METRIC",
     "`sharp` uses the metric `smooth_metric::Skew`, but the evidence `smooth_metric::EuclidInvertible` certifies `smooth_metric::Euclid`"),
    ("using = Skew, evidence = SkewInvertible",
     "using = Skew, evidence = SkewPositive",
     "E_METRIC",
     "`sharp` needs nondegenerate evidence, but `smooth_metric::SkewPositive` is Riemannian evidence"),
    ("flat(Tangent, Cotangent, using = Skew)",
     "flat(Tangent, Cotangent, using = SkewInvertible)",
     "E_METRIC",
     "`flat` needs a metric after `using =`, but `smooth_metric::SkewInvertible` is not a metric"),
    ("flat(Tangent, Cotangent, using = Skew)",
     "flat(Cotangent, Cotangent, using = Skew)",
     "E_SMOOTH",
     "`flat` needs a tangent family, but `Cotangent` is a cotangent family"),
    -- A family that is not a tangent or cotangent family fails the
    -- declaration audit.
    ("flat(Tangent, Cotangent, using = Skew)",
     "flat(Smooth, Cotangent, using = Skew)",
     "E_TYPE",
     ""),
    ("indexed metric Euclid: MetricForm<Plane> = euclidean;",
     "indexed metric Euclid: Cotangent<Plane> = euclidean;",
     "E_METRIC",
     "a metric is declared at a `metric_form` family, but `smooth_metric::profile::Cotangent` is not one"),
    ("indexed metric Euclid: MetricForm<Plane> = euclidean;",
     "indexed metric Euclid: MetricForm<Plane, Line> = euclidean;",
     "E_METRIC",
     "a metric names one object"),
    -- A missing metric or missing evidence is a parse error: nothing is
    -- ever selected by default, not even the Euclidean metric.
    ("flat(Tangent, Cotangent, using = Euclid)",
     "flat(Tangent, Cotangent)",
     "E_PARSE",
     "`flat` needs an explicit metric: write `using = …`"),
    ("sharp(Cotangent, Tangent, using = Euclid, evidence = EuclidInvertible)",
     "sharp(Cotangent, Tangent, using = Euclid)",
     "E_PARSE",
     "`sharp` needs explicit nondegeneracy evidence: write `evidence = …`"),
    ("sharp(Cotangent, Tangent, using = Euclid, evidence = EuclidInvertible)",
     "sharp(Cotangent, Tangent, evidence = EuclidInvertible)",
     "E_PARSE",
     "`sharp` needs an explicit metric: write `using = …`"),
    ("indexed metric Euclid: MetricForm<Plane> = euclidean;",
     "indexed metric Euclid: MetricForm<Plane> = identity;",
     "E_TYPE",
     "a metric is `euclidean` or `gram((…), …)`"),
    ("indexed evidence SkewPositive = riemannian(Skew);",
     "indexed evidence SkewPositive = positive(Skew);",
     "E_TYPE",
     "evidence is nondegenerate(metric) or riemannian(metric)")
  ] do
    let stderr ← rejectsMetric (← replacingMetric from' to) code
    expect! stderr.contains message, s!"{to}: {stderr}"
  -- diag(1, 0) is singular: it has no nondegenerate evidence.
  let stderr ← rejectsMetric
      (← withMetric
          "indexed metric Diag10: MetricForm<Plane> = gram((1, 0), (0, 0));\nindexed evidence Bad = nondegenerate(Diag10);")
      "E_METRIC"
  expect! stderr.contains
        "the metric `smooth_metric::Diag10` is singular, so it has no nondegenerate evidence",
    stderr
  -- diag(1, -1) is accepted as nondegenerate: the example uses it.
  success (← check (← metricFixture (← METRIC_MAIN)))
  -- A metric on a presented object is a foreign-object metric.
  let stderr ← rejectsMetric
      (← withMetric s!"{PRESENTED}\nindexed metric Foreign: MetricForm<QLine> = euclidean;")
      "E_METRIC"
  expect! stderr.contains
        "the metric `smooth_metric::Foreign` is on `smooth_metric::QLine`, which is not a smooth object",
    stderr
  -- Metric forms range over smooth objects only.
  discard <| rejectsMetric
      (← withMetric
          s!"{PRESENTED}\nindexed family BadForm(object(AffineScheme)) = metric_form constraints(canonical(0));")
      "E_TYPE"
  discard <| rejectsMetric
      (← withMetric
          "indexed family BadForm(object(profile::CInfAffine)) = metric_form constraints();")
      "E_TYPE"

@[test] def metric_selection_is_explicit_and_unambiguous : IO Unit := do
  -- Two modules declare a metric named `Skew`: the profile's is Euclidean,
  -- and `alt`'s has the Gram matrix ((2, 1), (1, 1)). Importing one selects
  -- that one, so the gradient of x^2 + y at (1, 2) is (2, 1) or (1, 0).
  -- Importing both makes `using = Skew` ambiguous, and it is rejected
  -- before any metric is selected.
  let profile := s!"{(← METRIC_PROFILE)}\npub indexed metric Skew: MetricForm<Plane> = euclidean;"
  let twoMetrics := fun (imports : String) => do
    let main ← checkedReplace (← METRIC_MAIN)
        "indexed metric Skew: MetricForm<Plane> = gram((2, 1), (1, 1));\n"
        "mod alt { pub indexed metric Skew: super::profile::MetricForm<super::profile::Plane> = gram((2, 1), (1, 1)); }\n"
    let main ← checkedReplace main "use profile::pairing;\n" s!"use profile::pairing;\n{imports}"
    -- The observations of the example move to a function of their own,
    -- which cannot show them.
    let main ← checkedReplace main "log.show_or_exit(failures)" "failures"
    let main ← checkedReplace main "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {" "fn main() -> Int {"
    let main ← checkedReplace main "\n    })\n}" "\n}"
    -- The program returns the Skew gradient as 10 for (1, 0) or 21 for (2, 1).
    checkedReplace main "fn main() -> Int {" "fn main() -> Int {
    let probe: Tangent<Plane> = gradient_skew(g(), plane_at(1, 2));
    if reads(probe, 1, 0) { 10 } else { if reads(probe, 2, 1) { 21 } else { 0 } }
}

fn observations() -> Int {"
  expect! (← run (← metricFixtureWith profile (← twoMetrics "use alt::Skew;\n"))) == exits 10
  expect! (← run (← metricFixtureWith profile (← twoMetrics "use profile::Skew;\n"))) == exits 21
  let stderr ← expectCode
      (← check (← metricFixtureWith profile (← twoMetrics "use profile::Skew;\nuse alt::Skew;\n")))
      "E_DUPLICATE"
  -- The second `use` has the place of the error, and the first a note (#747).
  expect! stderr.contains
            "main.vast:19:1: E_DUPLICATE: 'Skew' is already the name of an import of this module" &&
        stderr.contains "main.vast:18:1: note: first declaration is here",
    stderr
  -- A metric named by path is that metric: evidence for the other metric
  -- with the same short name does not certify it, and the message tells
  -- the two apart by their full names.
  let s ← metricFixtureWith profile
      (← checkedReplace (← METRIC_MAIN) "using = Skew, evidence = SkewInvertible);"
          "using = profile::Skew, evidence = SkewInvertible);")
  let stderr ← expectCode (← check s) "E_METRIC"
  expect! stderr.contains
        "`sharp` uses the metric `smooth_metric::profile::Skew`, but the evidence \
             `smooth_metric::SkewInvertible` certifies `smooth_metric::Skew`",
    stderr

-- The Stage 3 acceptance program. Each observation has its own
-- failure code. Natively, it checks the roadmap identity and these #604 rows:
-- C3, C4, C5, the runtime part of C6, C7, C9, C12 and the positive bullets of
-- C13. Other tests and proofs cover the remaining rows:
-- - C6's static part: cotangent_operations_reject_wrong_objects_variances_and_points
--   and acceptance_rejects_wrong_objects_and_a_gradient_primitive_statically.
-- - C8 (proof): the oracle's smoothCompose_reifies (SmoothDeclarations.lean)
--   and core_cotangent_pullback (SmoothReverse.lean); the lowering tests
--   smooth_programs_lower_to_the_shared_smooth_runtime,
--   cotangent_programs_lower_to_the_shared_smooth_runtime and, for the
--   compiled reverse Core (#623), tests/reverse_core.lean.
-- - C10 (bridge): pullback_eq_fderiv_adjoint and
--   pullback_getD_eq_fderiv_adjoint in lean-bridge Differential/Frechet.lean.
-- - C11 (bridge): pullback_eq_kaehler_fiber and cot_compose_kaehler in
--   lean-bridge Differential/Kaehler.lean.
-- - C12's metric independence: differential_is_unchanged_by_metric_declarations
--   and the oracle's smooth_differential_metric_free.
-- - C13's rejections, and C14 (the S5 static rejections):
--   metric_declarations_reject_malformed_metrics_and_evidence_with_specific_codes
--   and metric_selection_is_explicit_and_unambiguous; for C14, also
--   posDef_of_riemannian, not_posDef_lorentz and isUnit_gram_of_nondegenerate
--   in lean-bridge Differential/Metric.lean.
def ACCEPTANCE_PROFILE : IO String :=
  read "examples/packages/geometry/smooth-differential/src/profile.vast"

def ACCEPTANCE_MAIN : IO String :=
  read "examples/packages/geometry/smooth-differential/src/main.vast"

/-- The acceptance program's failure codes are exactly `1..=CODES`. -/
def CODES : Nat := 25

/-- The example with extra items inserted before its helper and entrypoint. -/
def with' (extra : String) : IO String := do
  expect! (← MAIN).contains "fn verdict("
  return (← MAIN).replaceFirst "fn verdict(" s!"{extra}\nfn verdict("

def rejects (main : String) (code : String) : IO String := do
  expectCode (← check (← fixture main)) code

/-- What a verdict program does when the codes of its failed checks add up to
`failures`: it shows the sum, and returns 0 only when it is 0. -/
def failed (failures : Nat) : Run :=
  { status := (failures != 0).toNat, stderr := s!"failures = {failures}\n" : Run }

/-- JSON pointer to a named declaration in the first package. -/
def declarationPointer (raw : Json) (name : String) : IO String := do
  let modules ← raw["packages"][0]["modules"].items
  for (m, module) in modules.enumerated do
    if let some d := module["indexed_declarations"].items?.bind
        (fun declarations => declarations.findIdx? (fun (d : Json) => d["name"] == name)) then
      return s!"/packages/0/modules/{m}/indexed_declarations/{d}"
  throw <| IO.userError s!"no declaration {name}"

@[test] def objects_example_checks_builds_and_executes : IO Unit := do
  expect! (← run (← fixture (← MAIN))) == failed 0

@[test] def mutated_object_observations_change_the_native_result : IO Unit := do
  let main ← checkedReplace (← MAIN) "verdict(same(compose(g(), f()), gf()), 1)"
      "verdict(same(compose(g(), f()), sq()), 1)"
  let main ← checkedReplace main
      "verdict(!same(compose(shearA(), shearB()), compose(shearB(), shearA())), 2)"
      "verdict(same(compose(shearA(), shearB()), compose(shearB(), shearA())), 2)"
  let main ← checkedReplace main "line_at(3)), nine()), 6)" "line_at(2)), nine()), 6)"
  -- Written order, sign and coordinate order each change an observation.
  let main ← checkedReplace main "pullback(y -> y, x -> x + y);" "pullback(y -> x + y, x -> y);"
  let main ← checkedReplace main "same(line_at(-3), minusThree())" "same(line_at(3), minusThree())"
  let main ← checkedReplace main "same(plane_at(1, 2), onePlusTwo())"
      "same(plane_at(2, 1), onePlusTwo())"
  -- The codes of checks 1, 2, 6, 9, 11 and 12.
  expect! (← run (← fixture main)) == failed 41

/-- The build of `s` stops at a size limit whose message contains `limit`, and
it keeps the previous executable. -/
def exceeds (s : Scratch) (limit : String) : IO Unit := do
  let message ← refusedBuild (← s.command "build" "Vastitas.toml") (s.path / "program") "E_LIMIT"
  expect! message.contains limit, message

@[test] def smooth_declarations_reject_mismatched_forms_with_specific_codes : IO Unit := do
  for (declaration, code, message) in #[
    ("indexed affine Bad(SmoothR) = spec[t];", "E_SMOOTH", "is a smooth implementation"),
    ("indexed affine Bad(SmoothR) = Affine(2)[t];",
     "E_SMOOTH",
     "Affine(2) needs 2 coordinates, but 1 are given"),
    ("indexed affine Bad(SmoothR) = Affine(2)[t, t];",
     "E_SMOOTH",
     "smooth coordinates must be distinct"),
    ("indexed global G(SmoothR);", "E_SMOOTH", "cannot use the smooth implementation"),
    ("indexed primitive bad = smooth_int_point(Smooth, Plane, Line);",
     "E_SMOOTH",
     "must be 0-dimensional, but it has dimension 1"),
    ("indexed morphism bad: Smooth<Line, Plane> = identity;",
     "E_SMOOTH",
     "needs the same source and target"),
    ("indexed morphism bad: Smooth<Line, Line> = structure;",
     "E_SMOOTH",
     "is given by `pullback(…)` or `identity`")] do
    let stderr ← rejects (← with' declaration) code
    expect! stderr.contains message, s!"{declaration}: {stderr}"
  let presented ← rejects (← with' s!"{PRESENTED}\nindexed affine Bad(AffineQQ) = Affine(1)[t];")
      "E_SMOOTH"
  expect! presented.contains "`AffineQQ` is a presented implementation", presented
  let coordinates := (Array.range 17).map (fun i => s!"x{i}")
  discard <| rejects
      (← with' s!"indexed affine Big(SmoothR) = Affine(17)[{coordinates.joined ", "}];") "E_LIMIT"
  success
      (← check
          (← fixture
              (← with'
                  s!"indexed affine Edge(SmoothR) = Affine(16)[{(coordinates.take 16).joined
                      ", "}];")))
  discard <| rejects (← with' "indexed affine Bad(SmoothR) = Affine(t)[t];") "E_PARSE"
  -- The frontend bounds the dimension before the kernel sees it.
  let digits ← rejects (← with' s!"indexed affine Big(SmoothR) = Affine({"9".times 65})[t];")
      "E_LIMIT"
  expect! digits.contains "an `Affine` dimension has at most 64 decimal digits", digits
  let large ← rejects (← with' "indexed affine Big(SmoothR) = Affine(99999999999999999999)[t];")
      "E_LIMIT"
  expect! large.contains "`Affine(99999999999999999999)` exceeds the limit of 16 coordinates", large
  let sugar ← rejects
      (← with' s!"{PRESENTED}\nindexed affine Big(AffineQQ) = Affine(SpecQQ, 17)[t];") "E_LIMIT"
  expect! sugar.contains "exceeds the limit of 16 coordinates", sugar

@[test] def smooth_maps_resolve_source_coordinates_and_reject_variance_errors : IO Unit := do
  for (declaration, code) in #[
    -- A foreign coordinate.
    ("indexed morphism bad: Smooth<Line, Plane> = pullback(x -> s, y -> t);",
     "E_AFFINE_COORDINATE"),
    -- Target coordinates in an image: the variance is swapped.
    ("indexed morphism bad: Smooth<Line, Plane> = pullback(x -> x, y -> t);",
     "E_AFFINE_COORDINATE"),
    -- A missing target coordinate.
    ("indexed morphism bad: Smooth<Line, Plane> = pullback(x -> t);", "E_AFFINE_COORDINATE"),
    ("indexed morphism bad: Smooth<Line, Line> = pullback(t -> t^17);", "E_LIMIT"),
    ("indexed family BadSmooth(object(profile::CInfAffine), object(profile::CInfAffine)) = smooth constraints(canonical(0));",
     "E_TYPE"),
    ("indexed implementation Caps(profile::CInfReal, smooth_affine) capabilities(dim);", "E_TYPE")
  ] do
    discard <| rejects (← with' declaration) code
  -- Images are stored in the target's coordinate order, whatever the written order.
  success
      (← check
          (← fixture
              (← with'
                  "indexed morphism swapped: Smooth<Line, Plane> = pullback(y -> t^2, x -> t);\nfn agrees() -> Bool { same(swapped(), f()) }")))
  -- Composition and equality need matching objects.
  for body in #[
    "fn bad() -> Bool { same(compose(f(), f()), gf()) }",
    "fn bad() -> Bool { same(f(), g()) }",
    "fn bad() -> Bool { same(compose(g(), f()), idP()) }"] do
    discard <| rejects (← with' body) "E_ENDPOINT"
  discard <| rejects (← with' "fn bad() -> Bool { same(line_at(1, 2), nine()) }") "E_ARITY"

@[test] def smooth_and_presented_objects_stay_disjoint : IO Unit := do
  success (← check (← fixture (← with' PRESENTED)))
  for (declaration, code) in #[
    ("indexed family BadSmooth(object(AffineScheme), object(AffineScheme)) = smooth constraints(canonical(0), canonical(1));",
     "E_TYPE"),
    ("indexed family BadOver(object(profile::CInfAffine), object(profile::CInfAffine), object(profile::CInfAffine)) = relative constraints(structural(0, 2), structural(1, 2));",
     "E_TYPE"),
    ("indexed morphism bad: Smooth<QLine, QLine> = identity;", "E_SMOOTH"),
    ("fn probe(arrow: Smooth<Line, QLine>) -> Int { 0 }", "E_TYPE"),
    ("indexed affine Bad(SmoothR) = Affine(SpecQQ, 1)[t];", "E_SMOOTH")] do
    discard <| rejects (← with' s!"{PRESENTED}\n{declaration}") code

@[test] def object_forms_emit_from_the_frontend_request : IO Unit := do
  let raw ← request (← fixture (← MAIN))
  expect! raw["version"] == currentProtocol
  let accepted ← kernel raw "check-entry"
  expect! accepted["ok"] == true, s!"{accepted.compress}"

@[test] def raw_wire_rejects_forged_smooth_records : IO Unit := do
  let raw ← request (← fixture (← MAIN))
  let plane ← declarationPointer raw "Plane"
  let f ← declarationPointer raw "f"
  let compose ← declarationPointer raw "compose"
  expect! (← raw.pointer plane)["kind"] == "smooth_affine"
  let forged := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).set value
    return changed
  -- Unknown fields, stored maps and malformed dimensions are protocol errors.
  let extra ← Place.of raw
  (← extra.pointer plane)["map"].set (json% [])
  assertWireRejected (← kernel (← extra.get) "check-entry") "E_PROTOCOL"
  let extra ← Place.of raw
  (← extra.pointer f)["map"].set (json% {"images": []})
  assertWireRejected (← kernel (← extra.get) "check-entry") "E_PROTOCOL"
  for (path, value) in #[
    (s!"{plane}/dimension", json% "-1"),
    (s!"{plane}/dimension", json% "1e3"),
    (s!"{plane}/dimension", json% 2),
    (s!"{plane}/dimension", toJson ("9".times 65)),
    (s!"{plane}/coordinates", json% [1, 2]),
    (s!"{compose}/binding/op", json% "smooth_gradient"),
    (s!"{compose}/binding/op", json% "smooth_"),
    (s!"{compose}/binding/op", json% "relative_gradient"),
    (s!"{f}/definition", json% {"kind": "cached", "images": []})] do
    assertWireRejected (← kernel (← (← forged path value).get) "check-entry") "E_PROTOCOL"
  -- Consistent but wrong data is rejected by the checker with its own code.
  for (path, value, code) in #[
    (s!"{plane}/dimension", json% "3", "E_SMOOTH"),
    (s!"{plane}/coordinates", json% ["x", "x"], "E_SMOOTH"),
    (s!"{plane}/dimension", json% "17", "E_LIMIT"),
    (s!"{f}/definition/images/0/image",
     json% {"op": "coordinate", "name": "x"},
     "E_AFFINE_COORDINATE"),
    (s!"{f}/definition", json% {"kind": "structure"}, "E_SMOOTH")] do
    assertWireRejected (← kernel (← (← forged path value).get) "check-entry") code

@[test] def algebraic_affine_spelling_is_sugar_for_spec_over_a_base : IO Unit := do
  let declarations := fun (spelling : String) => do
    let raw ← request
        (← fixture (← with' s!"{PRESENTED}\nindexed affine L4(AffineQQ) = {spelling};"))
    let declaration ← Place.of (← raw.pointer (← declarationPointer raw "L4"))
    removeSpans declaration
    return declaration
  let sugar ← declarations "Affine(SpecQQ, 1)[t]"
  expect! (← sugar.get) == (← (← declarations "spec[t] over SpecQQ").get)
  expect! (← sugar["kind"].get) == Json.str "affine"
  -- The algebraic spelling has no wire form, so the frontend checks its dimension.
  let stderr ← rejects
      (← with' s!"{PRESENTED}\nindexed affine L4(AffineQQ) = Affine(SpecQQ, 2)[t];")
      "E_AFFINE_COORDINATE"
  expect! stderr.contains "Affine(SpecQQ, 2) needs 2 coordinates", stderr
  success
      (← check
          (← fixture
              (← with'
                  s!"{PRESENTED}\nindexed affine L4(AffineQQ) = Affine(SpecQQ, 1)[t];\nindexed affine P4(AffineQQ) = Affine(SpecQQ, 2)[u, v];")))

@[test] def function_body_affine_spellings_still_use_the_geometry_compatibility_export : IO Unit := do
  let s ← Scratch.empty "smooth geometry compat"
  s.copySources ((← root) / "stdlib/src/algebra") "algebra" #[]
  s.copySources ((← root) / "stdlib/src/category") "category" #[]
  let library := (← root) / "stdlib/src/geometry"
  for name in #[
    "Vastitas.toml",
    "mod.vast",
    "scheme/mod.vast",
    "scheme/affine/mod.vast",
    "smooth/mod.vast",
    "smooth/affine/mod.vast",
    "metric/mod.vast",
    "frame/mod.vast"] do
    discard <| s.write s!"geo/{name}" (← read (library / name))
  discard <| s.write "app/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\ngeo={path='../geo'}\nalgebra={path='../algebra'}\n"
  discard <| s.write "app/main.vast" "use algebra::field::QQ;\nindexed marker Reals;
indexed implementation SmoothR(Reals, smooth_affine) capabilities();
indexed classification CInfAffine { parents(); domain(SmoothR); };
indexed family Smooth(object(CInfAffine), object(CInfAffine)) = smooth constraints(canonical(0), canonical(1));
indexed affine Line(SmoothR) = Affine(1)[t];
indexed morphism sq: Smooth<Line, Line> = pullback(t -> t^2);
indexed primitive same = smooth_equal(Smooth);

fn main() -> Int {
    let X: Scheme = Affine(QQ, 20);
    let Y: CInfScheme = Affine(CInfReal, 22);
    if same(sq(), sq()) { int(dim(X)) + int(dim(Y)) } else { 0 }
}
"
  success
      (← (← cli).within s.path |>.args #["check", "--manifest-path", "app/Vastitas.toml"] |>.output)
  success
      (← (← cli).within s.path
          |>.args #["build", "--manifest-path", "app/Vastitas.toml", "-o", "program"]
          |>.output)
  let result ← (Command.new (s.path / "program")).output
  expect! (← ran result) == exits 42

@[test] def cotangent_example_checks_builds_and_executes : IO Unit := do
  let s ← cotangentFixture (← COTANGENT_MAIN)
  success (← check s)
  expect! (← run s) == failed 0

@[test] def mutated_cotangent_observations_change_the_native_result : IO Unit := do
  -- Code 1: the stepwise pullback is 12 dt, not 13 dt.
  let main ← checkedReplace (← COTANGENT_MAIN) "reads(stepwise(seed), 12, 1), 1)"
      "reads(stepwise(seed), 13, 1), 1)"
  -- Codes 6, 7 and 8: a seed at 18 instead of 17 no longer fails.
  let main ← checkedReplace main "dline(line_at(17), 1)" "dline(line_at(18), 1)"
  -- Code 12: a tape from 3 accepts a seed at sq(3) = 9.
  let main ← checkedReplace main "dline(line_at(16), 1)), x), 12)" "dline(line_at(9), 1)), x), 12)"
  -- Code 14: B after A pulls dx back to (1, 1), not (2, 1).
  let main ← checkedReplace main "dplane(plane_at(0, 0), 1, 1)), 14)"
      "dplane(plane_at(0, 0), 2, 1)), 14)"
  expect! (← run (← cotangentFixture main)) == failed 48

@[test] def a_right_intermediate_point_flips_the_failure_checks : IO Unit := do
  -- With g(f(3)) = 18 and the right intermediate point, the detour succeeds:
  -- codes 9 (it fails) and 21 (the identity keeps it a failure) flip.
  let main ← checkedReplace (← COTANGENT_MAIN) "compose(f(), line_at(2)), dline(line_at(8), 1)"
      "compose(f(), line_at(3)), dline(line_at(18), 1)"
  expect! (← run (← cotangentFixture main)) == failed 30

/-- The lowered source of a program whose only pullback uses `binding`. -/
def onePullback (binding : String) : IO Lowered := do
  let main := s!"mod profile;
use profile::Cotangent;
use profile::Smooth;
use profile::Line;
use profile::line_at;
use profile::lies_over;
use profile::{binding};
indexed primitive dline = fiber_vector(Cotangent, Smooth, Line);
indexed morphism sq: Smooth<Line, Line> = pullback(t -> t^2);
fn main() -> Int \{ if lies_over({binding}(sq(), line_at(3), dline(line_at(9), 1)), line_at(3)) \{ 42 } else \{ 0 } }
"
  let s ← cotangentFixture main
  expect! (← run s) == exits 42
  lowered (← request s)

@[test] def each_pullback_binding_compiles_to_its_own_residual_policy : IO Unit := do
  -- The kernel compiles the pullback along the declared map sq into Core
  -- (#623): `main` calls a generated backward function with one Jacobian
  -- step. Saved, the caller evaluates sq(3) and passes both points and the
  -- seed; recomputed, it passes the input point and the seed, and the
  -- function evaluates sq(3) again. Neither runs the runtime reverse pass.
  for (binding, parameters, callerImages, functionImages) in #[
    ("pullback", 3, 1, 0),
    ("pullback_recomputed", 2, 0, 1)] do
    let program ← onePullback binding
    for reverse in #["pullback saved", "pullback recomputed", "backward"] do
      expect! (← program.uses reverse) == 0, s!"{binding}: {reverse}"
    let #[caller, generated] ← program.functions | throw <| IO.userError s!"{binding}: {program.ir}"
    let header ← generated.textLines[0]?.must
    expect! header.count "ptr %" == parameters, header
    let (caller, generated) := ((← program.primitives caller), (← program.primitives generated))
    let steps := generated.filter (·.name == "jacobianStep")
    expect! steps.size == 1, s!"{repr generated}"
    -- The table of sq: one output, whose derivative is 2t.
    expect! (← steps[0]?.must).data == "48 1 1 1 1 1 1 2 1"
    expect! uses generated "smoothApply" == functionImages, s!"{repr generated}"
    expect! uses caller "smoothApply" == callerImages, s!"{repr caller}"
    expect! program.count "vq_f1" == 1, program.ir

-- Stack safety of the smooth runtime (#630). A short program builds a chain of
-- 2^18 `compose` nodes, a composite with an exponent of 2^18 or a composite of
-- more than 10^5 terms. The runtime must run them in constant native stack: a
-- recursion per node, per unit of the exponent or per term aborts with a
-- stack overflow.
/-- `{name}0` applies `step` to its parameter `p`, and `{name}{k}` applies
`{name}{k-1}` twice, so `{name}{k}` applies `step` 2^k times. -/
def doubling (name : String) (step : String) (levels : Nat) : String := Id.run do
  let kind := "Smooth<Line, Line>"
  let mut source := s!"fn {name}0(p: {kind}) -> {kind} \{ {step} }\n"
  for level in [1:levels + 1] do
    let half := s!"{name}{level - 1}"
    source := source ++ s!"fn {name}{level}(p: {kind}) -> {kind} \{ {half}({half}(p)) }\n"
  return source

/-- A program over the cotangent profile with `items` before `main`. -/
def stackProgram (items : String) (main : String) (trace := false) : IO Scratch := do
  let entry := if trace then
      s!"fn main() -> StdIO<Int> \{ StdIO::from_fn(fn(log: &mut StdErr) -> Int !\{io.stderr(log)} \{\n{main}\n}) }"
    else s!"fn main() -> Int \{\n{main}\n}"
  cotangentFixture s!"mod profile;
use profile::SmoothR;
use profile::Smooth;
use profile::Cotangent;
use profile::Tape;
use profile::Pt;
use profile::Line;
use profile::Plane;
use profile::compose;
use profile::composite;
use profile::line_at;
use profile::pullback;
use profile::pullback_recomputed;
use profile::differential;
use profile::linearize;
use profile::backward;
use profile::lies_over;
use profile::same_covector;
indexed primitive same = smooth_equal(Smooth);
indexed primitive dline = fiber_vector(Cotangent, Smooth, Line);
indexed primitive dt = fiber_component(Cotangent, Line, t);
indexed morphism sq: Smooth<Line, Line> = pullback(t -> t^2);
indexed morphism idL: Smooth<Line, Line> = identity;
fn verdict(ok: Bool, code: Int) -> Int \{ if ok \{ 0 } else \{ code } }
{items}
{entry}
"

/-- Two chains of `2^depth` identity nodes around sq, and every pass over them.
`before<depth>(sq())` puts the nodes after sq, each new node the `after` of
a `compose`: the chain is deep in `before`. `after<depth>(sq())` puts them
before sq: the chain is deep in `after`. The recomputing reverse pass
evaluates `before` again at every node, so it is quadratic on a chain that
is deep in `before`; it runs that shape with `2^recomputed` nodes. -/
def chains (depth : Nat) (recomputed : Nat) : IO Scratch := do
  let items :=
      s!"{doubling "before" "compose(idL(), p)" depth}{doubling "after" "compose(p, idL())" depth}
// A tape that reaches `backward` through a function: no reverse site reads it,
// so the program calls the runtime `linearize` and `backward`.
fn tape_of(map: Smooth<Line, Line>, point: Smooth<Pt, Line>) -> Tape<Line, Line> \{ linearize(map, point) }
fn through(tape: Tape<Line, Line>, seed: Cotangent<Line>) -> Cotangent<Line> \{ backward(tape, seed) }"
  let main := s!"    let deepBefore: Smooth<Line, Line> = before{depth}(sq());
    let deepAfter: Smooth<Line, Line> = after{depth}(sq());
    let x: Smooth<Pt, Line> = line_at(3);
    // dt at sq(3) = 9; its pullback along either chain is 6 dt at 3.
    let seed: Cotangent<Line> = dline(line_at(9), 1);
    let six: Cotangent<Line> = dline(x, 6);
    pair_first(dt(pullback(deepBefore, x, seed)))
       // Forward evaluation of both shapes.
       + verdict(lies_over(dline(compose(deepBefore, x), 1), line_at(9)), 1)
       + verdict(lies_over(dline(compose(deepAfter, x), 1), line_at(9)), 2)
       // The saved mode, on both shapes.
       + verdict(same_covector(pullback(deepBefore, x, seed), six), 3)
       + verdict(same_covector(pullback(deepAfter, x, seed), six), 4)
       // The recomputing mode.
       + verdict(same_covector(pullback_recomputed(deepAfter, x, seed), six), 5)
       + verdict(same_covector(pullback_recomputed(before{recomputed}(sq()), x, seed), six), 6)
       // The first-class tape and the differential.
       + verdict(same_covector(backward(linearize(deepBefore, x), seed), six), 7)
       + verdict(same_covector(through(tape_of(deepBefore, x), seed), six), 8)
       + verdict(same_covector(through(tape_of(deepAfter, x), seed), six), 9)
       + verdict(same_covector(differential(deepAfter, x), six), 10)
       // The map each chain denotes, and the composite as one map.
       + verdict(same(deepBefore, sq()), 11)
       + verdict(same(deepAfter, deepBefore), 12)
       + verdict(same(composite(deepBefore), sq()), 13)
       + verdict(same_covector(pullback(composite(deepAfter), x, seed), six), 14)"
  stackProgram items main

/-- A pass over a chain takes no native stack for a node. A long chain checks,
and its build stops at the limit on the work that the kernel evaluates. -/
@[test] def a_chain_of_two_to_the_eighteen_nodes_checks_and_a_short_chain_runs : IO Unit := do
  let short ← chains SHORT_DEPTH SHORT_DEPTH
  success (← check short)
  expect! (← run short) == exits 6
  let s ← chains 18 10
  success (← check s)
  exceeds s "expanded Core work units"
  -- The limit stops the long chain before it has a module. The chains are function results, so every pass over them is the runtime
  -- routine: no compiled reverse Core replaces it.
  let program ← lowered (← request short)
  for expected in #[
    "pullback saved",
    "pullback recomputed",
    "smoothApply",
    "linearize",
    "backward",
    "smoothEqual",
    "smoothComposite"] do
    expect! (← program.uses expected) > 0, s!"{expected}\n{program.ir}"

/-- sq composed `count` times is `t |-> t^(2^count)`. As one map, its value and
its derivative raise the coordinate to the powers `2^count` and
`2^count - 1`. -/
def squarings (count : Nat) : IO Scratch := do
  let power := (Array.range' 1 (count - 1)).foldl (fun inner _ =>
            s!"compose(sq(), {inner})") "sq()"
  let main := s!"    let power: Smooth<Line, Line> = {power};
    let whole: Smooth<Line, Line> = composite(power);
    let one: Smooth<Pt, Line> = line_at(1);
    let two: Smooth<Pt, Line> = line_at(2);
    let top: Cotangent<Line> = dline(compose(power, two), 1);
    // At 1 the pullback of dt is the exponent.
    let result: Int = pair_first(dt(pullback(whole, one, dline(one, 1))))
       // At 2 the composite agrees with the squarings pulled back one at a time.
       + verdict(same_covector(pullback(whole, two, top), pullback(power, two, top)), 1)
       + verdict(same_covector(pullback_recomputed(whole, two, top), pullback(power, two, top)), 2)
       + verdict(lies_over(dline(compose(whole, two), 1), compose(power, two)), 3);
    let shown = log.show_or_exit(result);
    0"
  stackProgram "" main true

@[test] def a_composite_with_exponent_two_to_the_eighteen_checks_and_a_small_one_runs : IO Unit := do
  let short ← squarings SHORT_POWER
  success (← check short)
  let shown := s!"result = {1 <<< SHORT_POWER}"
  expect! (← run short) == shows #[shown]
  let s ← squarings 18
  success (← check s)
  exceeds s "execution work units"

@[test] def eighteen_squarings_nested_on_the_left_denote_one_map_in_constant_native_stack : IO Unit := do
  -- ((sq . sq) . sq) . ... substitutes t^2 into t^(2^k) at step k: the last
  -- step raises t^2 to the power 2^17. Nested on the right, every step
  -- squares instead. The kernel evaluates every check before the build, and
  -- a nineteenth squaring exceeds its budget.
  let left := (Array.range' 1 (18 - 1)).foldl (fun inner _ =>
            s!"compose({inner}, sq())") "sq()"
  let right := (Array.range' 1 (18 - 1)).foldl (fun inner _ =>
            s!"compose(sq(), {inner})") "sq()"
  let main := s!"    let left: Smooth<Line, Line> = {left};
    let right: Smooth<Line, Line> = {right};
    42 + verdict(same(left, left), 1)
       + verdict(same(left, right), 2)
       + verdict(same(composite(left), right), 3)
       + verdict(!same(left, compose(right, sq())), 4)"
  let s ← stackProgram "" main
  success (← check s)
  expect! (← run s) == exits 42

/-- The sum of the monomials of degree at most `degree` in three coordinates. -/
def monomials (coordinates : Array String) (degree : Nat) : String := Id.run do
  let mut terms := #[]
  for first in [0:degree + 1] do
    for second in [0:degree - first + 1] do
      for third in [0:degree - first - second + 1] do
        let factors :=
            ((coordinates.zip #[first, second, third]).filter
                    (fun (_, exponent) => exponent > 0)).map
                (fun (coordinate, exponent) => s!"{coordinate}^{exponent}")
        terms := terms.push (if factors.isEmpty then "1" else factors.joined "*")
  return terms.joined " + "

/-- The product of the monomials of degree at most `left` in a, b, c and those
of degree at most `right` in d, e, f. It has one term per pair, and the
runtime merges, evaluates and differentiates the composite term by term. -/
def products (left : Nat) (right : Nat) : IO Scratch := do
  let items := s!"indexed affine Space(SmoothR) = Affine(6)[a, b, c, d, e, f];
indexed primitive space_at = smooth_int_point(Smooth, Space, Pt);
indexed morphism factors: Smooth<Space, Plane> = pullback(x -> {monomials #["a", "b", "c"] left}, y -> {monomials #["d", "e", "f"] right});
indexed morphism times: Smooth<Plane, Line> = pullback(t -> x*y);
// The composite as one map against the two declared maps, at one point.
fn agrees(whole: Smooth<Space, Line>, product: Smooth<Space, Line>, p: Smooth<Pt, Space>) -> Bool \{
    let top: Cotangent<Line> = dline(compose(product, p), 1);
    same(whole, product)
        && lies_over(dline(compose(whole, p), 1), compose(product, p))
        && same_covector(pullback(whole, p, top), pullback(product, p, top))
}"
  let main := "    let product: Smooth<Space, Line> = compose(times(), factors());
    if agrees(composite(product), product, space_at(1, -1, 2, 1, 2, -1)) { 42 } else { 0 }"
  stackProgram items main

/-- 286 monomials and 455 monomials are within the 512 terms of a declared
image. Their product has 130130 terms and is not. -/
@[test] def a_composite_with_more_than_a_hundred_thousand_terms_checks_and_a_small_one_runs : IO Unit := do
  let short ← products SHORT_DEGREE SHORT_DEGREE
  success (← check short)
  expect! (← run short) == exits 42
  let s ← products 10 12
  success (← check s)
  exceeds s "execution work units"

@[test] def cotangent_declarations_reject_malformed_contracts_with_specific_codes : IO Unit := do
  for (declaration, code, message) in #[
    ("indexed primitive bad = differential(Smooth, Cotangent, Plane);",
     "E_SMOOTH",
     "the line object `Plane` of `differential` must be 1-dimensional, but it has dimension 2"),
    ("indexed primitive bad = cotangent_pullback(Smooth, Tangent, saved);",
     "E_SMOOTH",
     "`cotangent_pullback` needs a cotangent family, but `Tangent` is a tangent family"),
    ("indexed primitive bad = fiber_pairing(Tangent, Cotangent);",
     "E_SMOOTH",
     "`fiber_pairing` needs a cotangent family"),
    ("indexed primitive bad = cotangent_pullback(Smooth, Cotangent, cached);",
     "E_TYPE",
     "a cotangent pullback mode is saved or recomputed"),
    ("indexed primitive bad = fiber_component(Cotangent, Plane, t);",
     "E_AFFINE_COORDINATE",
     "`Plane` has no coordinate t"),
    ("indexed family BadFiber(object(profile::CInfAffine)) = cotangent constraints();",
     "E_TYPE",
     ""),
    ("indexed family BadFiber(object(profile::CInfAffine), object(profile::CInfAffine)) = tangent constraints(canonical(0), canonical(1));",
     "E_TYPE",
     ""),
    ("indexed family BadTape(object(profile::CInfAffine), object(profile::CInfAffine)) = tape constraints(canonical(0));",
     "E_TYPE",
     ""),
    ("indexed primitive bad = linearize(Smooth, Cotangent);", "E_TYPE", ""),
    ("indexed primitive bad = cotangent_backward(Smooth, Cotangent);", "E_TYPE", "")] do
    let stderr ← rejectsCotangent (← withCotangent declaration) code
    expect! stderr.contains message, s!"{declaration}: {stderr}"
  -- Fiber and tape families range over smooth objects only.
  for declaration in #[
    "indexed family BadFiber(object(AffineScheme)) = cotangent constraints(canonical(0));",
    "indexed family BadTape(object(AffineScheme), object(AffineScheme)) = tape constraints(canonical(0), canonical(1));"] do
    discard <| rejectsCotangent (← withCotangent s!"{PRESENTED}\n{declaration}") "E_TYPE"
  discard <| rejectsCotangent
      (← withCotangent
          s!"{PRESENTED}\nindexed primitive bad = fiber_vector(Cotangent, Smooth, QLine);")
      "E_SMOOTH"

@[test] def cotangent_forms_emit_from_the_frontend_request : IO Unit := do
  let raw ← request (← cotangentFixture (← COTANGENT_MAIN))
  expect! raw["version"] == currentProtocol
  let accepted ← kernel raw "check-entry"
  expect! accepted["ok"] == true, s!"{accepted.compress}"

@[test] def raw_wire_rejects_forged_fiber_and_tape_records : IO Unit := do
  let raw ← request (← cotangentFixture (← COTANGENT_MAIN))
  let pullback ← declarationPointer raw "pullback"
  let differential ← declarationPointer raw "differential"
  let linearize ← declarationPointer raw "linearize"
  let dx ← declarationPointer raw "dx"
  let cotangent ← declarationPointer raw "Cotangent"
  let tape ← declarationPointer raw "Tape"
  expect! (← raw.pointer pullback)["binding"]["op"] == "cotangent_pullback"
  expect! (← raw.pointer pullback)["binding"]["mode"] == "saved"
  expect! (← raw.pointer cotangent)["representation"] == "cotangent"
  expect! (← raw.pointer tape)["representation"] == "tape"
  let forged := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).set value
    return changed
  -- Tapes, fibers and certificates never come from the wire; unknown
  -- operations, modes and representations are protocol errors.
  let extra ← Place.of raw
  (← extra.pointer linearize)["binding"]["tape_value"].set (json% {"steps": []})
  assertWireRejected (← kernel (← extra.get) "check-entry") "E_PROTOCOL"
  let extra ← Place.of raw
  (← extra.pointer dx)["binding"]["index"].set (json% 0)
  assertWireRejected (← kernel (← extra.get) "check-entry") "E_PROTOCOL"
  for (path, value) in #[
    (s!"{pullback}/binding/mode", json% "cached"),
    (s!"{pullback}/binding/mode", json% 0),
    (s!"{pullback}/binding/op", json% "cotangent_"),
    (s!"{pullback}/binding/op", json% "gradient"),
    (s!"{linearize}/binding/op", json% "tape"),
    (s!"{linearize}/binding/op", json% "tape_literal"),
    (s!"{dx}/binding/op", json% "fiber_gradient"),
    (s!"{dx}/binding/coordinate", json% 0),
    (s!"{cotangent}/representation", json% "cotangent_bundle"),
    (s!"{tape}/representation", json% {"tape": []})] do
    assertWireRejected (← kernel (← (← forged path value).get) "check-entry") "E_PROTOCOL"
  -- Consistent but wrong data is rejected by the checker with its own code.
  for (path, value, code) in #[
    (s!"{differential}/binding/line/path", json% ["Plane"], "E_SMOOTH"),
    (s!"{pullback}/binding/cotangent/path", json% ["Tangent"], "E_SMOOTH"),
    (s!"{dx}/binding/coordinate", json% "z", "E_AFFINE_COORDINATE"),
    (s!"{cotangent}/representation", json% "tangent", "E_SMOOTH"),
    (s!"{tape}/representation", json% "smooth", "E_TYPE"),
    (s!"{linearize}/binding/tape/path", json% ["Cotangent"], "E_TYPE")] do
    assertWireRejected (← kernel (← (← forged path value).get) "check-entry") code
  let recomputed ← forged s!"{pullback}/binding/mode" (json% "recomputed")
  assertWireRejected (← kernel (← recomputed.get) "check-entry") "E_MODULE_SOURCE"
  let s ← cotangentFixture (← COTANGENT_MAIN)
  discard <| s.write "src/profile.vast"
      (← checkedReplace (← COTANGENT_PROFILE) "cotangent_pullback(Smooth, Cotangent, saved)"
          "cotangent_pullback(Smooth, Cotangent, recomputed)")
  let request ← request s
  let current := (← request.pointer (← declarationPointer request "pullback"))["binding"]
  expect! current["mode"] == "recomputed"
  let emitted ← kernel request "check-entry"
  expect! emitted["ok"] == true, s!"{emitted.compress}"

@[test] def metric_example_checks_builds_and_executes : IO Unit := do
  let s ← metricFixture (← METRIC_MAIN)
  success (← check s)
  expect! (← run s) == failed 0

@[test] def mutated_metric_observations_change_the_native_result : IO Unit := do
  -- Code 3: the Skew gradient is (1, 0), not (1, 1).
  let main ← checkedReplace (← METRIC_MAIN) "reads(gradient_skew(g(), p), 1, 0), 3)"
      "reads(gradient_skew(g(), p), 1, 1), 3)"
  -- Code 9: another Gram matrix lowers (5, -7) to (3, -9). The gradient of
  -- dg is still (1, 0), so no other observation changes.
  let main ← checkedReplace main "gram((2, 1), (1, 1))" "gram((2, 1), (1, 2))"
  -- Code 4: with the Euclidean Gram matrix, Lorentz no longer flips dy.
  let main ← checkedReplace main "gram((1, 0), (0, -1))" "gram((1, 0), (0, 1))"
  expect! (← run (← metricFixture main)) == failed 16

@[test] def metric_programs_lower_to_the_shared_smooth_runtime : IO Unit := do
  let raw ← request (← metricFixture (← METRIC_MAIN))
  let program ← lowered raw
  -- flat applies the declared Gram matrix, and sharp the inverse that the
  -- kernel certified. Euclid's Gram matrix is its own inverse.
  let calls ← program.primitives program.ir
  let mut matrices : Std.TreeMap String Nat := {}
  for call in calls.filter (·.name == "transform") do
    matrices := matrices.insert call.data (matrices.getD call.data 0 + 1)
  -- The code of the operation, then the rows with each entry as a fraction.
  let expected := #[
        -- The Gram matrix of Euclid, for both directions.
        ("30 2 2 1 1 0 1 2 0 1 1 1", 3),
        -- The Gram matrix of Skew and its inverse.
        ("30 2 2 2 1 1 1 2 1 1 1 1", 4),
        ("30 2 2 1 1 -1 1 2 -1 1 2 1", 2),
        -- Lorentz.
        ("30 2 2 1 1 0 1 2 0 1 -1 1", 1)
      ]
  expect! matrices == Std.TreeMap.ofArray expected
  -- The differential is compiled into Core (#623): a Jacobian step along the
  -- declared g, and the runtime reverse pass along the parameter h of each
  -- gradient function.
  expect! (← program.uses "jacobianStep") > 0, program.ir
  expect! (← program.uses "differential") == 0, program.ir
  expect! (← program.uses "pullback saved") == 3, program.ir
  -- The program declares one map. No other call has data of a metric: the
  -- Riemannian certificate does not reach the program, and there is no
  -- operation for a gradient.
  let others := calls.filter (·.name != "transform")
  expect! (Std.TreeSet.ofArray (others.map fun call => s!"{call.name}: {call.data}")).toArray ==
      #["fiberAt: 21", "fiberComponent: 24 0", "fiberComponent: 24 1", "fiberEqual: 22", "fiberPairing: 23",
        "fiberVector: 20", "jacobianStep: 48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1", "pullback saved: 25",
        "smoothApply: 19", "smoothIntPoint: 17", "smoothMap: 14 2 0 1 2 2 2 0 1 1 2 0 1 1 1"]

@[test] def oversized_gram_entries_are_rejected_before_any_certificate : IO Unit := do
  -- (L^16)^16 has about 54,000 bits. The kernel bounds each entry before
  -- it computes the inverse and the L D L^T factorization. The matrix
  -- diag((L^16)^16, 0) is singular, and the example declares nondegenerate
  -- and Riemannian evidence for it: a certificate computed before the
  -- entry bound would report E_METRIC.
  let started ← IO.monoMsNow
  let stderr ← rejectsMetric
      (← replacingMetric "gram((2, 1), (1, 1))" s!"gram((({BIG}^16)^16, 0), (0, 0))") "E_LIMIT"
  expect! stderr.contains "the Gram entry in row 1, column 1 has more than 512 bits", stderr
  expect! ((← IO.monoMsNow) - started) < 30000
  -- The same singular matrix with a small entry reaches the certificate.
  let stderr ← rejectsMetric (← replacingMetric "gram((2, 1), (1, 1))" "gram((2, 0), (0, 0))")
      "E_METRIC"
  expect! stderr.contains
        "the metric `smooth_metric::Skew` is singular, so it has no nondegenerate evidence",
    stderr

/-- A dense symmetric 16 × 16 Gram matrix whose 136 independent entries have
pairwise distinct denominators. The entry in row i and column j ≥ i is a
product of `factors` fractions. Each has a denominator d of `digits`
digits, 10^(digits − 1) plus a small odd number of its own, and is
(9d + 1)/d on the diagonal and 1/d elsewhere. So the matrix is diagonally
dominant, and it is positive definite. With `singular`, row and column 15
repeat row and column 0. -/
def distinctGram (digits : Nat) (factors : Nat) (singular : Bool) : String :=
  let fold := fun (i : Nat) => if singular && i == 15 then 0 else i
  let pad := digits - 1
  let rows := (Array.range 16).map fun i =>
    let entries := (Array.range 16).map fun j =>
      let (low, high) := (min (fold i) (fold j), max (fold i) (fold j))
      let fractions := (Array.range factors).map fun factor =>
        let odd := 2 * (16 * low + high) + 1 + 512 * factor
        if low == high then s!"frac(9{(9 * odd + 1).padded pad}, 1{odd.padded pad})"
        else s!"frac(1, 1{odd.padded pad})"
      fractions.joined " * "
    s!"({entries.joined ", "})"
  s!"gram({rows.joined ", "})"

/-- The object `Big` of dimension 16. -/
def bigObject : String :=
  let coordinates := (Array.range 16).map (fun i => s!"c{i}")
  s!"indexed affine Big(profile::SmoothR) = Affine(16)[{coordinates.joined ", "}];"

/-- A metric `name` on `Big` with `copies` evidence declarations of each kind
in `kinds`. -/
def metricWithEvidence (name : String) (gram : String) (kinds : Array String) (copies : Nat)
    : String := Id.run do
  let mut declarations := s!"indexed metric {name}: MetricForm<Big> = {gram};"
  for kind in kinds do
    for copy in [0:copies] do
      declarations := declarations ++ s!"\nindexed evidence {name}_{kind}_{copy} = {kind}({name});"
  return declarations

@[test] def a_dense_metric_on_sixteen_coordinates_is_certified_within_the_bound : IO Unit := do
  -- Both matrices are diagonally dominant, so each is positive definite and
  -- has both kinds of evidence.
  -- `Shared` has L * L on the diagonal and 1 / L elsewhere. With one
  -- denominator its certificates are small, and its matrix bound is 10,255
  -- of the 16,384 bits of `metricMatrixBits`.
  let rows := (Array.range 16).map (fun i =>
            let entries := (Array.range 16).map (fun j =>
                      if i == j then s!"{BIG} * {BIG}" else s!"frac(1, {BIG})")
            s!"({entries.joined ", "})")
  -- `Distinct` has pairwise distinct 19-digit denominators, and its matrix
  -- bound is 15,961 bits. Its certificates have entries of about that
  -- size, so it is close to the largest work that the bound admits. The
  -- check takes about 7 seconds on a development machine.
  let declarations :=
      #[
            bigObject,
            metricWithEvidence "Shared" s!"gram({rows.joined ", "})" BOTH_KINDS 1,
            metricWithEvidence "Distinct" (distinctGram 19 1 false) BOTH_KINDS 1].joined "\n"
  let started ← IO.monoMsNow
  success (← check (← metricFixture (← withMetric declarations)))
  expect! ((← IO.monoMsNow) - started) < 120000

@[test] def a_dense_metric_beyond_the_matrix_bound_is_rejected_before_any_certificate : IO Unit := do
  -- Every entry is within `metricEntryBits`, and both kinds of evidence are
  -- declared. With products of two fractions with distinct 63-digit
  -- denominators the matrix bound is 110,817 bits. Without that bound, the
  -- two certificates of this matrix take about two minutes. With distinct
  -- 20-digit denominators the matrix bound is 16,801 bits, one digit beyond
  -- the matrix that the test above certifies.
  for (digits, factors) in #[(63, 2), (20, 1)] do
    let declarations :=
        #[
              bigObject,
              metricWithEvidence "Dense" (distinctGram digits factors false) BOTH_KINDS 1].joined
            "\n"
    let started ← IO.monoMsNow
    let stderr ← rejectsMetric (← withMetric declarations) "E_LIMIT"
    expect! stderr.contains s!"the Gram matrix of the metric `smooth_metric::Dense` {MATRIX_LIMIT}",
      stderr
    expect! ((← IO.monoMsNow) - started) < 30000

@[test] def a_singular_metric_beyond_the_matrix_bound_is_a_limit_error_not_a_metric_error : IO Unit := do
  -- Rows 1 and 16 are equal, so the matrix has no inverse. A certificate
  -- computed before the matrix bound would report E_METRIC.
  let oversized :=
      #[bigObject, metricWithEvidence "Dense" (distinctGram 63 1 true) #["nondegenerate"] 1].joined
          "\n"
  let started ← IO.monoMsNow
  let stderr ← rejectsMetric (← withMetric oversized) "E_LIMIT"
  expect! stderr.contains MATRIX_LIMIT, stderr
  expect! ((← IO.monoMsNow) - started) < 30000
  -- The same singular matrix with 5-digit denominators is within the
  -- bound, and it reaches the certificate.
  let small :=
      #[bigObject, metricWithEvidence "Dense" (distinctGram 5 1 true) #["nondegenerate"] 1].joined
          "\n"
  let stderr ← rejectsMetric (← withMetric small) "E_METRIC"
  expect! stderr.contains
        "the metric `smooth_metric::Dense` is singular, so it has no nondegenerate evidence",
    stderr

@[test] def repeated_evidence_shares_one_certificate_and_one_check : IO Unit := do
  -- 48 evidence declarations of each kind for one dense metric with
  -- distinct 12-digit denominators. The kernel computes one certificate for
  -- each kind, and each audit of the declarations checks it once: the
  -- check takes about 4 seconds on a development machine. With a
  -- certificate and a check for each declaration it takes about 3 minutes.
  let declarations :=
      #[bigObject, metricWithEvidence "Dense" (distinctGram 12 1 false) BOTH_KINDS 48].joined "\n"
  let started ← IO.monoMsNow
  success (← check (← metricFixture (← withMetric declarations)))
  expect! ((← IO.monoMsNow) - started) < 120000

@[test] def metric_operations_reject_wrong_objects_and_variances : IO Unit := do
  -- Wrong operand objects and variances are E_ENDPOINT role failures, covered
  -- by smooth_endpoint_errors_name_the_failing_role. flat returns a covector,
  -- so expecting a vector from it is a type error.
  discard <| rejectsMetric
      (← withMetric "fn bad() -> Tangent<Plane> { flat_skew(vplane(plane_at(1, 2), 1, 0)) }")
      "E_TYPE"

/-- The E_ENDPOINT explainer names the failing operand role of each smooth,
fiber and metric primitive: its family first, then its objects. -/
@[test] def smooth_endpoint_errors_name_the_failing_role : IO Unit := do
  for (body, message) in #[
    ("fn bad() -> Bool { same(compose(f(), f()), gf()) }",
     "compose requires a second map with target Line (the first map's source), but the supplied second map has target Plane"),
    ("fn bad() -> Bool { same(f(), g()) }",
     "same requires a second map with source Line (the first map's source), but the supplied second map has source Plane")] do
    let stderr ← rejects (← with' body) "E_ENDPOINT"
    expect! stderr.contains message, s!"{body}: {stderr}"
  for (body, message) in #[
    ("fn bad() -> Bool { lies_over(pullback(g(), plane_at(3, 9), dplane(plane_at(3, 9), 1, 0)), plane_at(3, 9)) }",
     "pullback requires a seed with object Line (the map's target), but the supplied seed has object Plane"),
    ("indexed primitive vline = fiber_vector(Tangent, Smooth, Line);\nfn bad() -> Bool { lies_over(pullback(sq(), line_at(3), vline(line_at(9), 1)), line_at(3)) }",
     "pullback requires a seed of family Cotangent, but the supplied seed has family Tangent"),
    ("fn bad() -> Bool { lies_over(pullback(f(), plane_at(3, 9), dplane(plane_at(3, 9), 1, 0)), line_at(3)) }",
     "pullback requires a point with target Line (the map's source), but the supplied point has target Plane"),
    ("fn bad() -> Bool { lies_over(differential(f(), line_at(3)), line_at(3)) }",
     "differential requires a function with target Line (the primitive's declared line), but the supplied function has target Plane"),
    ("fn bad() -> Bool { lies_over(differential(g(), line_at(3)), line_at(3)) }",
     "differential requires a point with target Plane (the function's source), but the supplied point has target Line"),
    ("fn bad() -> Bool { lies_over(backward(linearize(f(), plane_at(3, 9)), dplane(plane_at(3, 9), 1, 0)), line_at(3)) }",
     "linearize requires a point with target Line (the map's source), but the supplied point has target Plane"),
    ("fn bad() -> Bool { lies_over(backward(linearize(f(), line_at(3)), dline(line_at(3), 1)), line_at(3)) }",
     "backward requires a seed with object Plane (the tape's target), but the supplied seed has object Line"),
    ("fn bad() -> Bool { lies_over(dline(line_at(3), 1), plane_at(3, 9)) }",
     "lies_over requires a point with target Line (the element's object), but the supplied point has target Plane"),
    ("fn bad() -> Bool { lies_over(vplane(plane_at(1, 2), 1, 0), plane_at(1, 2)) }",
     "lies_over requires an element of family Cotangent, but the supplied element has family Tangent"),
    ("fn bad() -> Bool { lies_over(dline(plane_at(3, 9), 1), line_at(3)) }",
     "dline requires a point with target Line (the primitive's declared object), but the supplied point has target Plane"),
    ("fn bad() -> Bool { same_covector(vplane(plane_at(1, 2), 1, 0), vplane(plane_at(1, 2), 1, 0)) }",
     "same_covector requires a first element of family Cotangent, but the supplied first element has family Tangent"),
    ("fn bad() -> Bool { same_covector(dline(line_at(3), 1), dplane(plane_at(3, 9), 1, 0)) }",
     "same_covector requires a second element with object Line (the first element's object), but the supplied second element has object Plane"),
    ("fn bad() -> Int { pair_first(dx(dline(line_at(3), 1))) }",
     "dx requires an element with object Plane (the primitive's declared object), but the supplied element has object Line"),
    ("fn bad() -> Int { pair_first(pairing(dline(line_at(1), 1), vplane(plane_at(1, 2), 1, 0))) }",
     "pairing requires a vector with object Line (the covector's object), but the supplied vector has object Plane"),
    ("fn bad() -> Int { pair_first(pairing(differential(g(), plane_at(1, 2)), differential(g(), plane_at(1, 2)))) }",
     "pairing requires a vector of family Tangent, but the supplied vector has family Cotangent"),
    ("fn bad() -> Int { pair_first(pairing(vplane(plane_at(1, 2), 3, 4), differential(g(), plane_at(1, 2)))) }",
     "pairing requires a covector of family Cotangent, but the supplied covector has family Tangent"),
    ("fn bad() -> Int { pair_first(pairing(vplane(plane_at(1, 2), 3, 4), vplane(plane_at(1, 2), 3, 4))) }",
     "pairing requires a covector of family Cotangent, but the supplied covector has family Tangent"),
    ("fn bad() -> Smooth<Line, Plane> { composite(linearize(f(), line_at(3))) }",
     "composite requires a map of family Smooth, but the supplied map has family Tape")] do
    let stderr ← rejectsCotangent (← withCotangent body) "E_ENDPOINT"
    expect! stderr.contains message, s!"{body}: {stderr}"
  for (body, message) in #[
    ("fn bad() -> Cotangent<Plane> { flat_skew(differential(g(), plane_at(1, 2))) }",
     "flat_skew requires a vector of family Tangent, but the supplied vector has family Cotangent"),
    ("fn bad() -> Tangent<Plane> { sharp_skew(vplane(plane_at(1, 2), 1, 0)) }",
     "sharp_skew requires a covector of family Cotangent, but the supplied covector has family Tangent"),
    ("indexed primitive vline = fiber_vector(Tangent, Smooth, Line);\nfn bad() -> Cotangent<Plane> { flat_skew(vline(line_at(1), 1)) }",
     "flat_skew requires a vector with object Plane (the metric's object), but the supplied vector has object Line"),
    ("indexed primitive dline = fiber_vector(Cotangent, Smooth, Line);\nfn bad() -> Tangent<Plane> { sharp_skew(dline(line_at(1), 1)) }",
     "sharp_skew requires a covector with object Plane (the metric's object), but the supplied covector has object Line")] do
    let stderr ← rejectsMetric (← withMetric body) "E_ENDPOINT"
    expect! stderr.contains message, s!"{body}: {stderr}"

@[test] def metric_forms_emit_from_the_frontend_request : IO Unit := do
  let raw ← request (← metricFixture (← METRIC_MAIN))
  expect! raw["version"] == currentProtocol
  expect! (← kernel raw "check-entry")["ok"] == true

@[test] def raw_wire_rejects_forged_metric_records : IO Unit := do
  let raw ← request (← metricFixture (← METRIC_MAIN))
  let skew ← declarationPointer raw "Skew"
  let euclid ← declarationPointer raw "Euclid"
  let invertible ← declarationPointer raw "SkewInvertible"
  let positive ← declarationPointer raw "SkewPositive"
  let flat ← declarationPointer raw "flat_skew"
  let sharp ← declarationPointer raw "sharp_skew"
  expect! (← raw.pointer skew)["kind"] == "metric"
  expect! (← raw.pointer skew)["gram"]["kind"] == "gram"
  expect! (← raw.pointer euclid)["gram"]["kind"] == "euclidean"
  expect! (← raw.pointer invertible)["evidence"] == "nondegenerate"
  expect! (← raw.pointer positive)["evidence"] == "riemannian"
  expect! (← raw.pointer flat)["binding"]["op"] == "flat"
  expect! (← raw.pointer sharp)["binding"]["op"] == "sharp"
  let identity := json% [["1", "0"], ["0", "1"]]
  -- Certificates and matrices never come from the wire.
  for (pointer, field) in #[
    (invertible, "inverse"),
    (positive, "lower"),
    (positive, "pivots"),
    (skew, "inverse"),
    (s!"{euclid}/gram", "rows"),
    (s!"{flat}/binding", "gram"),
    (s!"{sharp}/binding", "inverse"),
    (s!"{sharp}/binding", "object")] do
    let extra ← Place.of raw
    (← extra.pointer pointer)[field].set identity
    assertWireRejected (← kernel (← extra.get) "check-entry") "E_PROTOCOL"
  -- A record without its metric, evidence or Gram matrix selects nothing
  -- by default: it is rejected.
  for (pointer, field) in #[
    (s!"{flat}/binding", "metric"),
    (s!"{sharp}/binding", "metric"),
    (s!"{sharp}/binding", "evidence"),
    (skew, "gram"),
    (invertible, "metric"),
    (invertible, "evidence")] do
    let missing ← Place.of raw
    let record ← missing.pointer pointer
    expect! (← record.erase field).isSome, s!"{pointer} has no {field}"
    assertWireRejected (← kernel (← missing.get) "check-entry") "E_PROTOCOL"
  let forged := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).set value
    return changed
  for (path, value) in #[
    (s!"{flat}/binding/op", json% "gradient"),
    (s!"{flat}/binding/op", json% "flat_"),
    (s!"{sharp}/binding/op", json% "metric_sharp"),
    (s!"{invertible}/evidence", json% "positive"),
    (s!"{euclid}/gram/kind", json% "identity"),
    (s!"{skew}/gram/rows/0/0", json% "2")] do
    assertWireRejected (← kernel (← (← forged path value).get) "check-entry") "E_PROTOCOL"
  -- Consistent but wrong data is rejected by the checker with its own code.
  for (path, value, code) in #[
    (s!"{skew}/gram/rows/1/0", json% {"op": "natural", "value": "0"}, "E_METRIC"),
    (s!"{positive}/metric/path", json% ["Lorentz"], "E_METRIC"),
    (s!"{sharp}/binding/evidence/path", json% ["SkewPositive"], "E_METRIC"),
    (s!"{sharp}/binding/evidence/path", json% ["EuclidInvertible"], "E_METRIC"),
    (s!"{flat}/binding/metric/path", json% ["Plane"], "E_METRIC"),
    (s!"{flat}/binding/tangent/path", json% ["Cotangent"], "E_SMOOTH")] do
    assertWireRejected (← kernel (← (← forged path value).get) "check-entry") code

def acceptanceFixture (main : String) : IO Scratch := do
  let s ← Scratch.empty "smooth differential"
  s.copyStdlib stdlibPackages #[]
  discard <| s.write "Vastitas.toml"
      (← checkedReplace (← read "examples/packages/geometry/smooth-differential/Vastitas.toml")
          "../../../../stdlib" "stdlib")
  discard <| s.write "src/main.vast" main
  discard <| s.write "src/profile.vast" (← ACCEPTANCE_PROFILE)
  return s

/-- The acceptance program with extra items inserted before its helpers. -/
def withAcceptance (extra : String) : IO String := do
  expect! (← ACCEPTANCE_MAIN).contains "fn verdict("
  return (← ACCEPTANCE_MAIN).replaceFirst "fn verdict(" s!"{extra}\nfn verdict("

def rejectsAcceptance (main : String) (code : String) : IO String := do
  expectCode (← check (← acceptanceFixture main)) code

/-- `source` with its only occurrence of `from` replaced by `to`. -/
def mutate (source : String) (from' : String) (to : String) : IO String := do
  expect! source.count from' == 1, s!"{from'.quote} must occur once"
  return source.replaceFirst from' to

@[test] def smooth_example_checks_builds_and_executes : IO Unit := do
  let s ← acceptanceFixture (← ACCEPTANCE_MAIN)
  success (← check s)
  expect! (← run s) == failed 0

@[test] def mutated_observations_change_the_native_result : IO Unit := do
  -- Within a group, the mutations falsify disjoint observations. Every
  -- code is falsified by some group.
  let groups := #[(#[
           -- 12 dt, not 13 dt.
           ("reads(stepped, 12, 1), 1)", "reads(stepped, 13, 1), 1)", #[1]),
           -- The result does not lie over g(f(3)) = 18.
           ("verdict(lies_over(stepped, x), 6)", "verdict(lies_over(stepped, line_at(18)), 6)", #[6]),
           -- A failure reads (0, 0), not the rational 0.
           ("reads(wrong, 0, 0), 11)", "reads(wrong, 0, 1), 11)", #[11]),
           -- Recomputing from the seed 3 dt gives 36 dt.
           ("pullback_recomputed(gAfterF, x, seed)", "pullback_recomputed(gAfterF, x, dline(line_at(18), 3))", #[12]),
           -- A after B instead of B after A.
           ("pullback(compose(shearB(), shearA()), zero", "pullback(compose(shearA(), shearB()), zero", #[16]),
           -- diag(1, 2) for the Euclidean metric gives the gradient (2, 1/2).
           ("Euclid: MetricForm<Plane> = euclidean;", "Euclid: MetricForm<Plane> = gram((1, 0), (0, 2));", #[19])
         ], 298017), (#[
           -- Along the composite program, 2 dt pulls back to 24 dt.
           ("pullback(gAfterF, x, seed)), 2)", "pullback(gAfterF, x, dline(line_at(18), 2))), 2)", #[2]),
           ("!lies_over(stepped, line_at(18)), 7)", "!lies_over(stepped, x), 7)", #[7]),
           -- A seed at 18 instead of 17 is accepted and reads 12.
           ("dline(line_at(17), 1)", "dline(line_at(18), 1)", #[8, 11]),
           -- A tape from 2 rejects the seed at g(f(3)) = 18.
           ("linearize(gAfterF, x)", "linearize(gAfterF, line_at(2))", #[13]),
           ("pullback(compose(shearA(), shearB()), zero", "pullback(compose(shearB(), shearA()), zero", #[17]),
           -- With the Euclidean Gram matrix, Lorentz no longer flips dy.
           ("gram((1, 0), (0, -1))", "gram((1, 0), (0, 1))", #[21]),
           -- An outer map with value 324 at 18 and derivative 6 = sq'(3)
           -- there: the recomputed pullback reads 72, as it would if
           -- the recompute pass evaluated sq' at the input 3. The tape
           -- from 3 (code 14) still rejects the seed at 16.
           ("sq: Smooth<Line, Line> = pullback(t -> t^2);", "sq: Smooth<Line, Line> = pullback(t -> 6*t + 216);", #[25])
         ], 17896642), (#[
           -- Along the composite as one map, -dt pulls back to -12 dt.
           ("pullback(composite(gAfterF), x, seed)", "pullback(composite(gAfterF), x, dline(line_at(18), -1))", #[3]),
           -- The right intermediate point f(3) and seed at 18: the
           -- detour succeeds, also after the identity.
           ("compose(f(), line_at(2)), dline(line_at(8), 1)", "compose(f(), line_at(3)), dline(line_at(18), 1)", #[9, 10]),
           -- A tape from 3 accepts a seed at sq(3) = 9.
           ("dline(line_at(16), 1)", "dline(line_at(9), 1)", #[14]),
           ("reads_covector(dg, 2, 1), 18)", "reads_covector(dg, 1, 2), 18)", #[18]),
           ("gradient(g(), p, using = Euclid, evidence = EuclidInvertible), gradient(g(), p, using = Skew, evidence = SkewInvertible)), 22)", "gradient(g(), p, using = Euclid, evidence = EuclidInvertible), gradient(g(), p, using = Euclid, evidence = EuclidInvertible)), 22)", #[22]),
           -- dg pairs with the Euclidean gradient (2, 1) to 5.
           ("pair_first(pairing(dg, gradient(g(), p, using = Skew, evidence = SkewInvertible))) == 2", "pair_first(pairing(dg, gradient(g(), p, using = Euclid, evidence = EuclidInvertible))) == 2", #[24])
         ], 10625796), (#[
           -- A declared map with gf(3) = 18 but derivative 6 at 3.
           ("pullback(t -> 2*t^2);", "pullback(t -> t^2 + 9);", #[4, 5]),
           -- The identity keeps a covector that is not a failure.
           ("pullback(idL(), x, detour)", "pullback(idL(), x, stepped)", #[10]),
           -- A map that fixes (1, 2) but is not the identity.
           ("idP: Smooth<Plane, Plane> = identity;", "idP: Smooth<Plane, Plane> = pullback(x -> x, y -> 2*y - 2);", #[15]),
           -- Another Skew metric gives the gradient (3, -1), which pairs
           -- with dg to 5.
           ("gram((2, 1), (1, 1))", "gram((1, 1), (1, 2))", #[20, 24]),
           -- sharp under Skew after flat under Euclid.
           ("sharp_skew(flat_skew(v))", "sharp_skew(flat_euclid(v))", #[23])
         ], 13124120)]
  let mut shown : Std.TreeSet Nat := {}
  for (index, (mutations, expected)) in groups.enumerated do
    let mut main ← ACCEPTANCE_MAIN
    let mut flipped : Std.TreeSet Nat := {}
    for (from', to, codes) in mutations do
      main := (← mutate main from' to)
      for code in codes do
        expect! !flipped.contains code, s!"group {index} repeats code {code}"
        flipped := flipped.insert code
    let bits := (flipped.toArray.map (fun code => 1 <<< (code - 1))).sum
    expect! expected == bits, s!"group {index}: {repr flipped}"
    let masked ← acceptanceFixture (← failureMask main CODES)
    expect! (← reverseResults (← request masked)) == (bits, bits), s!"group {index}"
    -- The masked program returns the mask, and its exit code is the low byte.
    let result := { failed expected with status := expected % 256 }
    expect! (← run masked) == result, s!"group {index}: {repr flipped}"
    if index == 0 then
      -- The shipped codes add up: 1 + 6 + 11 + 12 + 16 + 19.
      expect! (← run (← acceptanceFixture main)) == failed 65
    shown := shown.insertMany flipped
  expect! shown == Std.TreeSet.ofArray (Array.range' 1 CODES)

@[test] def smooth_forms_emit_from_the_frontend_request : IO Unit := do
  let raw ← request (← acceptanceFixture (← ACCEPTANCE_MAIN))
  expect! raw["version"] == currentProtocol
  let accepted ← kernel raw "check-entry"
  expect! accepted["ok"] == true, s!"{accepted.compress}"

@[test] def acceptance_rejects_wrong_objects_and_a_gradient_primitive_statically : IO Unit := do
  -- A seed over the plane for the composite program on the line. The
  -- message names the seed's role and the expected and actual objects.
  let stderr ← rejectsAcceptance
      (← withAcceptance
          "fn bad() -> Bool { lies_over(pullback(compose(g(), f()), line_at(3), dplane(plane_at(3, 9), 1, 0)), line_at(3)) }")
      "E_ENDPOINT"
  expect! stderr.contains
        "pullback requires a seed with object Line (the map's target), but the supplied seed has object Plane",
    stderr
  -- The stepwise pullback's signature fixes the seed's object.
  let stderr ← rejectsAcceptance
      (← withAcceptance
          "fn bad() -> Bool { lies_over(stepwise(line_at(3), dplane(plane_at(18, 0), 1, 0)), line_at(3)) }")
      "E_TYPE"
  expect! stderr.contains "expected Cotangent<Line>, found Cotangent<Plane>", stderr
  -- There is no gradient primitive: a gradient is an ordinary function
  -- that applies sharp, with a named metric and evidence, to the differential.
  let stderr ← rejectsAcceptance
      (← withAcceptance
          "indexed primitive grad = gradient(Cotangent, Tangent, using = Skew, evidence = SkewInvertible);")
      "E_TYPE"
  expect! stderr.contains "unknown indexed primitive contract", stderr

/-- JSON pointer to the result expression of a named function in the root module. -/
def resultPointer (raw : Json) (name : String) : IO String := do
  let package ← ((← raw["packages"].items).findIdx?
      (fun (p : Json) => p["source"] == raw["root"])).must
  let functions ← raw["packages"][package]["modules"][0]["functions"].items
  let f ← (functions.findIdx? (fun (f : Json) => f["name"] == name)).must
  return s!"/packages/{package}/modules/0/functions/{f}/body/result"

@[test] def tampered_acceptance_bodies_are_rejected_by_the_kernel : IO Unit := do
  let raw ← request (← acceptanceFixture (← ACCEPTANCE_MAIN))
  let stepwise ← resultPointer raw "stepwise"
  let packages ← raw["packages"].items
  let p ← (packages.findIdx? (fun (p : Json) => p["name"] == "vastitas_differential")).must
  let functions ← (← packages[p]?.must)["modules"][0]["functions"].items
  let f ← (functions.findIdx? (fun (f : Json) => f["name"] == "gradient")).must
  let gradient := s!"/packages/{p}/modules/0/functions/{f}/body/result"
  expect! (← raw.pointer stepwise)["callee"] == "pullback"
  expect! (← raw.pointer gradient)["callee"] == "e::sharp"
  let forged := fun (path : String) (value : Json) => do
    let changed ← Place.of raw
    (← changed.pointer path).set value
    return changed
  let swapped ← Place.of (← raw.pointer s!"{stepwise}/args")
  swapped.swap 1 2
  for (path, value, code) in #[
    -- The inner pullback along f instead of g.
    (s!"{stepwise}/args/2/args/0/callee", json% "f", "E_ENDPOINT"),
    -- The point and the seed swapped.
    (s!"{stepwise}/args", ← swapped.get, "E_ENDPOINT"),
    -- The application cannot lend its own private primitive to the library.
    (s!"{gradient}/callee", json% "flat_skew", "E_NAME"),
    -- An ordinary function cannot replace the evidence projection.
    (s!"{gradient}/callee", json% "gradient", "E_TYPE"),
    -- The primitive behind the name must be a differential.
    (s!"{gradient}/args/0/callee", json% "pullback", "E_TYPE"),
    -- The input point cannot stand in for a cotangent.
    (s!"{gradient}/args/0", (← raw.pointer s!"{gradient}/args/0/args/1"), "E_ENDPOINT")
  ] do
    assertWireRejected (← kernel (← (← forged path value).get) "check-entry") code

/-- A product of the 455-term image `(1 + c0 + … + c11)^3` and the constant 1
takes about 10⁵ merge steps. The kernel charges each product of an image
for the steps that it performs (`AlgebraBasis.mul`, #768), about 10⁵ units
here. It charged 456 units before, so the image with 300 such factors was
accepted after about 6 seconds on a developer machine. -/
@[test] def an_image_with_many_constant_factors_ends_on_work : IO Unit := do
  let sum := (Array.range 12).map (fun i => s!"c{i}")
  let image := fun (factors : Nat) => s!"(1 + {sum.joined " + "})^3{" * 1".times factors}"
  let declarations := fun (factors : Nat) =>
    s!"{bigObject}\nindexed morphism wide: Smooth<Big, Line> = pullback(t -> {image factors});"
  success (← check (← fixture (← with' (declarations 2))))
  let started ← IO.monoMsNow
  let message ← rejects (← with' (declarations 300)) "E_LIMIT"
  expect! message.contains "algebraic work limit exceeded", message
  expect! ((← IO.monoMsNow) - started) < 30000

end Vastitas.Test.SmoothDifferential
