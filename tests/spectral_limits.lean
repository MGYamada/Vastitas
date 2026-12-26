import tests.common

/-! The limits of the spectral profile (Stage 5, #806; C16). A free module has
rank at most `spectralRank` = 4; a trace power and a branch exponent are at
most `spectralPower` = 8; every polynomial that the kernel reads or computes
stays within the term limit `algebraTerms`, and the computation of a
spectral pair, a trace power and a witness check within the work budget
`algebraWork`. Each limit is the kernel's `E_LIMIT` with its exact message,
reported instead of the error of the comparison that it guards (no
`E_SPECTRAL` identity or symmetry message appears), and within a time bound
far below that of a check. The declarations at the limits are accepted. -/
namespace Vastitas.Test.SpectralLimits

open Lean (Json toJson)
open System (FilePath)

/-- The time that one check may take. On a developer machine each check below
takes less than a second. -/
def BOUND : Nat := 30000

/-- The time within which a limit is reported. A limit stops the check before
the products and comparisons that it guards; on a developer machine each
limit below is reported within half a second. -/
def LIMIT_BOUND : Nat := 10000

/-- The output of a check and the time that it took. -/
structure Checked where
  output : Output
  elapsed : Nat

/-- Checks a package with the object `C = Affine(dimension)[x0, …]` and the
spectral declarations `declarations`, and returns the output and the time.
The check must end within `BOUND`. -/
partial def check (dimension : Nat) (declarations : String) : IO Checked := do
  prepareStdlibPackage
  let s ← Scratch.empty "spectral limits"
  discard <| s.write "Vastitas.toml"
      s!"[package]\nedition = \"2026\"\nname = \"spectral_limits\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n\n[dependencies]\nstd = \{ path = {((← root) / "stdlib").toString.quote} }\n"
  let coordinates := (Array.range dimension).map (fun i => s!"x{i}")
  discard <| s.write "main.vast" s!"use std::geometry::smooth::affine::SmoothR;\n\
             use std::geometry::smooth::affine::Smooth;\n\
             use std::geometry::smooth::affine::Line;\n\
             use std::linalg::spectral::FreeModule;\n\
             use std::linalg::spectral::Endomorphism;\n\
             use std::linalg::spectral::Spectrum;\n\
             use std::linalg::spectral::Branch;\n\
             indexed affine C(SmoothR) = Affine({dimension})[{coordinates.joined ", "}];\n\
             {declarations}\n\
             fn main() -> Int \{ 42 }\n"
  let started ← IO.monoMsNow
  let output ← s.checkManifest "Vastitas.toml"
  let elapsed := ((← IO.monoMsNow) - started)
  expect! elapsed < BOUND, s!"the check took {repr elapsed}"
  return { output := output, elapsed := elapsed : Checked }

/-- Parts of the messages of the comparisons that the limits guard: the
identities of a certificate, the gap certificate and `symmetric`. -/
def COMPARISONS : Array String :=
  #[
    "E_SPECTRAL",
    "failed its check",
    "failed Jacobi's formula",
    "does not certify the gap",
    "differs from its entry"]

/-- The rotation field of the plane with its spectrum. -/
def ROTATION : String := "indexed free_module V: FreeModule<C> = basis(e1, e2);
indexed endomorphism H: Endomorphism<C> = rows((x0, x1), (x1, -x0)) of V symmetric;
indexed spectrum S: Spectrum<C> = eigen(H, t);"

/-- `(1 + x0 + … + x{k-1})^power`. -/
def sum (k : Nat) (power : Nat) : String :=
  let terms := (Array.range k).map (fun i => s!"x{i}")
  s!"(1 + {terms.joined " + "})^{power}"

/-- `basis(e1, …, en)`. -/
def basis (n : Nat) : String :=
  let vectors := (Array.range' 1 n).map (fun i => s!"e{i}")
  s!"basis({vectors.joined ", "})"

/-- `rows(…)` of the `n × n` matrix with `entry(i, j)` in row `i` and column `j`. -/
def rows (n : Nat) (entry : Nat → Nat → String) : String :=
  let rows := (Array.range n).map fun i => s!"({((Array.range n).map (entry i)).joined ", "})"
  s!"rows({rows.joined ", "})"

/-- The check fails within `LIMIT_BOUND` with `E_LIMIT` at `main.vast`, whose
first diagnostic says exactly `message`, and no message of a comparison
appears. -/
def limited (checked : Checked) (message : String) : IO Unit := do
  let error ← expectCode checked.output "E_LIMIT"
  let first := error.textLines[0]?.getD ""
  let (location, reported) ← (first.splitOnce?
      ": E_LIMIT: ").mustOr s!"no E_LIMIT diagnostic first: {error}"
  expect! location.contains "main.vast:", error
  expect! reported == message, error
  for comparison in COMPARISONS do
    expect! !error.contains comparison, s!"{comparison}: {error}"
  expect! checked.elapsed < LIMIT_BOUND, s!"the limit took {repr checked.elapsed}"

/-- A free module of rank 4 is at the limit, with a field, its spectrum and its
eighth trace power. A fifth basis vector is `E_LIMIT` at the free module:
the field on it is declared `symmetric` and is not, and the limit is
reported instead of that comparison's `E_SPECTRAL` (C1, C12). -/
@[test] def the_rank_is_bounded_at_the_free_module : IO Unit := do
  let field := fun (n : Nat) => do
    return s!"indexed free_module V: FreeModule<C> = {basis n};\n\
             indexed endomorphism H: Endomorphism<C> = {rows n fun i j => if i <= j then s!"x{(i + j) % 2}" else "0"} of V symmetric;\n\
             indexed spectrum S: Spectrum<C> = eigen(H, t);\n\
             indexed morphism tr8: Smooth<C, Line> = trace_power(H, 8);"
  let symmetric := s!"indexed free_module V: FreeModule<C> = {basis 4};\n\
         indexed endomorphism H: Endomorphism<C> = {rows 4 fun i j => s!"x{(i + j) % 2}"} of V symmetric;\n\
         indexed spectrum S: Spectrum<C> = eigen(H, t);\n\
         indexed morphism tr8: Smooth<C, Line> = trace_power(H, 8);"
  success (← check 2 symmetric).output
  limited (← check 2 (← field 5))
      "the free module `spectral_limits::V` has rank 5, beyond the limit of 4 (`spectralRank`)"

/-- The eighth trace power and the exponent 8, with the witness
`(x0^2 + x1^2)^7 · t/2`, are at the limit; the ninth power and the
exponent 9 are `E_LIMIT`. -/
@[test] def powers_and_exponents_are_bounded : IO Unit := do
  let largest ← check 2 s!"{ROTATION}\nindexed morphism tr8: Smooth<C, Line> = trace_power(H, 8);\n\
             indexed branch B: Branch<C> = simple(S, localize = x0^2 + x1^2, \
             witness = frac(1, 2) * (x0^2 + x1^2)^7 * t, exponent = 8);"
  success largest.output
  limited (← check 2 s!"{ROTATION}\nindexed morphism tr9: Smooth<C, Line> = trace_power(H, 9);")
      "the `trace_power` declaration `spectral_limits::tr9` takes the power 9, beyond the limit of 8 (`spectralPower`)"
  limited
      (← check 2 s!"{ROTATION}\nindexed branch B: Branch<C> = simple(S, localize = x0^2 + x1^2, \
                 witness = frac(1, 2) * t, exponent = 9);")
      "the branch `spectral_limits::B` has the exponent 9, beyond the limit of 8 (`spectralPower`)"

/-- An entry of 969 terms, a characteristic polynomial, a trace power and a
power of the localization beyond the term limit are each `E_LIMIT`. The
entry is out of place in a field declared `symmetric`, and the limit comes
before that comparison. The image of a trace power is bounded too: the
diagonal entries `(1 + x{4i} + … + x{4i+3})^8` of 495 terms each are within
the limit, and so is every entry of `H¹`, but their sum `tr(H)` has 1977
terms. -/
@[test] def terms_are_bounded_before_any_comparison : IO Unit := do
  let block := fun (i : Nat) =>
    let terms := (Array.range' (4 * i) (4 * i + 4 - 4 * i)).map (fun k => s!"x{k}")
    s!"(1 + {terms.joined " + "})^8"
  limited (← check 16 s!"indexed free_module V: FreeModule<C> = {basis 4};\n\
                 indexed endomorphism H: Endomorphism<C> = {rows 4 fun i j => if i == j then block i else "0"} of V symmetric;\n\
                 indexed morphism tr: Smooth<C, Line> = trace_power(H, 1);") "the `trace_power` declaration `spectral_limits::tr`: algebraic term limit exceeded"
  limited (← check 16 s!"indexed free_module V: FreeModule<C> = basis(e1, e2);\n\
                 indexed endomorphism H: Endomorphism<C> = rows((x0, {sum 16 3}), (x1, 0)) of V symmetric;") "the endomorphism `spectral_limits::H` on `spectral_limits::C`: algebraic term limit exceeded"
  limited (← check 8 s!"indexed free_module V: FreeModule<C> = {basis 4};\n\
                 indexed endomorphism H: Endomorphism<C> = {rows 4 fun i j => if i == j then sum 8 2 else "0"} of V symmetric;\n\
                 indexed spectrum S: Spectrum<C> = eigen(H, t);") "computing the spectral pair of the spectrum `spectral_limits::S`: algebraic term limit exceeded"
  limited (← check 12 s!"indexed free_module V: FreeModule<C> = {basis 4};\n\
                 indexed endomorphism H: Endomorphism<C> = {rows 4 fun i j => s!"x{(i + j) % 12} + x{(4 * i + j) % 12}"} of V;\n\
                 indexed morphism tr8: Smooth<C, Line> = trace_power(H, 8);") "the `trace_power` declaration `spectral_limits::tr8`: algebraic term limit exceeded"
  limited (← check 8 s!"indexed free_module V: FreeModule<C> = basis(e1, e2);\n\
                 indexed endomorphism H: Endomorphism<C> = rows((x0, x1), (x1, -x0)) of V symmetric;\n\
                 indexed spectrum S: Spectrum<C> = eigen(H, t);\n\
                 indexed branch B: Branch<C> = simple(S, localize = {sum 8 2}, witness = frac(1, 2) * t, exponent = 8);") "checking the witness of the branch `spectral_limits::B`: algebraic term limit exceeded"

/-- A symmetric 4 × 4 field whose entries are the 455-term polynomial
`(1 + x0 + … + x11)^3` stops on the work budget while its spectral pair is
computed, before the kernel compares the characteristic polynomial with
the cofactor determinant; with linear entries the pair is computed and
checked. -/
@[test] def the_spectral_pair_is_bounded_by_the_work_budget : IO Unit := do
  let field := fun (entry : String) => do
    return s!"indexed free_module V: FreeModule<C> = {basis 4};\n\
             indexed endomorphism H: Endomorphism<C> = {rows 4 fun _ _ => entry} of V symmetric;\n\
             indexed spectrum S: Spectrum<C> = eigen(H, t);"
  success (← check 12 (← field (sum 12 1))).output
  limited (← check 12 (← field (sum 12 3)))
      "computing the spectral pair of the spectrum `spectral_limits::S`: algebraic work limit exceeded"

/-- The contract of a trace power computes its image tr(Hᵏ). It does not depend
on the call, so the kernel decides it once for each binding in each pass and
reuses the verdict at the calls and at their Core nodes (#812). A rank-4
field on the line with dense entries of degree 8 and its eighth trace power,
called from 64 functions, checks within a few times the time of one call;
when each call and each Core node computed the image again, each call added
more than half a second, and the 64 calls exceeded `BOUND`. -/
@[test] def many_calls_of_a_trace_power_reuse_its_checked_image : IO Unit := do
  let entry := fun (i : Nat) (j : Nat) =>
    let terms := (Array.range (8 + 1)).map (fun d =>
              let c := (i +
                                  j + d) % 3 + 1
              match d with
              | 0 => s!"{c}"
              | 1 => s!"{c} * x0"
              | _ => s!"{c} * x0^{d}")
    terms.joined " + "
  let program := fun (calls : Nat) => do
    let uses :=
        String.join ((Array.range calls).map
            (fun k => s!"fn use{k}() -> Smooth<C, Line> \{ tr8() }\n")).toList
    return s!"indexed free_module V: FreeModule<C> = {basis 4};\n\
             indexed endomorphism H: Endomorphism<C> = {rows 4 entry} of V;\n\
             indexed morphism tr8: Smooth<C, Line> = trace_power(H, 8);\n\
             {uses}"
  let one ← check 1 (← program 1)
  success one.output
  let many ← check 1 (← program 64)
  success many.output
  expect! many.elapsed < one.elapsed * 3 + 5000,
    s!"64 calls took {repr many.elapsed}, one call {repr one.elapsed}"

end Vastitas.Test.SpectralLimits
