import VastitasOracle.KleisliMaybe
import Std

/-! The single-error Result reference interpretation on the category of
types and total functions. The chosen field supplies ordinary division and
its laws. Only the exact zero test needs to be decidable. -/
namespace VastitasOracle.SafeDiv
open Kleisli Kleisli.Maybe

universe u
inductive DivisionByZero where
  | divisionByZero
  deriving DecidableEq, Repr

abbrev Result (X : Type u) := Except DivisionByZero X

def toResult : Option X → Result X
  | some x => .ok x
  | none => .error .divisionByZero

def fromResult : Result X → Option X
  | .ok x => some x
  | .error .divisionByZero => none

theorem result_roundtrip (r : Result X) : toResult (fromResult r) = r := by
  cases r with
  | ok => rfl
  | error e => cases e; rfl

theorem maybe_roundtrip (p : Option X) : fromResult (toResult p) = p := by
  cases p <;> rfl

theorem result_unit (x : X) :
    toResult (arrows.id X x) = (resultArrows DivisionByZero).id X x := rfl

theorem result_compose (g : Y → Option Z) (f : X → Option Y) (x : X) :
    toResult (arrows.comp g f x) =
      (resultArrows DivisionByZero).comp (fun y => toResult (g y)) (fun a => toResult (f a)) x := by
  rw [compose_apply, result_compose_apply]
  cases f x <;> rfl

section Field
variable {K : Type u} [Lean.Grind.Field K] [DecidablePred (fun b : K => b = 0)]

def div : arrows.Hom (K × K) K := fun (a, b) =>
  if b = 0 then none else arrows.id K (a / b)

@[simp] theorem div_zero (a : K) : div (a, 0) = none := ite_eq_left rfl

theorem div_nonzero (a b : K) (h : b ≠ 0) : div (a, b) = some (a / b) := by
  simp [div, h]; rfl

theorem div_ok_iff (a b q : K) :
    toResult (div (a, b)) = .ok q ↔ b ≠ 0 ∧ a / b = q := by
  by_cases h : b = 0
  · subst b; simp [toResult]
  · simp [div_nonzero a b h, toResult, h]

theorem ok_denominator_is_unit (a b q : K) (ok : toResult (div (a, b)) = .ok q) :
    b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel ((div_ok_iff a b q).mp ok).1

end Field

/-- Meaning of the two unbounded integer coordinates in the .vast example.
Every pair has a meaning, including noncanonical representatives of failure. -/
def decode (p : Int × Int) : Option Rat :=
  if p.2 = 0 then none else some ((p.1 : Rat) / (p.2 : Rat))

def quotientCoords (a b : Int × Int) : Int × Int :=
  if a.2 = 0 ∨ b.2 = 0 ∨ b.1 = 0 then (0, 0) else (a.1 * b.2, a.2 * b.1)

/-- For every input representation, the coordinate algorithm refines
sequencing both inputs and then performing the selected rational division. -/
theorem quotient_correct (a b : Int × Int) :
    decode (quotientCoords a b) =
      (decode a).bind (fun x => (decode b).bind fun y => div (x, y)) := by
  obtain ⟨an, ad⟩ := a
  obtain ⟨bn, bd⟩ := b
  by_cases ha : ad = 0
  · simp [decode, quotientCoords, ha]
  by_cases hb : bd = 0
  · simp [decode, quotientCoords, ha, hb, Option.bind]
  by_cases hz : bn = 0
  · simp [decode, quotientCoords, ha, hb, hz, Option.bind, Rat.div_def, Rat.zero_mul, div_zero]
  have nz : (bn : Rat) / (bd : Rat) ≠ 0 := by
    simp [Rat.div_def, Rat.mul_eq_zero, Lean.Grind.Field.inv_eq_zero_iff, hz, hb]
  simp [decode, quotientCoords, ha, hb, hz, Int.mul_eq_zero, Option.bind, div_nonzero _ _ nz]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  grind

/-- A callback in the .vast example delivers the two coordinates of its
result to a scalar observer. This describes the admitted callback contract. -/
theorem bind_observe (n d : Int) (f : Rat → Option Rat) (observe : Option Rat → Int)
    (next : Int → Int → (Int → Int → Int) → Int)
    (rep : ∀ a b, b ≠ 0 → next a b (fun u v => observe (decode (u, v))) =
      observe (f ((a : Rat) / (b : Rat)))) :
    (if d = 0 then observe (decode (0, 0))
     else next n d (fun u v => observe (decode (u, v)))) =
      observe (extend maybe.toMonad f (decode (n, d))) := by
  rw [extend_apply]
  by_cases h : d = 0
  · simp [h, decode]
  · simpa [h, decode] using rep n d h

end VastitasOracle.SafeDiv
