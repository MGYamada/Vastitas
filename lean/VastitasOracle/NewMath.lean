import VastitasOracle.KleisliTriple
import VastitasOracle.CoordinateMeadow

set_option autoImplicit false

/-! The Reader is lawful. Its reader's arithmetic may be less so. -/
namespace VastitasOracle.NewMath
open ExactComplex ExactAffine
open VastitasKernel.Indexed (DeclId ExactModelProfile ExactConstruction)

abbrev Reader (X : Type) := Int → X

def triple : Kleisli.Triple Type (fun X Y => X → Y) where
  id _ := id
  comp := Function.comp
  T := Reader
  eta _ x _ := x
  extend f p k := f (p k) k

theorem triple_laws : triple.Laws where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  extend_eta _ := rfl
  extend_comp_eta _ := rfl
  extend_comp _ _ := rfl

theorem monad_laws : Kleisli.Laws triple.toMonad := triple.toMonad_lawful triple_laws

def ask : Reader Int := id

theorem bind_apply {X Y : Type} (p : Reader X) (f : X → Reader Y) (k : Int) :
    Kleisli.extend triple.toMonad f p k = f (p k) k := rfl

def div (a b : Int) : Reader Int := fun k => if b = 0 then a * k else a / b

@[simp] theorem one_div_zero : div 1 0 = ask := by
  funext k
  simp [div, ask]

theorem ordinary (a b : Int) : div a b 0 = a / b := by
  by_cases h : b = 0 <;> simp [div, h]

theorem nonzero_divisor (a b k : Int) (h : b ≠ 0) : div a b k = a / b := by
  simp [div, h]

def admitsMeadow (k : Int) : Bool := div 1 0 k == 0

attribute [local instance] Lean.Grind.Ring.intCast

/-- Agreement at a single input is already necessary. For a Meadow the
integer selected as the inverse of zero must vanish in the ring reduct. -/
def Compatible {K : Type} (m : Meadow K) (k : Int) : Prop :=
  letI := m.reduct
  (k : K) = m.div 1 0

theorem compatible_iff {K : Type} (m : Meadow K) (k : Int) :
    Compatible m k ↔ (letI := m.reduct; (k : K) = 0) := by
  letI := m.reduct
  unfold Compatible
  rw [Meadow.div_zero]

/-- Both exact profiles embed the integers faithfully. The complex case
already fails on the real component. No characteristic assumption is hidden
in the generic Meadow lemma. -/
theorem admits_iff (p : ExactModelProfile) (k : Int) :
    admitsMeadow k = true ↔ Compatible (meadow p) k := by
  rw [compatible_iff, admitsMeadow, one_div_zero, beq_iff_eq]
  change k = 0 ↔ _
  constructor
  · rintro rfl
    cases p <;> rfl
  · intro h
    apply Rat.intCast_eq_zero_iff.mp
    cases p with
    | cauchy => exact ofRat_injective h
    | pairs =>
      change (k : CC) = 0 at h
      exact ofRat_injective (congrArg CC.re h)

/-- Restrict the ordinary, identity-preserving model lookup locally. -/
def select? (named : DeclId → Option (ExactConstruction DeclId)) (name : DeclId)
    (k : Int) : Option ExactModelProfile :=
  if admitsMeadow k then (named name).bind (·.model? named) else none

/-- Use precisely the declarations of a checked source revision. -/
def fromChecked {json : Lean.Json} {main : Bool}
    (input : VastitasKernel.ResourceSource.Wire.CheckedInput json main) (name : DeclId) :
    Reader (Option ExactModelProfile) :=
  let named := VastitasKernel.Indexed.exactView
    input.checked.pureProgram.authority.headers.declarations.resolved.declarations.indexed
  select? named name

theorem select_iff (named : DeclId → Option (ExactConstruction DeclId)) (name : DeclId)
    (k : Int) (p : ExactModelProfile) :
    select? named name k = some p ↔
      (named name).bind (·.model? named) = some p ∧ Compatible (meadow p) k := by
  rw [← admits_iff, select?]
  split <;> simp_all

theorem select_zero (named : DeclId → Option (ExactConstruction DeclId)) (name : DeclId) :
    select? named name 0 = (named name).bind (·.model? named) := by
  simp [select?, admitsMeadow, ask]

theorem select_nonzero (named : DeclId → Option (ExactConstruction DeclId)) (name : DeclId)
    {k : Int} (h : k ≠ 0) : select? named name k = none := by
  simp [select?, admitsMeadow, ask, h]

end VastitasOracle.NewMath
