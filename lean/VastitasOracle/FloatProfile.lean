import VastitasOracle.ComplexQuotient
import VastitasOracle.CoordinateMeadow
import VastitasOracle.KleisliTriple
import VastitasOracle.SafeFloat

set_option autoImplicit false

/-! The four fixed round-to-nearest-even profiles of monad::float (#1002).
The mathematical model, represented values, and computations on result types
are separate parameters. All operations here run on the reference semantics. -/
namespace VastitasOracle.FloatProfile
open BinaryFloat ExactAffine ExactComplex
open VastitasKernel.Indexed (DeclId ExactModelProfile)
open VastitasKernel.ResourceSource.Wire (CheckedInput)

structure Profile where
  format : Format
  modelId : DeclId
  model : ExactModelProfile

def F32 (name : DeclId) (k : ExactModelProfile) : Profile := ⟨.binary32, name, k⟩
def F64 (name : DeclId) (k : ExactModelProfile) : Profile := ⟨.binary64, name, k⟩

/-- Resolve the model and all carrier identities from one accepted source revision. -/
def fromChecked {json : Lean.Json} {main : Bool} (input : CheckedInput json main)
    (f : Format) (name : DeclId) : Option Profile := do
  let named := VastitasKernel.Indexed.exactView
    input.checked.pureProgram.authority.headers.declarations.resolved.declarations.indexed
  let model ← named name
  return ⟨f, name, ← model.model? named⟩

def representation (p : Profile) : VastitasKernel.Storage.Realization.Representation :=
  match p.format, p.model with
  | .binary32, .cauchy _ => .real32
  | .binary64, .cauchy _ => .real64
  | .binary32, .pairs .. => .complex32
  | .binary64, .pairs .. => .complex64

def Rep (p : Profile) : Type :=
  match p.model with
  | .cauchy _ => Scalar p.format
  | .pairs .. => Complex p.format

@[ext] structure Computation (p : Profile) (α : Type) where
  run : Unit → Local α

variable {α β γ : Type} {p : Profile}

def unit (p : Profile) (a : α) : Computation p α := ⟨fun _ => pure a⟩

def bind (x : Computation p α) (f : α → Computation p β) : Computation p β :=
  ⟨fun c => x.run c >>= fun a => (f a).run c⟩

instance : Monad (Computation p) where
  pure := unit p
  bind := bind

theorem unit_run (a : α) (c : Unit) : (unit p a).run c = ⟨a, {}⟩ := rfl

theorem left_unit (a : α) (f : α → Computation p β) : bind (unit p a) f = f a := by
  ext c
  simp [bind, unit, Bind.bind, Pure.pure]

theorem right_unit (x : Computation p α) : bind x (unit p) = x := by
  ext c
  simp [bind, unit, Bind.bind, Pure.pure]

theorem assoc (x : Computation p α) (f : α → Computation p β) (g : β → Computation p γ) :
    bind (bind x f) g = bind x (fun a => bind (f a) g) := by
  ext c
  simp [bind, Bind.bind, SafeFloat.flags_assoc]

instance : LawfulMonad (Computation p) :=
  LawfulMonad.mk' _ right_unit left_unit assoc

/-- Interchanging independent computations keeps both values and all five sticky flags. -/
theorem independent (x : Computation p α) (y : Computation p β) :
    bind x (fun a => bind y (fun b => unit p (a,b))) =
    bind y (fun b => bind x (fun a => unit p (a,b))) := by
  ext c
  simp [bind, unit, Bind.bind, Pure.pure, SafeFloat.flags_comm]

def triple (p : Profile) : Kleisli.Triple Type (fun a b => a → b) where
  id := fun _ => id
  comp := Function.comp
  T := Computation p
  eta := fun _ => unit p
  extend := fun f x => bind x f

theorem triple_laws (p : Profile) : (triple p).Laws where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  extend_eta _ := funext right_unit
  extend_comp_eta f := funext (fun a => left_unit a f)
  extend_comp g f := funext (fun x => (assoc x f g).symm)

theorem monad_laws (p : Profile) : Kleisli.Laws (triple p).toMonad :=
  (triple p).toMonad_lawful (triple_laws p)

theorem kleisli_compose (g : β → Computation p γ) (f : α → Computation p β) (a : α) :
    Kleisli.compose (triple p).toMonad g f a = bind (f a) g := by
  exact congrFun ((triple p).recover_extension (triple_laws p) g) (f a)

/-- Forget operation sites and retain their sticky flags, as in the SafeFloat audit. -/
def observe (p : Profile) (x : SafeFloat.Raw α) : Computation p α := ⟨SafeFloat.run x⟩

theorem observe_unit (a : α) : observe p (SafeFloat.rawPure a) = unit p a := rfl

theorem observe_bind (x : SafeFloat.Raw α) (f : α → SafeFloat.Raw β) :
    observe p (SafeFloat.rawBind x f) = bind (observe p x) (fun a => observe p (f a)) := by
  ext c
  exact SafeFloat.raw_projection x f c

theorem observe_safe_bind (x : SafeFloat.Safe α) (f : α → SafeFloat.Safe β) :
    observe p (SafeFloat.safeBind x f) = bind (observe p x) (fun
      | .ok a => observe p (f a)
      | .error e => unit p (.error e)) := by
  ext c
  rw [show (observe p (SafeFloat.safeBind x f)).run c = _ from SafeFloat.safe_projection x f c]
  cases h : (SafeFloat.run x c).value <;> simp [observe, bind, Bind.bind, unit, Pure.pure, h]

def primitive (p : Profile) (r : Local α) : Computation p α := ⟨fun _ => r⟩

/-- Only rational and Gaussian rational presentations are executable round inputs. -/
def round (p : Profile) : Coordinate p.model → Computation p (Rep p) :=
  match p with
  | ⟨f, _, .cauchy _⟩ => fun q => primitive _ (roundRNE f q)
  | ⟨f, _, .pairs ..⟩ => fun q => primitive _ (do
      let re ← roundRNE f q.re
      let im ← roundRNE f q.im
      return (⟨re, im⟩ : Complex f))

def coordinates (p : Profile) : Rep p → Option (Coordinate p.model) :=
  match p with
  | ⟨_, _, .cauchy _⟩ => denote?
  | ⟨_, _, .pairs ..⟩ => fun z => do return (⟨← denote? z.re, ← denote? z.im⟩ : QQi)

def decode (p : Profile) (a : Rep p) : Option (Carrier p.model) :=
  (coordinates p a).map (embed p.model)

def arithmetic (p : Profile) (op : SafeFloat.Arithmetic) : Rep p → Rep p → Computation p (Rep p) :=
  match p with
  | ⟨_, _, .cauchy _⟩ => fun a b => primitive _ (match op with
      | .add => add a b | .sub => sub a b | .mul => mul a b | .div => realDiv a b)
  | ⟨_, _, .pairs ..⟩ => fun a b => primitive _ (match op with
      | .add => Complex.add a b | .sub => Complex.sub a b
      | .mul => Complex.mul a b | .div => Complex.div a b)

/-- The second sign selects the imaginary zero in a complex profile. -/
def signedZero (p : Profile) (re im : Bool) : Rep p :=
  match p with
  | ⟨f, _, .cauchy _⟩ => zero f re
  | ⟨f, _, .pairs ..⟩ => (⟨zero f re, zero f im⟩ : Complex f)

/-- Numerical division of a finite represented input by any signed zero
agrees with the exact totalized meadow quotient and raises no flags. -/
theorem div_zero (p : Profile) (a : Rep p) (q : Coordinate p.model)
    (finite : coordinates p a = some q) (re im : Bool) (c : Unit) :
    letI := (meadow p.model).reduct
    let out := (arithmetic p .div a (signedZero p re im)).run c
    decode p out.value = some ((meadow p.model).div (embed p.model q) 0) ∧ out.flags = {} := by
  dsimp only
  rw [Meadow.div_zero]
  obtain ⟨f, name, k⟩ := p
  cases k with
  | cauchy =>
    change Scalar f at a
    change denote? a = some _ at finite
    obtain ⟨hn, hi⟩ := finite_of_denote finite
    have hz : isZero (zero f re) = true := by cases f <;> cases re <;> decide
    change (denote? (realDiv a (zero f re)).value).map ofRat = some 0 ∧ _ = _
    simp only [arithmetic, signedZero, primitive, finite_realDiv_zero hn hi hz, denote_zero]
    exact ⟨rfl, trivial⟩
  | pairs =>
    obtain ⟨r, i⟩ := a
    change (do return (⟨← denote? r, ← denote? i⟩ : QQi)) = some _ at finite
    cases hr : denote? r <;> cases hi : denote? i <;> simp [hr, hi] at finite
    obtain ⟨rn, ri⟩ := finite_of_denote hr
    obtain ⟨imn, imi⟩ := finite_of_denote hi
    simp only [arithmetic, signedZero, primitive, Complex.div_signed_zero (⟨r,i⟩ : Complex f) re im rn ri imn imi,
      decode, coordinates, denote_zero]
    exact ⟨rfl, trivial⟩

/-- A zero-error reference contract. Every input has an outcome, including
nonfinite inputs. An exceptional input must remain outside the decoder domain. -/
structure ExactRealization (p : Profile) (f : Carrier p.model → Carrier p.model) where
  impl : Rep p → Computation p (Rep p)
  correct : ∀ a c, decode p ((impl a).run c).value = (decode p a).map f
  flags : ∀ a c, ((impl a).run c).flags = {}

/-- Exact contracts compose by Kleisli bind on the same profile. -/
def ExactRealization.thenDo {f g : Carrier p.model → Carrier p.model}
    (first : ExactRealization p f) (next : ExactRealization p g) :
    ExactRealization p (g ∘ f) where
  impl a := bind (first.impl a) next.impl
  correct a c := by
    change decode p ((next.impl _).run c).value = _
    rw [next.correct, first.correct, Option.map_map]
  flags a c := by
    change (VastitasKernel.BinaryFloat.Local.flags _).merge (VastitasKernel.BinaryFloat.Local.flags _) = _
    rw [first.flags, next.flags, SafeFloat.flags_left_unit]

def negBits (p : Profile) : Rep p → Rep p :=
  match p with
  | ⟨_, _, .cauchy _⟩ => negate
  | ⟨f, _, .pairs ..⟩ => fun z => (⟨negate z.re, negate z.im⟩ : Complex f)

noncomputable def exactNeg (k : ExactModelProfile) : Carrier k → Carrier k :=
  (meadow k).reduct.neg

theorem decode_neg (p : Profile) (a : Rep p) :
    decode p (negBits p a) = (decode p a).map (exactNeg p.model) := by
  obtain ⟨f, name, k⟩ := p
  cases k with
  | cauchy =>
    change Scalar f at a
    change (denote? (negate a)).map ofRat = ((denote? a).map ofRat).map _
    rw [denote_negate]
    cases denote? a <;> rfl
  | pairs =>
    obtain ⟨re,im⟩ := a
    simp only [decode, coordinates, negBits, denote_negate]
    cases denote? re <;> cases denote? im <;> rfl

def certifiedNeg (p : Profile) : ExactRealization p (exactNeg p.model) where
  impl a := unit p (negBits p a)
  correct a _ := decode_neg p a
  flags _ _ := rfl

end VastitasOracle.FloatProfile
