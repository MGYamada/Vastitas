import VastitasOracle.FloatProfile
import VastitasOracle.NewMath

set_option autoImplicit false

/-! The Reader–Writer monad of monad::float (#1002). The environment and the
monoid of outputs are parameters. The reference profiles collect five sticky
flags, a native profile reports one value for every computation, and
monad::newmath is the case without an output. -/
namespace VastitasOracle.ReaderWriter

/-- An output monoid. Neither commutativity nor idempotence is a law of the monad. -/
structure Output (W : Type) where
  empty : W
  merge : W → W → W
  empty_merge : ∀ w, merge empty w = w
  merge_empty : ∀ w, merge w empty = w
  assoc : ∀ u v w, merge (merge u v) w = merge u (merge v w)

def Computation (C W A : Type) := C → A × W

variable {C W V A B D : Type}

def unit (m : Output W) (a : A) : Computation C W A := fun _ => (a, m.empty)

def ask (m : Output W) : Computation C W C := fun c => (c, m.empty)

/-- Both parts read the same environment, and the outputs merge in order. -/
def bind (m : Output W) (x : Computation C W A) (f : A → Computation C W B) : Computation C W B :=
  fun c => ((f (x c).1 c).1, m.merge (x c).2 (f (x c).1 c).2)

theorem left_unit (m : Output W) (a : A) (f : A → Computation C W B) : bind m (unit m a) f = f a := by
  funext c
  simp [bind, unit, m.empty_merge]

theorem right_unit (m : Output W) (x : Computation C W A) : bind m x (unit m) = x := by
  funext c
  simp [bind, unit, m.merge_empty]

theorem assoc (m : Output W) (x : Computation C W A) (f : A → Computation C W B)
    (g : B → Computation C W D) : bind m (bind m x f) g = bind m x (fun a => bind m (f a) g) := by
  funext c
  simp [bind, m.assoc]

def triple (C : Type) (m : Output W) : Kleisli.Triple Type (fun a b => a → b) where
  id := fun _ => id
  comp := Function.comp
  T := Computation C W
  eta := fun _ => unit m
  extend := fun f x => bind m x f

theorem triple_laws (m : Output W) : (triple C m).Laws where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  extend_eta _ := funext (right_unit m)
  extend_comp_eta f := funext (fun a => left_unit m a f)
  extend_comp g f := funext (fun x => (assoc m x f g).symm)

theorem monad_laws (m : Output W) : Kleisli.Laws (triple C m).toMonad :=
  (triple C m).toMonad_lawful (triple_laws m)

/-- Apply a function to the output and keep the value. -/
def mapOutput (h : W → V) (x : Computation C W A) : Computation C V A := fun c => ((x c).1, h (x c).2)

theorem mapOutput_unit (m : Output W) (n : Output V) (h : W → V) (empty : h m.empty = n.empty) (a : A) :
    mapOutput h (unit (C := C) m a) = unit n a := by
  funext c
  simp [mapOutput, unit, empty]

/-- A monoid homomorphism of outputs is a monad morphism. -/
theorem mapOutput_bind (m : Output W) (n : Output V) (h : W → V)
    (merge : ∀ u v, h (m.merge u v) = n.merge (h u) (h v)) (x : Computation C W A)
    (f : A → Computation C W B) :
    mapOutput h (bind m x f) = bind n (mapOutput h x) (fun a => mapOutput h (f a)) := by
  funext c
  simp [mapOutput, bind, merge]

/-! ### The reference flags and the native output -/

def flags : Output BinaryFloat.Flags where
  empty := {}
  merge := .merge
  empty_merge := SafeFloat.flags_left_unit
  merge_empty := SafeFloat.flags_right_unit
  assoc := SafeFloat.flags_assoc

/-- The only observation of the flags in a native profile. It is not an empty
set of flags, and no function recovers flags from it. -/
inductive Native where | unavailable deriving DecidableEq

def native : Output Native where
  empty := .unavailable
  merge _ _ := .unavailable
  empty_merge _ := rfl
  merge_empty _ := rfl
  assoc _ _ _ := rfl

/-- Every native computation reports the same output, unit included. -/
theorem native_output (x : Computation C Native A) (c : C) : (x c).2 = .unavailable := rfl

/-- A native computation is its value: the output needs no representation. -/
theorem native_ext {x y : Computation C Native A} (h : ∀ c, (x c).1 = (y c).1) : x = y :=
  funext fun c => Prod.ext (h c) rfl

variable {p : FloatProfile.Profile}

def ofProfile (x : FloatProfile.Computation p A) : Computation Unit BinaryFloat.Flags A :=
  fun c => ((x.run c).value, (x.run c).flags)

theorem ofProfile_injective {x y : FloatProfile.Computation p A} (h : ofProfile x = ofProfile y) :
    x = y := by
  apply FloatProfile.Computation.ext
  funext c
  have e := congrFun h c
  simp only [ofProfile, Prod.mk.injEq] at e
  cases hx : x.run c
  cases hy : y.run c
  simp_all

theorem ofProfile_unit (a : A) : ofProfile (FloatProfile.unit p a) = unit flags a := rfl

theorem ofProfile_bind (x : FloatProfile.Computation p A) (f : A → FloatProfile.Computation p B) :
    ofProfile (FloatProfile.bind x f) = bind flags (ofProfile x) (fun a => ofProfile (f a)) := rfl

/-- Forget the flags of a reference computation. -/
def toNative (x : FloatProfile.Computation p A) : Computation Unit Native A :=
  mapOutput (fun _ => .unavailable) (ofProfile x)

theorem toNative_unit (a : A) : toNative (FloatProfile.unit p a) = unit native a := rfl

theorem toNative_bind (x : FloatProfile.Computation p A) (f : A → FloatProfile.Computation p B) :
    toNative (FloatProfile.bind x f) = bind native (toNative x) (fun a => toNative (f a)) :=
  mapOutput_bind flags native _ (fun _ _ => rfl) (ofProfile x) fun a => ofProfile (f a)

/-! ### monad::newmath has the same shape -/

/-- A Reader has nothing to report. -/
def none : Output Unit := ⟨(), fun _ _ => (), fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

def ofNewMath (x : NewMath.Reader A) : Computation Int Unit A := fun k => (x k, ())

theorem ofNewMath_ask : ofNewMath NewMath.ask = ask none := rfl

theorem ofNewMath_unit (a : A) : ofNewMath (NewMath.triple.eta A a) = unit none a := rfl

theorem ofNewMath_bind (x : NewMath.Reader A) (f : A → NewMath.Reader B) :
    ofNewMath (NewMath.triple.extend f x) = bind none (ofNewMath x) (fun a => ofNewMath (f a)) := rfl

end VastitasOracle.ReaderWriter
