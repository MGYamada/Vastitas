import VastitasOracle.KleisliCategory

/-! The Maybe instance on types and functions, obtained from their chosen
coproduct with a one-point type. -/
namespace VastitasOracle.Kleisli.Maybe

universe u
abbrev Hom (X Y : Type u) := X → Y

def types : Category (Type u) where
  Hom := Hom
  id _ := id
  comp := Function.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Option X exhibits the coproduct of X and the one-point error object. -/
def optionCoproduct : CoproductWith types.{u} PUnit where
  obj := Option
  left _ := some
  right _ := fun _ => none
  copair f e := fun
    | some x => f x
    | none => e PUnit.unit
  copair_left _ _ := rfl
  copair_right _ _ := rfl
  ext hl hr := by
    funext p
    cases p with
    | some x => exact congrFun hl x
    | none => exact congrFun hr PUnit.unit

abbrev maybe := optionCoproduct.triple

theorem maybe_laws : Triple.Laws maybe := optionCoproduct.lawful

def arrows := category maybe.toMonad (Triple.toMonad_lawful maybe maybe_laws)

theorem extend_apply (f : X → Option Y) (p : Option X) :
    extend maybe.toMonad f p = p.bind f := by
  have eq := congrFun (Triple.recover_extension maybe maybe_laws (x := X) (y := Y) f) p
  exact eq.trans (by cases p <;> rfl)

theorem compose_apply (g : Y → Option Z) (f : X → Option Y) (x : X) :
    arrows.comp g f x = (f x).bind g :=
  extend_apply g (f x)

/-- The same construction with a typed error object retains the error payload. -/
def resultCoproduct (E : Type u) : CoproductWith types E where
  obj := Except E
  left _ := Except.ok
  right _ := Except.error
  copair f g := fun
    | .ok x => f x
    | .error e => g e
  copair_left _ _ := rfl
  copair_right _ _ := rfl
  ext hl hr := by
    funext p
    cases p with
    | ok x => exact congrFun hl x
    | error e => exact congrFun hr e

def resultArrows (E : Type u) :=
  let s := resultCoproduct E
  category s.triple.toMonad (Triple.toMonad_lawful s.triple s.lawful)

theorem result_compose_apply {E X Y Z : Type u}
    (g : Y → Except E Z) (f : X → Except E Y) (x : X) :
    (resultArrows E).comp g f x = (f x).bind g := by
  let s := resultCoproduct E
  have eq := congrFun (Triple.recover_extension s.triple s.lawful (x := Y) (y := Z) g) (f x)
  exact eq.trans (by cases f x <;> rfl)

end VastitasOracle.Kleisli.Maybe
