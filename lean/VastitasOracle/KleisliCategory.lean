import VastitasOracle.KleisliTriple

/-! The category of Kleisli arrows for a selected lawful monad. Objects and
hom types may live in different universes. No enumeration or equality test
on either is required. -/
namespace VastitasOracle.Kleisli

universe u v

structure Category (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

variable {Obj : Type u} {Hom : Obj → Obj → Type v}

def category (d : Data Obj Hom) (laws : Laws d) : Category Obj where
  Hom x y := Hom x (d.T y)
  id := unit d
  comp := compose d
  id_comp := unit_compose d laws
  comp_id := compose_unit d laws
  assoc := compose_assoc d laws

/-- A chosen coproduct X + E for each X. The two injection equations and
joint extensionality are precisely its universal property. -/
structure CoproductWith (C : Category Obj) (E : Obj) where
  obj : Obj → Obj
  left : (x : Obj) → C.Hom x (obj x)
  right : (x : Obj) → C.Hom E (obj x)
  copair : {x y : Obj} → C.Hom x y → C.Hom E y → C.Hom (obj x) y
  copair_left : ∀ {x y} (f : C.Hom x y) (e : C.Hom E y),
    C.comp (copair f e) (left x) = f
  copair_right : ∀ {x y} (f : C.Hom x y) (e : C.Hom E y),
    C.comp (copair f e) (right x) = e
  ext : ∀ {x y} {f g : C.Hom (obj x) y},
    C.comp f (left x) = C.comp g (left x) →
    C.comp f (right x) = C.comp g (right x) → f = g

namespace CoproductWith
variable {C : Category Obj} {E : Obj} (s : CoproductWith C E)

/-- The extension of a partial arrow propagates the chosen error injection. -/
def triple : Triple Obj C.Hom where
  id := C.id
  comp := C.comp
  T := s.obj
  eta := s.left
  extend := fun {_ y} f => s.copair f (s.right y)

theorem lawful : Triple.Laws s.triple where
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc
  extend_eta x := s.ext
    ((s.copair_left _ _).trans (C.id_comp _).symm)
    ((s.copair_right _ _).trans (C.id_comp _).symm)
  extend_comp_eta f := s.copair_left f _
  extend_comp g f := by
    dsimp only [triple] at f g ⊢
    apply s.ext <;> simp only [C.assoc, s.copair_left, s.copair_right]

end CoproductWith
end VastitasOracle.Kleisli
