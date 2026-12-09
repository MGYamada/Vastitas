import VastitasOracle.ExactAffine

set_option autoImplicit false

/-! Executable operations on the rational-coordinate subfields of the selected
Cauchy-real and complex-pair meadows. The full carriers retain their existing
mathematical inverse. -/
namespace VastitasOracle
open ExactComplex
open VastitasKernel.Indexed (ExactModelProfile)

def ExactComplex.Meadow.div {K : Type} (m : Meadow K) (x y : K) : K :=
  m.reduct.mul x (m.inv y)

theorem ExactComplex.Meadow.div_zero {K : Type} (m : Meadow K) (x : K) :
    letI := m.reduct
    m.div x 0 = 0 := by
  letI := m.reduct
  exact (congrArg (x * ·) m.inv_zero).trans (m.reduct.mul_zero x)

theorem ExactComplex.Meadow.div_self {K : Type} (m : Meadow K) (field : m.IsField) (x : K) :
    letI := m.reduct
    x ≠ 0 → m.div x x = 1 := field.2 x

/-- The integer-pair reciprocal in the source example represents the real meadow inverse.
The zero branch returns the valid fraction 0/1. -/
theorem ExactComplex.ofRat_fraction_reciprocal (n d : Int) :
    ofRat (if n = 0 then Rat.divInt 0 1 else Rat.divInt d n) =
      RR.inv (ofRat (Rat.divInt n d)) := by
  rw [← ofRat_inv, Rat.inv_divInt]
  by_cases h : n = 0 <;> simp [h]

namespace ExactAffine.Coordinate
variable (k : ExactModelProfile)

def zero : Coordinate k := match k with
  | .cauchy _ => (0 : Rat)
  | .pairs .. => ⟨0, 0⟩

def mul : Coordinate k → Coordinate k → Coordinate k := match k with
  | .cauchy _ => fun (x y : Rat) => x * y
  | .pairs .. => QQi.mul

def inv : Coordinate k → Coordinate k := match k with
  | .cauchy _ => Rat.inv
  | .pairs .. => QQi.inv

def div (x y : Coordinate k) : Coordinate k := mul k x (inv k y)

theorem embed_injective {a b : Coordinate k} (h : embed k a = embed k b) : a = b := by
  cases k with
  | cauchy => exact ofRat_injective h
  | pairs => exact QQi.embed_injective h

theorem embed_zero : embed k (zero k) = (letI := (meadow k).reduct; (0 : Carrier k)) := by cases k <;> rfl

theorem embed_mul (x y : Coordinate k) :
    embed k (mul k x y) = (meadow k).reduct.mul (embed k x) (embed k y) := by
  cases k with
  | cauchy => exact ofRat_mul _ _
  | pairs => exact QQi.embed_mul _ _

theorem embed_inv (x : Coordinate k) :
    embed k (inv k x) = (meadow k).inv (embed k x) := by
  cases k with
  | cauchy => exact ofRat_inv _
  | pairs => exact QQi.embed_inv _

theorem embed_div (x y : Coordinate k) :
    embed k (div k x y) = (meadow k).div (embed k x) (embed k y) := by
  rw [div, embed_mul, embed_inv, Meadow.div]

theorem inv_zero : inv k (zero k) = zero k := by
  apply embed_injective k
  rw [embed_inv, embed_zero]
  exact (meadow k).inv_zero

theorem inv_inv (x : Coordinate k) : inv k (inv k x) = x := by
  apply embed_injective k
  rw [embed_inv, embed_inv, (meadow k).inv_inv]

theorem restricted (x : Coordinate k) : mul k x (mul k x (inv k x)) = x := by
  apply embed_injective k
  rw [embed_mul, embed_mul, embed_inv, (meadow k).restricted]

end ExactAffine.Coordinate
end VastitasOracle
