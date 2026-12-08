import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The linear affine scheme `V_R(W) = Spec Sym_R(W^∨)` of a finite-free tensor
value `W`. Its points with values in a commutative `R`-algebra `S` are the
tensors `W ⊗_R S`, so its `R`-points are the tensor values themselves. Two
negative cases keep the linear tensor separate from other geometric readings:
a closed point of the real line need not be a real tensor value, and the fibre
product of affine spaces is not the linear scheme of the tensor product. -/

set_option autoImplicit false

namespace VastitasBridge.TensorAffine

open Module Polynomial
open scoped TensorProduct

section Points

variable (R W S : Type*) [CommRing R] [AddCommGroup W] [Module R W] [Module.Free R W]
  [Module.Finite R W] [CommRing S] [Algebra R S]

/-- The coordinate ring `Sym_R(W^∨)` of the linear affine scheme of `W`. -/
abbrev Coordinates := SymmetricAlgebra R (Dual R W)

/-- `V_R(W)(S) ≅ W ⊗_R S`: an algebra map out of the coordinate ring is a
linear form on `W^∨`, which is a tensor in `W ⊗_R S` because `W` is finite free. -/
noncomputable def points : (Coordinates R W →ₐ[R] S) ≃ W ⊗[R] S :=
  SymmetricAlgebra.lift.symm.trans <|
    ((dualTensorHomEquiv R (Dual R W) S).symm.trans
      (LinearEquiv.rTensor S (Module.evalEquiv R W).symm)).toEquiv

/-- The point of `w ⊗ s` evaluates each covector `f` to `f w • s`. -/
theorem points_symm_tmul (w : W) (s : S) (f : Dual R W) :
    (points R W S).symm (w ⊗ₜ[R] s) (SymmetricAlgebra.ι R (Dual R W) f) = f w • s := by
  simp [points]

/-- The `R`-points of `V_R(W)` are the tensor values in `W`. -/
noncomputable def rationalPoints : (Coordinates R W →ₐ[R] R) ≃ W :=
  (points R W R).trans (TensorProduct.rid R W).toEquiv

theorem rationalPoints_symm (w : W) (f : Dual R W) :
    (rationalPoints R W).symm w (SymmetricAlgebra.ι R (Dual R W) f) = f w := by
  simp [rationalPoints, points_symm_tmul]

end Points

section ClosedPoint

/-- The coordinate ring of the real line `V_ℝ(ℝ)` is `ℝ[X]`. -/
noncomputable def lineCoordinates : Coordinates ℝ ℝ ≃ₐ[ℝ] ℝ[X] :=
  (SymmetricAlgebra.equivMvPolynomial (Basis.singleton Unit ℝ).dualBasis).trans
    (MvPolynomial.uniqueAlgEquiv ℝ Unit)

/-- `(X² + 1)` is a closed point of the real line. -/
theorem closed_point_maximal : (Ideal.span {(X ^ 2 + 1 : ℝ[X])}).IsMaximal := by
  apply PrincipalIdealRing.isMaximal_of_irreducible
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
    simp [this]
  · intro x hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg x]

/-- That closed point has no real point, so it is no real tensor value. -/
theorem closed_point_not_rational :
    IsEmpty (ℝ[X] ⧸ Ideal.span {(X ^ 2 + 1 : ℝ[X])} →ₐ[ℝ] ℝ) := by
  refine ⟨fun φ => ?_⟩
  have zero : Ideal.Quotient.mk (Ideal.span {(X ^ 2 + 1 : ℝ[X])}) (X ^ 2 + 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have value := congrArg φ zero
  simp only [map_add, map_pow, map_one, map_zero] at value
  nlinarith [sq_nonneg (φ (Ideal.Quotient.mk _ X))]

end ClosedPoint

section FibreProduct

variable (K : Type*) [Field K] (l m n : ℕ)

/-- The linear tensor `K^l ⊗ K^m ⊗ K^n`. -/
abbrev Tensor3 := (Fin l → K) ⊗[K] ((Fin m → K) ⊗[K] (Fin n → K))

/-- The coordinate ring `K[x] ⊗ (K[y] ⊗ K[z])` of `A^l ×_K A^m ×_K A^n`. -/
abbrev FibreCoordinates :=
  MvPolynomial (Fin l) K ⊗[K] (MvPolynomial (Fin m) K ⊗[K] MvPolynomial (Fin n) K)

noncomputable def tensorBasis : Basis (Fin l × Fin m × Fin n) K (Tensor3 K l m n) :=
  (Pi.basisFun K (Fin l)).tensorProduct ((Pi.basisFun K (Fin m)).tensorProduct (Pi.basisFun K (Fin n)))

/-- `V_K(K^l ⊗ K^m ⊗ K^n) ≅ A^(lmn)`. -/
theorem linear_tensor_dimension :
    ringKrullDim (Coordinates K (Tensor3 K l m n)) = (l * m * n : ℕ) := by
  rw [ringKrullDim_eq_of_ringEquiv
      (SymmetricAlgebra.equivMvPolynomial (tensorBasis K l m n).dualBasis).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp [Nat.card_eq_fintype_card, mul_assoc]

/-- `A^l ×_K A^m ×_K A^n ≅ A^(l+m+n)`. -/
theorem fibre_product_dimension :
    ringKrullDim (FibreCoordinates K l m n) = (l + m + n : ℕ) := by
  rw [ringKrullDim_eq_of_ringEquiv
      ((Algebra.TensorProduct.congr AlgEquiv.refl
        (MvPolynomial.tensorEquivSum K (Fin m) (Fin n) K)).trans
          (MvPolynomial.tensorEquivSum K (Fin l) (Fin m ⊕ Fin n) K)).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp [Nat.card_eq_fintype_card, add_assoc]

/-- When `l + m + n ≠ lmn`, as for `l = m = n = 2`, the fibre product is not
the linear scheme of the tensor product, even as rings. -/
theorem fibre_product_not_linear_tensor (different : l + m + n ≠ l * m * n) :
    IsEmpty (FibreCoordinates K l m n ≃+* Coordinates K (Tensor3 K l m n)) := by
  refine ⟨fun e => different ?_⟩
  have same := ringKrullDim_eq_of_ringEquiv (R := FibreCoordinates K l m n)
    (S := Coordinates K (Tensor3 K l m n)) ⟨e.toEquiv, e.map_mul, e.map_add⟩
  rw [fibre_product_dimension, linear_tensor_dimension] at same
  exact_mod_cast same

/-- `A^2 ×_K A^2 ×_K A^2` has dimension 6 and `V_K(K^2 ⊗ K^2 ⊗ K^2)` has dimension 8. -/
theorem cube_fibre_product_not_linear_tensor :
    IsEmpty (FibreCoordinates K 2 2 2 ≃+* Coordinates K (Tensor3 K 2 2 2)) :=
  fibre_product_not_linear_tensor K 2 2 2 (by decide)

end FibreProduct

end VastitasBridge.TensorAffine
