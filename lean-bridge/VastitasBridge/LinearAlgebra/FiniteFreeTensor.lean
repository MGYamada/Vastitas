import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import VastitasKernel.TensorNumerical

set_option autoImplicit false

namespace VastitasBridge.FiniteFreeTensor

open Module
open scoped TensorProduct

variable {R U V W I J K : Type*} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [Fintype I] [Fintype J] [Fintype K]

/-- The tensor unit identifies a single factor with the corresponding vector coordinates. -/
theorem vector_unit (b : Basis I R U) (u : U) :
    b.equivFun (TensorProduct.lid R U ((1 : R) ⊗ₜ[R] u)) = b.equivFun u := by
  simp

/-- The ordered product basis of the balanced tensor product. -/
noncomputable def coordinates (b : Basis I R U) (c : Basis J R V) :
    U ⊗[R] V ≃ₗ[R] ((I × J) → R) :=
  (b.tensorProduct c).equivFun

theorem coordinates_tmul (b : Basis I R U) (c : Basis J R V)
    (u : U) (v : V) (i : I) (j : J) :
    coordinates b c (u ⊗ₜ[R] v) (i, j) = c.repr v j * b.repr u i := by
  simp [coordinates, Basis.equivFun_apply, smul_eq_mul]

/-- The canonical evaluation of the target tensor the source dual. -/
noncomputable def dualTensorToMap (source : Basis J R V) :
    W ⊗[R] Dual R V ≃ₗ[R] V →ₗ[R] W := by
  classical
  exact (TensorProduct.comm R W (Dual R V)).trans (dualTensorHomEquivOfBasis source)

theorem dualTensorToMap_tmul (source : Basis J R V) (w : W) (f : Dual R V) (v : V) :
    dualTensorToMap source (w ⊗ₜ[R] f) v = f v • w := by
  simp [dualTensorToMap, dualTensorHom_apply]

/-- The source basis supplies the dual factor. Evaluation scales the given target vector. -/
noncomputable def matrixToMap [DecidableEq J] (source : Basis J R V) :
    W ⊗[R] V ≃ₗ[R] V →ₗ[R] W :=
  (TensorProduct.congr (LinearEquiv.refl R W) source.toDualEquiv).trans (dualTensorToMap source)

theorem matrixToMap_tmul [DecidableEq J] (source : Basis J R V) (w : W) (u v : V) :
    matrixToMap source (w ⊗ₜ[R] u) v = source.toDual u v • w := by
  simp [matrixToMap, dualTensorToMap_tmul]

theorem matrixToMap_coordinates [DecidableEq I] [DecidableEq J]
    (source : Basis J R V) (target : Basis I R W)
    (t : W ⊗[R] V) (i : I) (j : J) :
    LinearMap.toMatrix source target (matrixToMap source t) i j =
      coordinates target source t (i, j) := by
  induction t using TensorProduct.inductionOn with
  | tmul w u =>
    simp [LinearMap.toMatrix_apply, matrixToMap_tmul, Basis.toDual_apply_left, coordinates_tmul, smul_eq_mul]
  | add a b ha hb => simp [ha, hb]

/-- An admitted canonical rank-two view uses the same ordered coordinate
indices as the exact mathematical map given by the supplied bases. -/
theorem checked_matrix_coordinates
    {environment numerical resources axes grouping loan}
    (checked : VastitasKernel.Storage.Tensor.CheckedView environment numerical resources axes grouping loan)
    {target source : VastitasKernel.Storage.Numerical.Basis}
    (orderedAxes : checked.view.axes = [target, source])
    (canonical : grouping = VastitasKernel.Storage.Tensor.matrix)
    (domain : Basis (Fin source.space.dimension) R V)
    (codomain : Basis (Fin target.space.dimension) R W)
    (t : W ⊗[R] V) (i : Fin target.space.dimension) (j : Fin source.space.dimension) :
    axes = [target.brand, source.brand] ∧
      checked.view.coordinate [i.val, j.val] = (i.val, j.val) ∧
      LinearMap.toMatrix domain codomain (matrixToMap domain t) i j =
        coordinates codomain domain t (i, j) := by
  refine ⟨?_, ?_, matrixToMap_coordinates domain codomain t i j⟩
  · simpa [orderedAxes] using checked.axesFrom.symm
  · simp [VastitasKernel.Storage.Tensor.View.coordinate, VastitasKernel.Storage.Tensor.View.flatten,
      VastitasKernel.Storage.Tensor.matrix, checked.groupingFrom, canonical]

/-- The exact GEMM target composes maps over the same intermediate basis. -/
theorem gemm_coordinates [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (input : Basis I R U) (middle : Basis J R V) (output : Basis K R W)
    (a : W ⊗[R] V) (b : V ⊗[R] U) (c : W ⊗[R] U) (alpha beta : R) :
    LinearMap.toMatrix input output
        (alpha • (matrixToMap middle a).comp (matrixToMap input b) + beta • matrixToMap input c) =
      alpha • (LinearMap.toMatrix middle output (matrixToMap middle a) *
        LinearMap.toMatrix input middle (matrixToMap input b)) +
      beta • LinearMap.toMatrix input output (matrixToMap input c) := by
  rw [map_add, map_smul, map_smul, LinearMap.toMatrix_comp input middle output]

/-- Exact cells for the two rectangular maps in the public real GEMM fixture. -/
theorem gemm_fixture_integer_cells :
    (!![1, 2, 3; 4, 5, 6] : Matrix (Fin 2) (Fin 3) ℤ) *
      (!![7, 8; 9, 10; 11, 12] : Matrix (Fin 3) (Fin 2) ℤ) =
    (!![58, 64; 139, 154] : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

/-- The canonical associator rebrackets the three indices of the product basis. -/
theorem coordinates_assoc (b : Basis I R U) (c : Basis J R V) (d : Basis K R W)
    (t : (U ⊗[R] V) ⊗[R] W) (i : I) (j : J) (k : K) :
    coordinates b (c.tensorProduct d) (TensorProduct.assoc R U V W t) (i, (j, k)) =
      coordinates (b.tensorProduct c) d t ((i, j), k) := by
  induction t using TensorProduct.inductionOn with
  | tmul uv w =>
    induction uv using TensorProduct.inductionOn with
    | tmul u v =>
      simp [coordinates_tmul, smul_eq_mul, mul_assoc]
    | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The integral 2-by-2 identity array is a tensor outside the pure-tensor image. -/
theorem identity_coordinates_nondecomposable :
    let basis := Pi.basisFun ℤ (Fin 2)
    let coord := coordinates basis basis
    let cells : Fin 2 × Fin 2 → ℤ := fun ij => if ij.1 = ij.2 then 1 else 0
    ∃ t, coord t = cells ∧ ∀ u v, t ≠ (u ⊗ₜ[ℤ] v) := by
  intro basis coord cells
  refine ⟨coord.symm cells, coord.apply_symm_apply cells, ?_⟩
  intro u v equals
  have same : coord (u ⊗ₜ[ℤ] v) = cells := equals ▸ coord.apply_symm_apply cells
  have entry (i j : Fin 2) : v j * u i = if i = j then 1 else 0 := by
    simpa [coord, basis, cells, coordinates_tmul, Pi.basisFun_repr] using congrFun same (i, j)
  have cross : v 1 * u 0 = 0 := by simpa using entry 0 1
  rcases mul_eq_zero.mp cross with hv | hu
  · simpa [hv] using entry 1 1
  · simpa [hu] using entry 0 0

end VastitasBridge.FiniteFreeTensor
