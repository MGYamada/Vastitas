import VastitasKernel.FrameDeclarations
import VastitasKernel.FrameRuntime
import VastitasKernel.RegressionSupport

set_option autoImplicit false

/-! Exact regression for a proposed metric Moore–Penrose relation (#1132).
The two candidate matrices are supplied. All checks here run on rationals.
No solver, rank decision, tolerance or floating-point realization is involved.
The relation is private to this test. -/
namespace VastitasAlgebraTest.MetricPseudoinverseRegression

open VastitasKernel AlgebraRuntime SmoothRuntime
open FrameRuntime (frameMatrix matrixProduct)
open FrameDeclarations (constants checkMatrices)
open SmoothDeclarations (identityMatrix transpose certifyRiemannian)

private def check := RegressionSupport.check "metric pseudoinverse regression failed"

private def id (name : String) : Indexed.DeclId :=
  ⟨⟨⟨"/metric-test/Vastitas.toml", "metric_test", "0.1.0"⟩, []⟩, name⟩

private structure Basis where
  object : Indexed.DeclId
  frame : Indexed.DeclId
  columns : Matrix
  inverse : Matrix
  deriving DecidableEq

private structure Metric where
  basis : Basis
  gram : Matrix

private structure Coordinates where
  source : Basis
  target : Basis
  entries : Matrix

private def validMetric (g : Metric) : Bool :=
  let n := g.basis.columns.length
  (checkMatrices n (constants n g.basis.columns) (constants n g.basis.inverse)).isOk &&
    (certifyRiemannian n g.gram).isOk

private def shape (rows cols : Nat) (m : Matrix) : Bool :=
  m.length == rows && m.all (·.length == cols)

private def products (n k : Nat) (m b : Matrix) : Bool :=
  matrixProduct n (matrixProduct k m b) m == m &&
    matrixProduct k (matrixProduct n b m) b == b

private def selfAdjoint (g p : Matrix) : Bool :=
  let n := g.length
  matrixProduct n g p == matrixProduct n (transpose n p) g

/-- Check both frame identities, the two Gram certificates, and all four
equations. Recompute the positive-definite evidence for the selected pair. -/
private def accepts (u v : Metric) (m b : Coordinates) : Bool :=
  let n := u.basis.columns.length
  let k := v.basis.columns.length
  m.source == u.basis && m.target == v.basis && b.source == v.basis && b.target == u.basis &&
    validMetric u && validMetric v && shape k n m.entries && shape n k b.entries &&
    products n k m.entries b.entries &&
    selfAdjoint u.gram (matrixProduct n b.entries m.entries) &&
    selfAdjoint v.gram (matrixProduct k m.entries b.entries)

private def s : Basis := ⟨id "U", id "S", [[1, 1], [0, 1]], [[1, -1], [0, 1]]⟩
private def t : Basis :=
  ⟨id "V", id "T", [[1, 0, 0], [1, 1, 0], [0, 1, 1]], [[1, 0, 0], [-1, 1, 0], [1, -1, 1]]⟩
private def gu : Metric := ⟨s, [[1, 1], [1, 2]]⟩
private def gv : Metric := ⟨t, [[2, 1, 0], [1, 2, 1], [0, 1, 1]]⟩
private def m : Coordinates := ⟨s, t, [[0, 0], [1, 1], [-1, -1]]⟩
private def b : Coordinates := ⟨t, s, [[1, 1, 0], [0, 0, 0]]⟩
private def b₀ : Coordinates := ⟨t, s, [[0, 1/4, -1/4], [0, 1/4, -1/4]]⟩

#eval check "both candidates satisfy both product equations"
  (products 2 3 m.entries b.entries && products 2 3 m.entries b₀.entries)
#eval check "B passes in the transported metrics and B₀ fails"
  (accepts gu gv m b && !accepts gu gv m b₀)
#eval check "B₀ = Mᵀ/4 passes in Euclidean coordinate metrics on the same frames"
  (b₀.entries == (transpose 2 m.entries).map (·.map (· / 4)) &&
    accepts ⟨s, identityMatrix 2⟩ ⟨t, identityMatrix 3⟩ m b₀ &&
    !accepts ⟨s, identityMatrix 2⟩ ⟨t, identityMatrix 3⟩ m b)
#eval check "each transported metric alone excludes the coordinate candidate"
  (!accepts gu ⟨t, identityMatrix 3⟩ m b₀ && !accepts ⟨s, identityMatrix 2⟩ gv m b₀)
#eval check "even the same array in another frame or on another object cannot supply evidence"
  (!accepts gu gv m {b with source := {t with frame := id "OtherT"}} &&
    !accepts gu gv m {b with target := {s with object := id "OtherU"}})
#eval check "the zero form satisfies the adjoint equation but has no positive certificate"
  (let zero : Matrix := [[0, 0], [0, 0]]
   selfAdjoint zero (matrixProduct 2 b.entries m.entries) && !accepts ⟨s, zero⟩ gv m b)
#eval check "negating the target metric preserves self-adjointness but destroys positivity"
  (let negative := gv.gram.map (·.map (-·))
   selfAdjoint negative (matrixProduct 3 m.entries b.entries) && !accepts gu ⟨t, negative⟩ m b)
#eval check "a missing zero column is a shape error"
  (!accepts gu gv m {b with entries := [[1, 1], [0, 0]]})

private def bm₀ := matrixProduct 2 b₀.entries m.entries
private def mb₀ := matrixProduct 3 m.entries b₀.entries

#eval check "B₀ gives two symmetric projectors but neither is self-adjoint for the declared metric"
  (transpose 2 bm₀ == bm₀ && transpose 3 mb₀ == mb₀ &&
    !selfAdjoint gu.gram bm₀ && !selfAdjoint gv.gram mb₀)
#eval check "target identity at row 0, column 1"
  (SmoothDeclarations.entry (matrixProduct 3 gv.gram mb₀) 0 1 == 1/2 &&
    SmoothDeclarations.entry (matrixProduct 3 (transpose 3 mb₀) gv.gram) 0 1 == 0)

/-! A(x₁,x₂) = (0,x₁, 0) and A⁺(y₁,y₂,y₃) = (y₂, 0).
Use the runtime's reverse pass to form the matrices in S and T at zero. -/
private def a : Matrix := [[0, 0], [1, 0], [0, 0]]
private def aPlus : Matrix := [[0, 1, 0], [0, 0, 0]]

#eval check "A⁺ is the inverse candidate in physical Euclidean coordinates"
  (let u : Basis := ⟨s.object, id "E", identityMatrix 2, identityMatrix 2⟩
   let v : Basis := ⟨t.object, id "F", identityMatrix 3, identityMatrix 3⟩
   accepts ⟨u, identityMatrix 2⟩ ⟨v, identityMatrix 3⟩ ⟨u, v, a⟩ ⟨v, u, aPlus⟩)
#eval check "the Gram matrices are SᵀS and TᵀT"
  (matrixProduct 2 (transpose 2 s.columns) s.columns == gu.gram &&
    matrixProduct 3 (transpose 3 t.columns) t.columns == gv.gram)
#eval check "the framed physical map is M and its framed inverse candidate is B"
  (frameMatrix (.primitive ⟨2, [], [[], Poly.var 2 0, []]⟩) (intPoint [0, 0])
      (constants 2 s.columns) (constants 3 t.inverse) == some ⟨[0, 0], [0, 0, 0], m.entries⟩ &&
    frameMatrix (.primitive ⟨3, [], [Poly.var 3 1, []]⟩) (intPoint [0, 0, 0])
      (constants 3 t.columns) (constants 2 s.inverse) == some ⟨[0, 0, 0], [0, 0], b.entries⟩)

private def physical (basis : Basis) (p : Matrix) : Matrix :=
  let n := basis.columns.length
  matrixProduct n (matrixProduct n basis.columns p) basis.inverse

#eval check "transport preserves AA⁺ and A⁺A"
  (physical t (matrixProduct 3 m.entries b.entries) == matrixProduct 3 a aPlus &&
    physical s (matrixProduct 2 b.entries m.entries) == matrixProduct 2 aPlus a)

private def y : List Rat := [1, -1, 1]
private def projection (candidate : Coordinates) : List Rat :=
  matVec m.entries (matVec candidate.entries y)
private def residuals (candidate : Coordinates) : Rat × Rat :=
  let r := List.zipWith (· - ·) y (projection candidate)
  let v := matVec t.columns r
  (dot v v, dot r r)

#eval check "physical e₁ projects to zero with B and to −e₂ with B₀"
  (matVec t.columns y == [1, 0, 0] && matVec t.columns (projection b) == [0, 0, 0] &&
    matVec t.columns (projection b₀) == [0, -1, 0])
#eval check "the physical and coordinate squared residuals order the candidates oppositely"
  (residuals b == (1, 3) && residuals b₀ == (2, 1))

end VastitasAlgebraTest.MetricPseudoinverseRegression
