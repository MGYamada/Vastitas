import VastitasKernel.AlgebraBasis
import VastitasKernel.PrimitiveRuntime

set_option autoImplicit false

/-! The work of a primitive call on known operands (#1018).

The compiler evaluates a closed program before it emits its LLVM module, and
one call can expand a polynomial or raise a rational number to a power. This
module performs the same steps as `PrimitiveCall.run` under the budget of
`AlgebraBasis`: each step is charged before it runs, so a call that is too
large stops before its intermediate values exist. The unit is the one of
`Limits.algebraWork`. Nothing here is a claim about the time of the native
program. -/
namespace VastitasKernel.PrimitiveCost
open AlgebraRuntime AlgebraBasis Indexed.Core.Semantics
open SmoothRuntime (Program Fiber FiberValue)

/-- The deepest nesting of `compose` that a call may follow. -/
def maxDepth := 1024

def words (value : Rat) : Nat := 1 + (value.num.natAbs.log2 + value.den.log2) / 64

def sizes (values : List Rat) : Nat := values.foldl (fun total value => total + words value) 0

/-- `count` additions and multiplications of rationals of at most `size` words,
each with its reduction to lowest terms. -/
def arithmetic (count size : Nat) : Work Unit := charge ((count + 1) * (size * size + 1))

/-- A bound of the words of the value of `p`, and of the value of each partial
derivative of `p`, at `point`. -/
def valueSize (p : Poly) (point : List Rat) : Nat :=
  p.foldl (fun total term => (term.monomial.zip point).foldl
    (fun total (exponent, x) => total + exponent * words x) (total + words term.coefficient + 1)) 1

/-- The value of `p` at `point`. -/
def value (p : Poly) (point : List Rat) : Work Unit :=
  arithmetic (p.length * (point.length + 1)) (valueSize p point)

/-- The most words that one row of a rational matrix has. -/
def widest (matrix : SmoothRuntime.Matrix) : Nat := matrix.foldl (fun most row => max most (sizes row)) 0

/-- The words of a rational matrix. -/
def matrixWords (matrix : SmoothRuntime.Matrix) : Nat := matrix.foldl (fun total row => total + sizes row) 0

/-- `FrameRuntime.matrixAt`. -/
def matrixAt (matrix : List (List Poly)) (point : List Rat) : Work SmoothRuntime.Matrix := do
  for row in matrix do
    for entry in row do value entry point
  return FrameRuntime.matrixAt matrix point

/-- A product of a matrix with `rows` rows and `inner` columns and one with
`columns` columns, with at most `size` words in a row of one and a row of the
other. -/
def product (rows inner columns size : Nat) : Work Unit := arithmetic (rows * inner * columns) size

/-- `SmoothRuntime.apply`. -/
def apply (map : Map) (point : List Rat) : Work (List Rat) := do
  for image in map.images do
    value image point
  return SmoothRuntime.apply map point

/-- `SmoothRuntime.cot`. -/
def cot (map : Map) (point seed : List Rat) : Work (List Rat) := do
  let size := map.images.foldl (fun total image => total + valueSize image point) (sizes seed)
  let terms := map.images.foldl (fun total image => total + image.length + 1) 0
  arithmetic ((map.arity + 1) * terms * (point.length + 1)) size
  return SmoothRuntime.cot map point seed

/-- `Program.record`. It follows a shared subprogram each time it occurs, as
the runtime does. -/
def record : Nat → Program → List Rat → Work (List SmoothRuntime.Step × List Rat)
  | 0, _, _ => throw (.limit "nesting")
  | _ + 1, .primitive map, point => do
    charge 1
    return ([⟨map, point⟩], ← apply map point)
  | depth + 1, .compose after before, point => do
    let (first, middle) ← record depth before point
    charge (first.length + 1)
    let (second, output) ← record depth after middle
    return (first ++ second, output)

def coordinates (point : Program) : Work (List Rat) := return (← record maxDepth point []).2

/-- `SmoothRuntime.backwardSteps`. -/
def backward (steps : List SmoothRuntime.Step) (seed : List Rat) : Work (List Rat) :=
  steps.reverse.foldlM (fun current step => cot step.map step.input current) seed

/-- `Program.denote`. -/
def denote : Nat → Program → Work Map
  | 0, _ => throw (.limit "nesting")
  | _ + 1, .primitive map => do
    charge 1
    return map
  | depth + 1, .compose after before => do
    let outer ← denote depth after
    let inner ← denote depth before
    charge 1
    return ⟨inner.arity, [], ← outer.images.mapM (substitute inner.arity inner.images)⟩

private def fiber : FiberValue → List Rat
  | some value => value.components
  | none => []

/-- The reverse pass that evaluates the forward values again: each `compose`
node evaluates its first map once more. -/
private def recompute (map point : Program) (seed : List Rat) : Work Unit := do
  let start ← coordinates point
  let before ← get
  let (steps, _) ← record maxDepth map start
  charge (steps.length * ((← get) - before))
  discard <| backward steps seed

/-- `FrameRuntime.frameMatrix`: one recomputing reverse pass per row. -/
private def frameMatrix (map point : Program) (source target : List (List Poly)) : Work Unit := do
  let start ← coordinates point
  let before ← get
  let (steps, image) ← record maxDepth map start
  let forward := (← get) - before
  let frame ← matrixAt source start
  for row in ← matrixAt target image do
    charge (steps.length * forward)
    let pulled ← backward steps row
    product 1 source.length source.length (sizes pulled + matrixWords frame)

/-- `SpectralRuntime.evalMatrixPoly`: one matrix product per coefficient. -/
private def action (rows : List (List Poly)) (element : Poly) (point : Program) : Work Unit := do
  let point ← coordinates point
  let matrix ← matrixAt rows point
  let size := rows.length
  discard <| (List.range (SpectralRuntime.degT element + 1)).reverse.foldlM (init := SpectralRuntime.zeroMatrix size)
    fun total power => do
      let coefficient := SpectralRuntime.tCoefficient element power
      value coefficient point
      product size size size (widest total + widest matrix)
      return SpectralRuntime.addScalar (SmoothRuntime.evalAt coefficient point) (FrameRuntime.matrixProduct size total matrix)

/-- `SpectralRuntime.onBranch`, with the point `(p, t)` that it reads. -/
private def onBranch (localize characteristic : Poly) (point fiber : Program) : Work (List Rat) := do
  let point ← coordinates point
  value localize point
  let full := point ++ (← coordinates fiber)
  value characteristic full
  return full

private def entries (matrix : FrameRuntime.FrameMatrixValue) : SmoothRuntime.Matrix :=
  (matrix.map (·.entries)).getD []

/-- The work to compare the parts of a fiber or of a frame matrix. -/
private def comparison : PrimitiveRuntimeValue → Nat
  | .fiber (some fiber) => sizes fiber.point + sizes fiber.components
  | .frameMatrix (some matrix) =>
    sizes matrix.source + sizes matrix.target + matrixWords matrix.entries
  | _ => 0

/-- Charge the work of `call.run operands`. Operand lists without a value have
no work. -/
def check (call : PrimitiveCall) (operands : List PrimitiveRuntimeValue) : Work Unit := do
  charge (operands.length + 1)
  match call, operands with
  | .relativeCompose, [.relative after, .relative before] => discard <| AlgebraBasis.compose after before
  | .relativeEqual, [.relative left, .relative right] =>
    charge ((left.images ++ right.images).foldl (fun total image => total + cost image + 1) 0)
  | .smoothEqual, [.smooth left, .smooth right] => do
    let images := (← denote maxDepth left).images ++ (← denote maxDepth right).images
    charge (images.foldl (fun total image => total + cost image + 1) 0)
  | .smoothComposite, [.smooth program] => discard <| denote maxDepth program
  | .smoothApply, [.smooth map, .smooth point] => discard <| record maxDepth map (← coordinates point)
  | .fiberVector, .smooth point :: _ => discard <| coordinates point
  | .fiberAt, [.fiber value, .smooth point] =>
    charge (sizes (← coordinates point) + (value.map fun f => sizes f.point).getD 0)
  | .fiberPairing, [.fiber covector, .fiber vector] =>
    arithmetic (fiber vector).length (sizes (fiber covector) + sizes (fiber vector))
  | .pullback .saved, [.smooth map, .smooth point, .fiber seed] => do
    let (steps, _) ← record maxDepth map (← coordinates point)
    discard <| backward steps (fiber seed)
  | .pullback .recomputed, [.smooth map, .smooth point, .fiber seed] => recompute map point (fiber seed)
  | .differential, [.smooth function, .smooth point] => do
    let (steps, _) ← record maxDepth function (← coordinates point)
    discard <| backward steps [1]
  | .linearize, [.smooth map, .smooth point] => discard <| record maxDepth map (← coordinates point)
  | .backward, [.tape tape, .fiber seed] => discard <| backward tape.steps (fiber seed)
  | .averageAt localize numerator denominator, [.smooth point] => do
    let point ← coordinates point
    for p in [localize, denominator, numerator] do value p point
  | .transform matrix, [.fiber value] =>
    for row in matrix do arithmetic row.length (sizes row + sizes (fiber value))
  | .frameEncode _ matrix, [.fiber (some value)] | .frameDecode _ matrix, [.fiber (some value)] => do
    let size := matrix.length
    product size size 1 (matrixWords (← matrixAt matrix value.point) + sizes value.components)
  | .frameMatrix source target, [.smooth map, .smooth point] => frameMatrix map point source target
  | .frameTransition source target, [.smooth point] => do
    let point ← coordinates point
    let left ← matrixAt target point
    let right ← matrixAt source point
    product point.length point.length point.length (widest left + matrixWords right)
  | .frameApply, [.frameMatrix matrix, .fiber value] | .frameCoapply, [.frameMatrix matrix, .fiber value] => do
    let rows := entries matrix
    product rows.length (fiber value).length 1 (matrixWords rows + sizes (fiber value))
  | .frameCompose, [.frameMatrix after, .frameMatrix before] => do
    let left := entries after
    let right := entries before
    product left.length right.length (right.head?.elim 0 (·.length)) (widest left + matrixWords right)
  | .fiberEqual, [left, right] | .frameEqual, [left, right] => charge (comparison left + comparison right)
  | .annihilates rows element, [.smooth point] | .actionEntry rows element _ _, [.smooth point] =>
    action rows element point
  | .onBranch localize characteristic, [.smooth point, .smooth fiber] =>
    discard <| onBranch localize characteristic point fiber
  | .branchDifferential localize characteristic, [.smooth point, .smooth fiber] => do
    let full ← onBranch localize characteristic point fiber
    -- One partial derivative per coordinate, and a division by the last.
    for _ in full do value characteristic full
    arithmetic full.length (2 * valueSize characteristic full)
  | .branchProjector localize characteristic adjugate row column, [.smooth point, .smooth fiber] => do
    let full ← onBranch localize characteristic point fiber
    let entry := (adjugate[row]? >>= (·[column]?)).getD []
    value entry full
    value characteristic full
    arithmetic 1 (valueSize entry full + valueSize characteristic full)
  | .jacobianStep _ jacobian, [.smooth input, .smooth output, .fiber seed] => do
    let point ← coordinates input
    charge (sizes (← coordinates output))
    for row in ← matrixAt jacobian point do arithmetic row.length (sizes row + sizes (fiber seed))
  | _, _ => pure ()

/-- The work of a call, or `none` beyond `Limits.algebraWork` or
`Limits.algebraTerms`. -/
def work? (call : PrimitiveCall) (operands : List PrimitiveRuntimeValue) : Option Nat :=
  match (check call operands).run 0 with
  | .ok (_, used) => some used
  | .error _ => none

end VastitasKernel.PrimitiveCost
