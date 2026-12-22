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

/-- `SmoothRuntime.apply`. -/
def apply (map : Map) (point : List Rat) : Work (List Rat) := do
  for image in map.images do
    arithmetic (image.length * (point.length + 1)) (valueSize image point)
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
def backward (steps : List SmoothRuntime.Step) (seed : List Rat) : Work Unit :=
  discard <| steps.reverse.foldlM (fun current step => cot step.map step.input current) seed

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
  backward steps seed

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
  | .fiberEqual, [.fiber left, .fiber right] =>
    charge ([left, right].foldl (fun total value =>
      total + (value.map fun f => sizes f.point + sizes f.components).getD 0) 0)
  | .fiberPairing, [.fiber covector, .fiber vector] =>
    arithmetic (fiber vector).length (sizes (fiber covector) + sizes (fiber vector))
  | .pullback .saved, [.smooth map, .smooth point, .fiber seed] => do
    let (steps, _) ← record maxDepth map (← coordinates point)
    backward steps (fiber seed)
  | .pullback .recomputed, [.smooth map, .smooth point, .fiber seed] => recompute map point (fiber seed)
  | .differential, [.smooth function, .smooth point] => do
    let (steps, _) ← record maxDepth function (← coordinates point)
    backward steps [1]
  | .linearize, [.smooth map, .smooth point] => discard <| record maxDepth map (← coordinates point)
  | .backward, [.tape tape, .fiber seed] => backward tape.steps (fiber seed)
  | .averageAt localize numerator denominator, [.smooth point] => do
    let point ← coordinates point
    for p in [localize, denominator, numerator] do
      arithmetic (p.length * (point.length + 1)) (valueSize p point)
  | .transform matrix, [.fiber value] =>
    for row in matrix do arithmetic row.length (sizes row + sizes (fiber value))
  | _, _ => pure ()

/-- The work of a call, or `none` beyond `Limits.algebraWork` or
`Limits.algebraTerms`. -/
def work? (call : PrimitiveCall) (operands : List PrimitiveRuntimeValue) : Option Nat :=
  match (check call operands).run 0 with
  | .ok (_, used) => some used
  | .error _ => none

end VastitasKernel.PrimitiveCost
