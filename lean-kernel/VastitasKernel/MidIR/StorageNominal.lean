import VastitasKernel.StorageMetric
import VastitasKernel.TensorContraction

set_option autoImplicit false

/-! The nominal meaning of the numerical instructions of a storage plan. At
each instruction slice the kernel storage checker emitted, the optimization
phase of a storage schedule keeps the mathematical operation that the slice's
receipt certified. Its operands are maps with their source and target bases,
vectors, coordinate tensors with their ordered axes, metrics and realization
plans.

MidIR validation re-checks the nominal law of each operation and that its slice
is exactly the actions of its effect. Equal dimensions never satisfy a law:
bases, dual and conjugate origins and metrics must match. These checks are not
the checker's acceptance. Only the storage checker, on the whole plan, decides
the loans, layouts and transitions. -/
namespace VastitasKernel.MidIR.StorageNominal
open Storage

/-- One step of a contraction tree that emits code: an explicit preparation
borrow or release, a regroup, or a one-axis contraction. Steps that only bind
views emit nothing and are omitted. -/
inductive TreeStep where
  | prepare (action : Action)
  | regroup (input output : Tensor.View)
  | contraction (left right output : Tensor.View) (leftAxis rightAxis : Nat)
  deriving Repr, DecidableEq

/-- The one action a tree step emits, as the tree checker emits it. -/
def TreeStep.action : TreeStep → Action
  | .prepare action => action
  | .regroup input output => Tensor.regroupAction input output
  | .contraction left right output _ _ => .gemm (Tensor.contractionRequest left right output .nativeFast)

/-- One numerical operation, one constructor per checker family. Each keeps
the nominal operands of its receipt and the loan names and coefficients its
instruction slice reads. -/
inductive Meaning where
  | product (product : Numerical.Product) (mode : GemmMode) (policy : NumericalPolicy)
  | network (product : Numerical.Product) (policy : NumericalPolicy)
  | evaluation (left right : Numerical.VectorView) (operation : Numerical.Evaluation)
      (metric : Option Numerical.Metric) (leftChild rightChild output : Symbol)
      (mode : GemmMode) (policy : NumericalPolicy) (alpha beta : Option Coefficient)
  | contraction (left right output : Tensor.View) (policy : NumericalPolicy)
  | cached (cache : Symbol) (left right output : Tensor.View) (policy : NumericalPolicy)
  | tree (steps : List TreeStep) (code : List Action)
  | adjoint (input output : Numerical.MapView) (source target : Numerical.Metric)
      (sourceDiagonal targetDiagonal : Diagonal) (policy : NumericalPolicy)
  | pairing (left right : Numerical.VectorView) (metric : Numerical.Metric)
      (output scratch writeLoan readLoan leftChild : Symbol) (layout : Layout)
      (diagonal : Diagonal) (policy : NumericalPolicy)
  | run (plan : Realization.Plan) (input output : Symbol)
  deriving Repr, DecidableEq

/-- The exact instruction slice of an operation, as the checker emits it. -/
def Meaning.code : Meaning → List Statement
  | .product maps mode policy => [.action (.gemm (maps.request mode policy))]
  | .network maps policy => [.action (.gemm (maps.request .overwrite policy))]
  | .evaluation left right _ _ leftChild rightChild output mode policy alpha beta =>
    Numerical.evaluationCode left right leftChild rightChild output mode policy alpha beta
  | .contraction left right output policy => [.action (.gemm (Tensor.contractionRequest left right output policy))]
  | .cached cache left right output policy =>
    [.action (.requireDependency cache), .action (.gemm (Tensor.contractionRequest left right output policy))]
  | .tree _ actions => actions.map Statement.action
  | .adjoint input output _ _ sourceDiagonal targetDiagonal policy =>
    [.action (.diagonalAdjoint (Numerical.adjointIntoRequest input output sourceDiagonal targetDiagonal policy))]
  | .pairing left right _ output scratch writeLoan readLoan leftChild layout diagonal policy =>
    [.action (.diagonalPair (Numerical.diagonalPairRequest left right output scratch writeLoan readLoan
      leftChild layout diagonal policy))]
  | .run _ input output => [.action (.copy input output)]

/-- A preparation step may only borrow or release; data writes are checked
regroups and contractions. -/
def TreeStep.lawful : TreeStep → Bool
  | .prepare action => match action with
    | .borrow .. | .release _ => true
    | _ => false
  | .regroup input output =>
    decide (output.axes = input.axes) && (input.axes.length == 2 || input.axes.length == 3)
  | .contraction left right output leftAxis rightAxis =>
    decide (Tensor.selectedPair left right leftAxis rightAxis) &&
      decide (output.axes = Tensor.resultAxes left right leftAxis rightAxis) &&
      decide (left.grouping = Tensor.leftGrouping left.axes.length leftAxis) &&
      decide (right.grouping = Tensor.rightGrouping right.axes.length rightAxis) &&
      decide (output.grouping = Tensor.resultGrouping left.axes.length right.axes.length)

/-- The diagonal is the exact realization of the declared metric. -/
def realizes (metric : Numerical.Metric) (diagonal : Diagonal) : Bool :=
  match Numerical.realizeMetric metric with
  | .ok realized => realized.diagonal == diagonal
  | .error _ => false

/-- The nominal law of each family, as its checker states it: composable maps,
dual or metric-conjugate pairs, contracted dual axes, tree steps that emit
exactly the tree's slice, adjoint endpoints and exact metric realizations. A
dimension-only match never satisfies it. A
realization run's plan is its nominal identity; its point validity needs the
resource state and stays with the checker. -/
def Meaning.lawful : Meaning → Bool
  | .product maps .. | .network maps .. => decide maps.Composable && !maps.output.conjugate
  | .evaluation left right operation metric .. => match operation, metric with
    | .dual, none => decide (Tensor.DualPair left.basis right.basis)
    | .hermitian _, some form =>
      decide (form.basis = right.basis) && form.orthonormal &&
        decide (left.basis.parent = some right.basis.brand) &&
        decide (left.basis.space.origin = .conjugate right.basis.space.brand form.selected)
    | _, _ => false
  | .contraction left right output _ | .cached _ left right output _ =>
    decide (Tensor.ContractionAxes left right output) && left.grouping == Tensor.packed &&
      right.grouping == Tensor.matrix && output.grouping == Tensor.boundary
  -- The slice is exactly the steps' actions in order, so every GEMM of a tree
  -- is the contraction of a lawful step.
  | .tree steps actions => steps.all TreeStep.lawful && decide (actions = steps.map TreeStep.action)
  | .adjoint input output source target sourceDiagonal targetDiagonal _ =>
    decide (source.basis = input.source) && decide (target.basis = input.target) &&
      decide (source.involution = target.involution) && decide (output.source = input.target) &&
      decide (output.target = input.source) && !output.conjugate &&
      realizes source sourceDiagonal && realizes target targetDiagonal
  | .pairing left right metric _ _ _ _ _ _ diagonal _ =>
    decide (metric.basis = right.basis) && decide (left.basis.parent = some right.basis.brand) &&
      decide (left.basis.space.origin = .conjugate right.basis.space.brand metric.selected) &&
      realizes metric diagonal
  | .run .. => true

/-- A branch path, nearest enclosing arm first, and the offset in that block. -/
abbrev Address := List (Nat × Bool) × Nat

/-- An operation at the address of its first instruction. -/
abbrev Placed := Address × Meaning

/-- The instructions that need a recorded operation. -/
def required : Action → Bool
  | .gemm _ | .diagonalAdjoint _ | .diagonalPair _ => true
  | _ => false

/-- The operation of one MidIR storage effect is lawful, and its slice is
exactly the actions of the effect. An action without an operation stands alone,
and no numerical instruction does. -/
def valid (actions : List Action) (meaning : Option Meaning) : Bool :=
  match meaning, actions with
  | some meaning, _ => meaning.lawful && decide (meaning.code = actions.map Statement.action)
  | none, [action] => !required action
  | none, _ => false

end VastitasKernel.MidIR.StorageNominal
