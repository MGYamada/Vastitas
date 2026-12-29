import VastitasKernel.Storage
import VastitasKernel.StorageNativeText

/-! Lower the exact checked resource schedule to synchronous native calls.
Logical owners/loans are reconstructed at compile time, not interpreted in the
element loop. `audit` lowers the schedule of a raw native plan again and accepts
the plan only with exactly those instructions. -/
namespace VastitasKernel.Storage.Native

inductive Instruction where
  | allocate (allocation : Nat) (scalar : Scalar) (elements : Nat)
  | drop (allocation : Nat)
  | fill (allocation : Nat) (layout : Layout) (value : Literal)
  | store (allocation : Nat) (layout : Layout) (row column : Nat) (value : Literal)
  | expect (allocation : Nat) (layout : Layout) (row column : Nat) (value : Literal)
  | exchange (allocation : Nat) (layout : Layout) (access : CellAccess) (scalar : Scalar) (slot : Symbol)
  | copy (source : Nat) (input : Layout) (target : Nat) (output : Layout)
  | pack3 (source : Nat) (input : Layout) (target : Nat) (output : Layout) (i k j : Nat)
  | regroup3 (source : Nat) (input : Layout) (target : Nat) (output : Layout)
      (dimensions : List Nat) (inputGrouping outputGrouping : Tensor.Grouping)
  | gemm (left : Nat) (leftView : Layout) (conjugateLeft : Bool)
      (right : Nat) (rightView : Layout) (conjugateRight : Bool)
      (output : Nat) (outputView : Layout) (mode : GemmMode) (policy : NumericalPolicy)
      (alpha beta : ResolvedCoefficient := .default)
  | diagonalAdjoint (input : Nat) (inputView : Layout) (output : Nat) (outputView : Layout)
      (source target : Diagonal) (conjugate : Bool) (policy : NumericalPolicy)
  | diagonalScale (input : Nat) (inputView : Layout) (output : Nat) (outputView : Layout)
      (diagonal : Diagonal) (conjugate : Bool) (policy : NumericalPolicy)
  | diagonalPair (left : Nat) (leftView : Layout) (right : Nat) (rightView : Layout)
      (output : Nat) (outputView : Layout) (scratch : Nat) (scratchView : Layout)
      (diagonal : Diagonal) (conjugateLeft conjugateRight : Bool) (policy : NumericalPolicy)
  | branch (condition : Bool)
  | otherwise | finish | skip
  deriving Repr, BEq, DecidableEq, Inhabited

private def reject (message : String) : Except Error α := .error {code := "E_RESOURCE_CODEGEN", message := message}

def action (state : State) : Action → Except Error (List Instruction)
  | .allocate _ scalar elements => pure [.allocate state.nextAllocation scalar elements]
  | .drop owner => do
    let some allocation := state.owner? owner | reject "missing owner during native lowering"
    pure [.drop allocation.identity]
  | .fill name value => do
    let some loan := state.loan? name | reject "missing fill loan during native lowering"
    pure [.fill loan.allocation loan.layout value]
  | .store name row column value => do
    let some loan := state.loan? name | reject "missing store loan during native lowering"
    pure [.store loan.allocation loan.layout row column value]
  | .expect name row column value => do
    let some loan := state.loan? name | reject "missing read loan during native lowering"
    pure [.expect loan.allocation loan.layout row column value]
  | .exchange name access scalar slot => do
    let some loan := state.loan? name | reject "missing exchange loan during native lowering"
    pure [.exchange loan.allocation loan.layout access scalar slot]
  | .copy source target => do
    let some input := state.loan? source | reject "missing copy source during native lowering"
    let some output := state.loan? target | reject "missing copy target during native lowering"
    -- `lower` checks the complete action before this erasure. No native copy,
    -- including its restrict kernel, is needed for the checked identity case.
    if source == target then return []
    pure [.copy input.allocation input.layout output.allocation output.layout]
  | .pack3 source target i k j => do
    let some input := state.loan? source | reject "missing packing source during native lowering"
    let some output := state.loan? target | reject "missing packing target during native lowering"
    pure [.pack3 input.allocation input.layout output.allocation output.layout i k j]
  | .regroup3 source target dimensions inputGrouping outputGrouping => do
    let some input := state.loan? source | reject "missing regrouping source during native lowering"
    let some output := state.loan? target | reject "missing regrouping target during native lowering"
    pure [.regroup3 input.allocation input.layout output.allocation output.layout dimensions inputGrouping outputGrouping]
  | .gemm request => do
    let checked ← checkGemm state request
    let args := checked.operands
    pure [.gemm args.left.allocation args.left.layout request.conjugateLeft
      args.right.allocation args.right.layout request.conjugateRight
      args.output.allocation args.output.layout request.mode request.policy checked.alpha.value checked.beta.value]
  | .diagonalAdjoint request => do
    let operands ← checkDiagonalAdjoint state request
    pure [.diagonalAdjoint operands.input.allocation operands.input.layout operands.output.allocation
      operands.output.layout request.source request.target request.conjugate request.policy]
  | .diagonalScale request => do
    let operands ← checkDiagonalScale state request
    pure [.diagonalScale operands.input.allocation operands.input.layout operands.output.allocation
      operands.output.layout request.diagonal request.conjugate request.policy]
  | .diagonalPair request => do
    let _ ← diagonalPairTransition state request
    let some left := state.loan? request.left | reject "missing diagonal pairing left input"
    let some right := state.loan? request.right | reject "missing diagonal pairing right input"
    let some output := state.loan? request.output | reject "missing diagonal pairing output"
    let some scratch := state.owner? request.scratch | reject "missing diagonal pairing scratch owner"
    pure [.diagonalPair left.allocation left.layout right.allocation right.layout
      output.allocation output.layout scratch.identity request.layout request.diagonal
      request.conjugateLeft request.conjugateRight request.policy]
  | .move .. | .borrow .. | .release .. | .transpose .. |
      .captureDependency .. | .requireDependency .. | .forgetDependency .. => pure []

def lower : Nat → State → List Statement → Except Error (State × List Instruction)
  | _, state, [] => pure (state, [])
  | 0, _, _ :: _ => .error {code := "E_RESOURCE_CODEGEN", message := "native lowering exceeds traversal bound"}
  | fuel + 1, state, first :: rest => do
    let (after, instructions) ← match first with
      | .action operation => do
        let after ← checkAction state operation
        pure (after, ← action state operation)
      | .branch condition yes no => do
        let (left, yesCode) ← lower fuel state yes
        let (right, noCode) ← lower fuel {state with nextAllocation := left.nextAllocation} no
        let after ← join left right
        pure (after, [.branch condition] ++ yesCode ++ [.skip, .otherwise] ++ noCode ++ [.skip, .finish])
    let (finalState, restCode) ← lower fuel after rest
    pure (finalState, instructions ++ restCode)

structure Plan where
  input : List Statement
  instructions : List Instruction

structure Checked (plan : Plan) where
  source : CheckedPlan plan.input
  lowered : lower 4096 {} plan.input = .ok (source.finalState, plan.instructions)

/-- Reconstruct logical rights and every native operand from the source IR.
Changing a native allocation, offset, payload, branch or operation invalidates
the equality; there is no trusted native-instruction flag. -/
def audit (plan : Plan) : Except Error (Checked plan) := do
  let source ← checkPlan plan.input
  match lowered : lower 4096 {} plan.input with
  | .error diagnostic => .error diagnostic
  | .ok result =>
    if exactPlan : result = (source.finalState, plan.instructions) then
      .ok ⟨source, exactPlan ▸ lowered⟩
    else reject "native instructions differ from the exact checked resource schedule"

def compile (input : List Statement) : Except Error Plan := do
  let _ ← checkPlan input
  let (_, instructions) ← lower 4096 {} input
  let plan := {input, instructions}
  let _ ← audit plan
  pure plan

/-- The plan was just constructed from this exact lowering. Reuse both
computations while retaining the independent final-state comparison. -/
def compileOnce (input : List Statement) : Except Error Plan := do
  let checked ← checkPlan input
  let (after, instructions) ← lower 4096 {} input
  if after = checked.finalState then return ⟨input, instructions⟩
  else reject "native instructions differ from the exact checked resource schedule"

attribute [local simp] Except.bind Except.map Except.pure bind pure Functor.map in
@[csimp] theorem compile_eq_once : compile = compileOnce := by
  funext input
  cases source : checkPlan input with
  | error diagnostic => simp [compile, compileOnce, source]
  | ok checked =>
    cases lowered : lower 4096 {} input with
    | error diagnostic => simp [compile, compileOnce, source, lowered]
    | ok pair =>
      rcases pair with ⟨after, instructions⟩
      by_cases same : after = checked.finalState
      · simp [compile, compileOnce, audit, source, lowered, same]
        split <;> rename_i equation <;> split at equation <;> simp_all
      · simp [compile, compileOnce, audit, source, lowered, same]
        split <;> rename_i equation <;> split at equation <;> simp_all [reject]

end VastitasKernel.Storage.Native
