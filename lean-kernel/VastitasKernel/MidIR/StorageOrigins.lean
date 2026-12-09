import VastitasKernel.NumericalCoverage
import VastitasKernel.MidIR.StorageNominal

set_option autoImplicit false

/-! The nominal operations of a checked storage plan, read from the receipts of
the kernel resource checker. Each origin of the numerical coverage audit yields
the operation that its receipt certified, at the address of its instruction
slice. The coverage audit of a public execution already matches these slices
to the plan; the MidIR function re-checks them independently. -/
namespace VastitasKernel.MidIR.StorageNominal
open Storage

/-- The steps of one tree event. A metadata event emits only its explicit
preparation actions; a regroup or join emits its checked operation. -/
private def treeSteps {environment numerical graph values}
    (receipt : TensorTree.StepReceipt environment numerical graph values) : List TreeStep :=
  match receipt.operation with
  | .metadata => receipt.actions.map .prepare
  | .regroup input output _ _ => [.regroup input output]
  | .contraction left right output leftAxis rightAxis _ _ => [.contraction left right output leftAxis rightAxis]

/-- The metric that a Hermitian evaluation selects, from the receipt's values. -/
def selectedMetric (values : Numerical.Values) : Numerical.Evaluation → Option Numerical.Metric
  | .dual => none
  | .hermitian selected => match Numerical.value? values selected with
    | some (.metric form) => some form
    | _ => none

def ofOrigin : NumericalCoverage.Origin → Meaning
  | .realizationRun r => .run r.plan r.input r.output
  | .product r => .product r.checked.product r.mode r.policy
  | .network r => .network r.checked.product.product r.policy
  | .evaluation r => .evaluation r.checked.left r.checked.right r.operation (selectedMetric r.values r.operation)
      r.leftChild r.rightChild r.output r.mode r.policy r.alpha r.beta
  | .tensor r => .contraction r.checked.left r.checked.right r.checked.output r.policy
  | .cached r => .cached r.cache.name r.checked.contraction.left r.checked.contraction.right
      r.checked.contraction.output r.policy
  | .tree r => .tree (r.checked.receipts.flatMap treeSteps) r.checked.finalState.code
  | .adjoint r => .adjoint r.checked.input r.checked.output r.checked.source r.checked.target
      r.checked.sourceRealization.diagonal r.checked.targetRealization.diagonal r.policy
  | .pairing r => .pairing r.checked.left r.checked.right r.checked.metric r.output r.scratch r.writeLoan
      r.readLoan r.leftChild r.layout r.checked.realization.diagonal r.policy

/-- Each operation's slice is exactly the receipt's emitted slice. -/
theorem ofOrigin_code (o : NumericalCoverage.Origin) : (ofOrigin o).code = o.slice.code := by
  cases o <;> rfl

/-- The operations of an expanded resource function at their plan addresses. -/
def ofContext (c : Storage.Functions.Context) : List Placed :=
  (NumericalCoverage.origins c).map fun o => (o.slice.address, ofOrigin o)

end VastitasKernel.MidIR.StorageNominal
