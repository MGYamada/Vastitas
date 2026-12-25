import VastitasKernel.StorageShapeNumerical
import VastitasKernel.MidIR.StorageNominal

set_option autoImplicit false

/-! Actions on storage with run-time extents.

The symbolic checker decides ownership, loans and initialization without the
extents, and derives the guards that a run must test. The optimization phase
keeps each checked action with the whole-map layouts that it reads and, for a
GEMM, the nominal product of its receipt. The extents have the names of the
scalar slots of the schedule, and the operation takes their values as operands. -/
namespace VastitasKernel.MidIR.StorageShaped
open Storage Storage.Shapes

/-- One action with the layouts of the loans that it reads, in the order of its
operands, and the product of a GEMM. A borrow has the layout of its source, and
an allocation keeps its layout in the action. -/
structure Effect where
  action : Shapes.Action
  views : List Shapes.Layout := []
  product : Option Shapes.Numerical.Product := none
  deriving Repr, DecidableEq

/-- The names of the extents that an effect reads, each once. -/
def Effect.slots (e : Effect) : List Symbol :=
  (e.action.references ++ e.views.flatMap (·.references)).eraseDups

/-- The storage action at the extents of a run. -/
def Effect.at (e : Effect) (values : Valuation) : Storage.Action :=
  match e.action with
  | .allocate owner scalar elements _ => .allocate owner scalar (elements.eval values)
  | .move source target => .move source target
  | .drop owner => .drop owner
  | .borrow name source access => .borrow name source ((e.views.head?.map (·.eval values)).getD default) access
  | .release name => .release name
  | .fill name value => .fill name value
  | .expect name row column value => .expect name row column value
  | .gemm request => .gemm request

/-- The nominal law of a product, as its checker states it, and the layouts of
its three maps. Equal extents never satisfy it. -/
def lawful (request : Gemm) (views : List Shapes.Layout) (product : Shapes.Numerical.Product) : Bool :=
  decide product.Composable && product.request request.mode request.policy == request &&
    decide (views = [product.left.layout, product.right.layout, product.output.layout])

/-- A GEMM has a lawful product, and no other action has one. Only the symbolic
checker, on the whole schedule, decides the loans and the transitions. -/
def Effect.valid (e : Effect) : Bool :=
  match e.action, e.product with
  | .gemm request, some product => lawful request e.views product
  | .gemm _, none | _, some _ => false
  | .borrow .., none | .fill .., none | .expect .., none => e.views.length == 1
  | _, none => e.views.isEmpty

/-- The layouts of the loans that a checked action reads. -/
def views (frame : Shapes.Frame) (action : Shapes.Action) : Option (List Shapes.Layout) :=
  let loan (name : Symbol) : Option Shapes.Layout := do
    return (← frame.allocation? (← frame.loan? name).allocation).layout
  match action with
  | .borrow _ (.owner name) _ => (frame.owner? name).map ([·.layout])
  | .borrow _ (.loan name) _ | .fill name _ | .expect name .. => (loan name).map ([·])
  | .gemm request => [request.left, request.right, request.output].mapM loan
  | .allocate .. | .move .. | .drop _ | .release _ => some []

end VastitasKernel.MidIR.StorageShaped
