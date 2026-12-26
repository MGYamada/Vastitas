import VastitasKernel.IndexedPrimitiveShapes
import VastitasKernel.IndexedPrimitiveValues
import VastitasKernel.IndexedRelativeAudit

set_option autoImplicit false

/-! One checked descriptor per indexed primitive (#622).

A `PrimitiveDescriptor` holds what the kernel derives for one bound primitive.
The registry (`IndexedPrimitiveRegistry`) builds one descriptor per
`PrimitiveBinding` constructor from the binding's own data; `IndexedPrimitives`
derives the binding validity contract, the operand association, result
inference, the operand count and whether a call allocates from it,
`IndexedCore` the argument hints, `IndexedSourceDiagnostics` the role table,
and `IndexedSemantics` the two evaluators. `PrimitiveBinding.erasedCall?`
(`IndexedPrimitiveCalls`) has the runtime call of a binding. Its wire form comes
from its `PrimitiveFamily` in `IndexedPrimitiveFamilies`, which the decoder,
the resolver and `scripts/check_primitive_table.py` read; a binding without a family is
built by `resolveBody` or a stage pass.

The validity contract is a `Bool` that the checker runs together with the
`Prop` that the proofs use; the descriptor carries the proof that they agree,
so the two cannot drift apart. The association is a `Shape`, one datum for the
contract, the inference and the diagnostics. The evaluators match the operand
pattern of the shape and return `none` on any other pattern; a variadic entry
accepts any number of integer operands, and the checked operand count, not the
evaluator, fixes it. The logical evaluator builds the values of
`IndexedPrimitiveValues`, the erased one the runtime structures of a program.
The oracle states their obligations once, for any descriptor
(`VastitasOracle.IndexedPrimitiveSoundness`). A descriptor grants no authority:
the all-body audits and the public acceptance path are unchanged. -/
namespace VastitasKernel.Indexed
open VastitasKernel.Indexed.Core.Semantics (Value PrimitiveRuntimeValue)

/-- The reverse passes that the kernel compiles into Core (#623). -/
inductive PassKind where
  /-- The pullback of a seed along a map at a point, with saved or recomputed
  forward values. Operands: map, point, seed. -/
  | pullback (mode : SmoothRuntime.PullbackMode)
  /-- The differential of a function to a line at a point: the pullback of the
  coordinate covector at the image. Operands: function, point. -/
  | differential
  /-- The reverse pass of a tape on a seed. Operands: tape, seed. -/
  | backward
  deriving Repr, Inhabited, DecidableEq

/-- The derivative rule of a primitive: what a call contributes when the
kernel compiles a reverse pass into Core (#623). The compilation reads these
rules only; it has no case per binding. -/
inductive ReverseRule where
  /-- The compilation does not open the call. A call of type `Smooth<X, Y>`
  with this rule is one opaque step of any reverse pass that reads it. The
  rule makes no claim about what the call computes: it may run a reverse pass
  itself, as the kernel's own `cotangentJacobian` step does, and the oracle's
  `ReverseSound` promises nothing for it. -/
  | none
  /-- The call is a declared map, with its exact data: one step whose backward
  evaluates the Jacobian table of `map`. -/
  | morphism (map : AlgebraRuntime.Map)
  /-- The call composes the maps at operand positions `after` and `before`:
  the forward runs `before` first, the backward runs `after` first. -/
  | chain (after before : Nat)
  /-- The call saves the forward values of a map at a point as a tape.
  Operands: map, point. -/
  | tape
  /-- The call is a reverse pass of kind `kind`, which the compilation
  replaces by generated forward and backward Core. -/
  | pass (kind : PassKind)
  deriving Repr, Inhabited, DecidableEq

structure PrimitiveDescriptor where
  /-- The operands, their agreements and the result type. -/
  shape : Shape
  /-- The binding contract as the proofs state it. -/
  validProp : Environment → Prop
  /-- The binding contract as the checker decides it. -/
  validBool : Environment → Bool
  /-- The two contracts agree; the registry entry proves it once. -/
  valid_iff : ∀ env, validBool env = true ↔ validProp env
  /-- Resolve these morphism references against the actual Core. -/
  references : List RelativeRef := []
  /-- The audit used in a declaration pass, with a proof it decides this
  very contract. The ordinary path does not consult or add to the memo. -/
  audit : RelativeMemo.Audit validBool := RelativeMemo.direct validBool
  /-- The logical evaluator: the value of a call on operand values of the Core
  semantics, or `none` when they do not match the shape's operand pattern. -/
  eval : Environment → List Value → Option Value
  /-- The erased evaluator: the same call on the values that a program holds
  at run time. -/
  evalRuntime : List PrimitiveRuntimeValue → Option PrimitiveRuntimeValue
  /-- The derivative rule: what a call contributes to compiled reverse Core.
  Every entry states it; there is no default. -/
  reverse : ReverseRule

/-- A descriptor whose contract is one executable check. -/
def PrimitiveDescriptor.ofBool (shape : Shape) (check : Environment → Bool)
    (eval : Environment → List Value → Option Value)
    (evalRuntime : List PrimitiveRuntimeValue → Option PrimitiveRuntimeValue)
    (reverse : ReverseRule)
    (references : List RelativeRef := [])
    (audit : RelativeMemo.Audit check := RelativeMemo.direct check) : PrimitiveDescriptor where
  shape := shape
  validProp env := check env = true
  validBool := check
  valid_iff _ := Iff.rfl
  references := references
  audit := audit
  eval := eval
  evalRuntime := evalRuntime
  reverse := reverse

/-- The descriptor of an evidence binding: its contract is one executable
check, no call is well formed and none evaluates. -/
def PrimitiveDescriptor.evidence (check : Environment → Bool)
    (references : List RelativeRef := [])
    (audit : RelativeMemo.Audit check := RelativeMemo.direct check) : PrimitiveDescriptor :=
  .ofBool .uncallable check (fun _ _ => none) (fun _ => none) .none
    (references := references) (audit := audit)

end VastitasKernel.Indexed
