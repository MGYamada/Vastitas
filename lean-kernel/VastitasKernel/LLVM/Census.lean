import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The constructor census of a checked input (#751).

`census` reports the fully qualified kernel constructors that occur in a
checked input, whatever an LLVM profile decides (`checked`): in its source, its
lowered resource functions and the functions of its returned Core and, for a
storage entry, in the checked statements,
value flow and final context of the entry, the plain data of its receipts
(`receipts`) and its runtime shapes. `midir-dump` reports the same census of an
input that the LLVM preview accepts, together with the native instructions of a
storage entry and the nominal storage operations of its MidIR module. Derived
`Repr` prints each constructor by its full name, so the census reads those
names from the printed values; text of the input prints as a literal or a
quoted name, which `names` skips. A coverage origin, a tree step and a returned
payload carry proofs or lack a `Repr` and are named by their constructors.

The census is an observation for the coverage fixtures, like the dumped tags:
it grants no acceptance. It can only miss a constructor: a value that the
checker uses and then discards, and a type without derived `Repr`, contribute
nothing. The returned Core includes functions that no emitter reaches, so a
constructor in the census of an accepted program need not be lowered. -/
namespace VastitasKernel.LLVM.Census
open Storage.NumericalCoverage ResourceSource

/-- The constructor of a coverage origin. -/
def originName : Origin → Lean.Name
  | .realizationRun _ => ``Origin.realizationRun
  | .product _ => ``Origin.product
  | .network _ => ``Origin.network
  | .evaluation _ => ``Origin.evaluation
  | .tensor _ => ``Origin.tensor
  | .cached _ => ``Origin.cached
  | .tree _ => ``Origin.tree
  | .adjoint _ => ``Origin.adjoint
  | .pairing _ => ``Origin.pairing

/-- A value printed on one line: without line breaks there is no indentation,
so the text grows linearly with the value. -/
def flat {α : Type} [Repr α] (a : α) : String := (repr a).pretty (1 <<< 40)

private def nameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\''

/-- The state of the census scanner over printed text. -/
private structure Scan where
  /-- Inside a string literal. -/
  inString : Bool := false
  /-- The next character is escaped: inside a string, or in a character
  literal such as `'\"'`. -/
  escaped : Bool := false
  /-- The current run follows a backtick: a quoted `Lean.Name`. -/
  quoted : Bool := false
  /-- The current run of name characters, reversed. -/
  run : List Char := []
  /-- The names found so far, reversed. -/
  found : List String := []

private def Scan.flush (s : Scan) : Scan :=
  let word := String.ofList s.run.reverse
  let kept := !s.quoted && word.startsWith "VastitasKernel."
  { s with run := [], quoted := false, found := if kept then word :: s.found else s.found }

private def Scan.step (s : Scan) (c : Char) : Scan :=
  if s.escaped then { s with escaped := false }
  else if s.inString then
    if c == '\\' then { s with escaped := true }
    else if c == '"' then { s with inString := false }
    else s
  else if nameChar c then { s with run := c :: s.run }
  else
    let s := s.flush
    if c == '"' then { s with inString := true }
    else if c == '\\' then { s with escaped := true }
    else if c == '`' then { s with quoted := true }
    else s

/-- Each maximal run of name characters that is a qualified kernel name, in a
derived `Repr` text. Data can print a qualified name only as a string or
character literal or as a quoted `Lean.Name`, so the scanner skips string
literals with their escapes, escaped characters outside them and every run
after a backtick: a constructor name comes only from a printed constructor. -/
def names (text : String) : List String :=
  (text.foldl Scan.step {}).flush.found.reverse

/-- The constructor of a checked tree step; its certificates have no `Repr`. -/
def stepName {environment : Indexed.Environment} {numerical : Storage.Numerical.Values} {resources : Storage.State} :
    Storage.TensorTree.StepOperation environment numerical resources → Lean.Name
  | .metadata => ``Storage.TensorTree.StepOperation.metadata
  | .regroup .. => ``Storage.TensorTree.StepOperation.regroup
  | .contraction .. => ``Storage.TensorTree.StepOperation.contraction

/-- The constructor of a returned owner's payload; the payload has no `Repr`. -/
def payloadName : Storage.Functions.ReturnedPayload → Lean.Name
  | .raw => ``Storage.Functions.ReturnedPayload.raw
  | .map .. => ``Storage.Functions.ReturnedPayload.map
  | .package .. => ``Storage.Functions.ReturnedPayload.package

/-- The plain data that the receipts of a final context keep beside their
proofs: numerical inputs and the value tables they were checked against,
package operations, transforms, product coefficients, owned maps and the
payloads of returned owners, realization plans, the statements that each
diagonal pairing replays (`CheckedDiagonalPairing.replayed`), the family of each coverage
origin, and the initial and final runtimes of each tree with the constructor of
each of its steps. -/
def receipts (c : Storage.Functions.Context) : List String × List Lean.Name :=
  (c.inputs.toList.flatMap (fun r => [flat r.input, flat r.values]) ++
    c.packages.toList.flatMap (fun r => [flat r.operation, flat r.values]) ++
    c.products.toList.flatMap (fun r => [flat r.values, flat r.alpha, flat r.beta]) ++
    c.transforms.toList.flatMap (fun r => [flat r.operation, flat r.values]) ++
    c.packageResults.toList.flatMap (fun r => [flat r.values, flat r.view]) ++
    c.outputs.toList.flatMap (fun r => [flat r.values, flat r.view]) ++
    c.realizationRuns.toList.map (flat ·.plan) ++
    c.diagonalPairings.toList.flatMap (fun r =>
      let k := r.checked
      [flat r.values, flat (Storage.Numerical.diagonalPairCode k.left k.right
        (Storage.Numerical.diagonalPairRequest k.left k.right r.output r.scratch r.writeLoan r.readLoan
          r.leftChild r.layout k.realization.diagonal r.policy))]) ++
    c.transfers.toList.flatMap (fun r => [flat r.values, flat r.view]) ++
    c.trees.toList.flatMap (fun r => [flat r.graph, flat r.plan, flat r.numerical,
      flat r.checked.initial.runtime, flat r.checked.finalState]) ++
    [flat ((origins c).map (·.slice.family))],
   c.trees.toList.flatMap (fun r => r.checked.receipts.map (stepName ·.operation)) ++
    c.outputs.toList.map (payloadName ·.returned.payload) ++
    c.packageResults.toList.map (payloadName ·.returned.payload))

/-- The printed nominal storage operations of a MidIR module. -/
def meanings {p : MidIR.Phase} (m : MidIR.Module p) : List String :=
  m.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.toList.filterMap fun op => match op.code with
      | .storage _ meanings => some (flat meanings)
      | _ => none

/-- The printed values of a checked storage entry and of its final context,
and the constructors named by hand. -/
def entryTexts {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) (entry : Nat)
    (selected : req.input.entry = some entry) : List String × List Lean.Name :=
  let e := req.checked.execution entry selected
  let c := e.checked.context
  let (kept, steps) := receipts c
  ([flat e.checked.statements,
    flat c.flow, flat c.numerical, flat c.tensors, flat c.signatures, flat c.returnedValue,
    flat c.shapes.resources, flat c.shapes.values, flat c.shapes.code, flat c.shapes.events,
    flat (c.shapeInputs.toList.map (·.input))] ++
    c.shapeCalls.toList.flatMap (fun r => [flat r.before.resources, flat r.before.values,
      flat r.after.resources, flat r.after.values, flat r.slice, flat r.guards]) ++ kept,
   (origins c).map originName ++ steps)

/-- The printed values of a checked input before any LLVM profile decides on
it: its source, its lowered resource functions and the functions of its
returned Core, and for a storage entry its checked statements, value flow and
final context (`entryTexts`). -/
def checkedTexts {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) :
    List String × List Lean.Name :=
  let (printed, named) := match selected : req.input.entry with
    | some entry => entryTexts req entry selected
    | none => ([], [])
  ([flat req.input, flat req.checked.lowered.functions,
    flat req.checked.values.compiled.core.module.functions] ++ printed, named)

/-- The printed values of the census, and the constructors named by hand. -/
def texts {json : Lean.Json} {header : TargetHeader} : Emission.Output json header → List String × List Lean.Name
  | .storage (req := req) a .. =>
    let (printed, named) := checkedTexts req
    (printed ++ [flat a.effects.checked.instructions] ++ meanings a.optimized, named)
  | .exactProgram (req := req) .. | .exactFlow (req := req) .. | .exactLoop (req := req) .. | .exactLibrary (req := req) ..
  | .lookup (req := req) .. | .binary (req := req) .. | .forwarding (req := req) ..
  | .executable (req := req) .. | .folded (req := req) .. | .dispatch (req := req) ..
  | .finite (req := req) .. => checkedTexts req

/-- The sorted, unique constructor names of an accepted input, or `none` when
the printed values exceed `bound` bytes. Time and memory are linear in the
printed size, which is linear in the size of the checked values. -/
def finish (texts : List String × List Lean.Name) (bound : Nat) : Option (List String) :=
  let (printed, origins) := texts
  if printed.foldl (fun n t => n + t.utf8ByteSize) 0 > bound then none
  else some ((printed.flatMap names ++ origins.map toString).mergeSort (fun a b => decide (a ≤ b))).eraseDups

/-- The census of an output of the LLVM preview. -/
def census {json : Lean.Json} {header : TargetHeader} (output : Emission.Output json header)
    (bound : Nat) : Option (List String) :=
  finish (texts output) bound

/-- The census of a checked input, whether or not an LLVM profile accepts it:
the coverage ledger's rejected rows name programs that check and that the
preview refuses. The input is checked as `Emission.check` checks it, with an
executable entry when it declares one. -/
def checked (json : Lean.Json) (bound : Nat) : Except Diagnostic (Option (List String)) :=
  match decoded : Wire.program json with
  | .error message => .error {code := "E_PROTOCOL", message}
  | .ok p =>
    if Emission.declaresEntry p then
      return finish (checkedTexts (← Wire.checkDecoded decoded true)) bound
    else
      return finish (checkedTexts (← Wire.checkDecoded decoded false)) bound

end VastitasKernel.LLVM.Census
