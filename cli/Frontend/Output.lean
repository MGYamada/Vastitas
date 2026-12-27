import cli.Frontend.Format
import cli.Frontend.Quote

/-! Output helpers before type and loan checking. A resolved effect points
to a formal parameter by index. Names in the caller cannot redirect that
index or the definition owner's helper. -/

namespace Vastitas.Frontend.Macro

inductive OutputStream where
  | stdout | stderr
  deriving BEq

structure Effect where
  stream : OutputStream
  parameter : Nat

/-- The slots of ordinary parameters are none. A bound capability still
needs a live loan at the call, checked separately from this association. -/
structure OutputContract where
  parameters : Array (Option OutputStream)
  effects : Array Effect

def OutputContract.receiver (s : OutputContract) (stream : OutputStream) (site : Span) :
    Except Diagnostic Nat := do
  let mut found := none
  for e in s.effects do
    if e.stream == stream then
      if found.isSome then
        throw ⟨"E_EFFECT", "ambiguous output effect binding", site⟩
      unless s.parameters[e.parameter]? == some (some stream) do
        throw ⟨"E_EFFECT", "effect must refer to the corresponding output parameter", site⟩
      found := some e.parameter
  let some i := found | throw ⟨"E_EFFECT", "missing declared output effect", site⟩
  return i

/-- The label contains no expression. Only the value operand is evaluated.
Both helpers require Result propagation at the original call site. -/
inductive OutputHelper where
  | showValue (value : Expr) (label : String)
  | printLine (call : PrintCall)

structure OutputCall where
  owner : Owner
  site : Span
  receiver : Nat
  helper : OutputHelper

/-- Called after lookup of the standard macro. Never resolve a user macro
as a standard helper on the strength of its spelling alone. -/
def Invocation.output (call : Invocation) (standardOwner : Owner) (contract : OutputContract)
    (budget : Budget := {}) : Except Diagnostic OutputCall := do
  match call.name with
  | "show" =>
    let #[arg] ← call.arguments
      | throw ⟨"E_MACRO", "show! takes one expression", call.site⟩
    let some value := arg.expression
      | throw ⟨"E_MACRO", "expected a value expression", call.site⟩
    let receiver ← contract.receiver .stderr call.site
    return ⟨standardOwner, call.site, receiver, .showValue value arg.syntaxTree.stringify⟩
  | "println" =>
    let line ← call.println budget
    let receiver ← contract.receiver .stdout call.site
    return ⟨standardOwner, call.site, receiver, .printLine line⟩
  | _ => throw ⟨"E_MACRO", "unknown output macro", call.site⟩

end Vastitas.Frontend.Macro
