import VastitasKernel.IndexedTyping

set_option autoImplicit false

/-! Common expression rules for source elaboration. The caller supplies
already inferred operand types. An expected result cannot choose an overload.
The independent Core audit still checks every emitted instruction. -/
namespace VastitasKernel.SourceTyping
open Indexed.Core

/-- Infer each operand once, keeping the source order of the returned
values. Only a literal expression can take its type from the right.
Division admits a width hint for floating point, but integer operands
select their own division operation independently of the result. -/
def operands {m : Type → Type} [Monad m] {α β : Type}
    (op : BinaryOp) (expected : Option α) (floating : α → Bool)
    (hintOf : β → Option α) (fromRight : Bool → m Bool)
    (left right : Option α → m β) : m (β × β) := do
  let hint := match op with
    | .add | .sub | .mul | .and | .or => expected
    | .div => expected.filter floating
    | _ => none
  let other := fun v => if op == .div then (hintOf v).filter floating else hintOf v
  if hint.isNone then
    if ← fromRight (op == .div) then
      let b ← right none
      return (← left (other b), b)
  let a ← left hint
  return (a, ← right (other a))

def pairElement? : DataType → DataType → Option PairElem
  | .pure .nat, .pure .nat => some .nat
  | .pure .int, .pure .int => some .int
  | _, _ => none

def unary? (op : UnaryOp) (arg : DataType) : Option DataType :=
  match op, arg with
  | .neg, .pure (.complex _) => some arg
  | _, _ =>
    let result := match op with
      | .scalar f map => scalarResult f map
      | _ => arg
    if Indexed.Core.Typing.UnaryTyping op arg result then some result else none

/-- Complex arithmetic expands into component operations before Core
checking. All other source operators use the Core typing predicate directly. -/
def binary? (op : BinaryOp) (left right : DataType) : Option DataType := do
  if let .pure (.complex _) := left then
    guard (left == right)
    match op with
    | .add | .sub | .mul | .div => return left
    | .eq | .ne => return .pure .bool
    | _ => none
  else
    let result := match op with
      | .add | .sub | .mul => left
      | .div => if right == .pure .int then .pure .int else left
      | .complex f => .pure (.complex f)
      | _ => .pure .bool
    if Indexed.Core.Typing.BinaryTyping op left right result then some result else none

end VastitasKernel.SourceTyping
