import VastitasKernel.IndexedFunctionState
import VastitasKernel.SourceTyping
import VastitasKernel.ComplexDivision

set_option autoImplicit false

/-! Ordered expansion of represented complex operators. Operands, components
and intermediate results each get one fresh binding. A parameter or a call
crosses a function boundary as one typed value of two registers. -/

namespace VastitasKernel.Indexed.FunctionSource.Compiler.Complex

open BinaryFloat (Format one)
private abbrev Parts := ComplexDivision.Complex Core.Term
private abbrev Build := StateT (List (Nat × Core.Term)) M

private def save (t : Core.Term) : Build Core.Term := do
  let id ← liftM fresh
  modify ((id,t) :: ·)
  return .variable id t.result

private def expand (action : Build Core.Term) : M Value := do
  let (result, bindings) ← action.run []
  return ⟨bindings.foldl (fun rest (id, t) => .letE id t rest) result, none, none⟩

def pack (f : Format) (a b : Core.Term) : Core.Term :=
  .binary (.complex f) a b ⟨.pure (.complex f), none⟩

def project (f : Format) (im : Bool) (z : Core.Term) : Core.Term :=
  .unary (.scalar f (.component im)) z ⟨.pure (.real f), none⟩

private def parts (f : Format) (z : Core.Term) : Build Parts := do
  return ⟨← save (project f false z), ← save (project f true z)⟩

private def step (f : Format) (op : BinaryOp) (a b : Core.Term) : Build Core.Term :=
  save (.binary op a b ⟨.pure (.real f), none⟩)

def neg (f : Format) (z : Core.Term) : M Value := expand do
  let x ← parts f (← save z)
  return pack f (.unary .neg x.real x.real.result) (.unary .neg x.imag x.imag.result)

/-- Four products followed by the difference and sum, in the order of
`BinaryFloat.Complex.mul` in the oracle. -/
private def mul (f : Format) (x y : Parts) : Build Parts :=
  ComplexDivision.productM (step f .add) (step f .sub) (step f .mul) x y

private def div (f : Format) (x y : Parts) : Build Parts :=
  ComplexDivision.graphM (.real f (one f).bits.toNat)
    (fun a => save (.unary (.scalar f .abs) a a.result))
    (step f .add) (step f .sub) (step f .mul) (step f .div) x y

private def binary (f : Format) (op : BinaryOp) (left right : Core.Term) : M Value :=
  expand do
    let a ← save left
    let b ← save right
    let x ← parts f a
    let y ← parts f b
    if op == .eq || op == .ne then
      let bool : Core.Result := ⟨.pure .bool, none⟩
      let re ← save (.binary op x.real y.real bool)
      let im ← save (.binary op x.imag y.imag bool)
      return .binary (if op == .eq then .and else .or) re im bool
    let z ← match op with
      | .mul => mul f x y
      | .div => div f x y
      | _ => do pure ⟨← step f op x.real y.real, ← step f op x.imag y.imag⟩
    return pack f z.real z.imag

end VastitasKernel.Indexed.FunctionSource.Compiler.Complex

namespace VastitasKernel.Indexed.FunctionSource.Compiler

/-- Glyphs, aliases and ordinary comparisons all check the operands before
choosing a scalar instruction or expanding a complex operation. -/
def checkedBinary (op : BinaryOp) (l r : Core.Term) (span : Span) : M Value := do
  let some ty := SourceTyping.binary? op l.result.type r.result.type
    | if let .pure (.complex _) := l.result.type then
        error span "E_OPERATOR" "complex operands require one width and support +, -, *, /, == and !="
      else error span "E_OPERATOR" (Core.Typing.operandMessage op l.result.type r.result.type)
  if let .pure (.complex f) := l.result.type then return ← Complex.binary f op l r
  return ⟨.binary op l r ⟨ty, none⟩, none, none⟩

end VastitasKernel.Indexed.FunctionSource.Compiler
