import VastitasKernel.Effects.Calls

set_option autoImplicit false

namespace VastitasKernel.Effects.Audit

/-- The runtime count operation takes an Int. An unsigned argument uses
the same explicit conversion as a Nat, including non-immediate values. -/
def byteOffset (infer : Infer) (arg : Expr) : M Term := do
  let n ← infer arg none
  requireAt ([Ty.int,.nat,.usize].contains n.ty) arg.head.span "expected an Int, Nat or USize index" "E_TYPE"
  return if n.ty == .int then n.term else Term.op .cast #[n.term]

def sequence (infer : Infer) (t : Tok) (args : Array Expr) (expected : Option Ty) : M Value := do
  if t.text == "@vec" then
    let ty := match expected with | some (.vec ty) => ty | _ => Ty.int
    let values ← args.mapM (infer · (some ty))
    return emit (.vec ty) (.vector ty) (values.map (·.term))
  if t.text == "@filled" then
    let b ← infer args[0]! (some .u8)
    let size ← byteOffset infer args[1]!
    return emit (.vec .u8) (.text .filled) #[b.term,size]
  let indexed := t.text == "get" || t.text == ".get"
  arity args (if indexed then 2 else 1) t
  let v ← inspectValue infer args[0]!
  if v.ty.byteSequence then
    if t.text == ".to_vec" then return emit (.vec .u8) (.text .copyBytes) #[v.term]
    if !indexed then return emit .usize (.text .bytes) #[v.term]
    let held ← sourceLoan args[0]! v
    let index ← byteOffset infer args[1]!
    valid {v with loan := held} t.span
    return emit (.option .u8) (.text .byteAt) #[v.term,index]
  let .vec ty := v.ty | throw (problem "E_TYPE" "expected a Vec or byte slice" t.span)
  requireAt (t.text != ".to_vec") t.span "to_vec requires bytes" "E_TYPE"
  if !indexed then return emit .nat .length #[v.term]
  return emit (.option ty) .get #[v.term, ← byteOffset infer args[1]!]

private def byteView (infer : Infer) (e : Expr) (edit : Bool) : M Value := do
  if e.head.text == "@vec" || e.head.text == "@filled" then
    requireAt (!edit) e.head.span "name the mutable destination" "E_BORROW"
    let v ← infer e (some (.vec .u8))
    return {v with ty := .bytes}
  let v ← inspectValue infer e
  if !edit && v.ty == .ioError then
    return {v with ty := .ioErrorRef, loan := ← sourceLoan e v}
  if !edit && v.ty.pathLike then
    let ty := match v.ty with
      | .osStr | .osString => Ty.osStr
      | .path | .pathBuf => .path
      | _ => .token
    return {v with ty, loan := ← sourceLoan e v}
  requireAt v.ty.byteSequence e.head.span "expected a borrowable error, text, path or byte sequence" "E_BORROW"
  let source ← sourceLoan e v
  if !edit then return {v with ty := .bytes, loan := source}
  let .atom name := e | throw (problem "E_BORROW" "name the mutable destination" e.head.span)
  let l ← find name
  requireAt (l.ty == .mutVec || l.ty == .mutBytes || (l.ty == .vec .u8 && l.mutable))
    name.span "expected a mutable byte destination" "E_BORROW"
  let some held := source | throw (problem "E_BORROW" "missing byte owner" name.span)
  let fresh ← if l.ty == .mutBytes then renewSlice l else beginEdit held.origin
  return {v with ty := .mutBytes, loan := some fresh}

/-- The bracket operation selects bytes, not Unicode scalars. A subview
retains its first owner even for a zero-length interval. -/
def borrow (infer : Infer) (arg : Expr) (edit : Bool) : M Value := do
  if let .call op args _ := arg then
    if op.text == "@subBytes" then
      let v ← byteView infer args[0]! edit
      requireAt v.ty.byteSequence op.span "expected a byte sequence" "E_TYPE"
      let mut terms := #[v.term]
      for bound in args.extract 1 args.size do terms := terms.push (← byteOffset infer bound)
      valid v op.span
      return {v with term := .op (.text .subBytes) terms}
  byteView infer arg edit

end VastitasKernel.Effects.Audit
