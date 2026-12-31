import VastitasKernel.Effects.Files
import VastitasKernel.SourceTyping

set_option autoImplicit false

namespace VastitasKernel.Effects.Audit

private def digits (raw : String) : String :=
  let significant := (raw.dropWhile (· == '0')).copy
  if significant.isEmpty then "0" else significant

def atom (t : Tok) (expected : Option Ty) : M Value := do
  if t.string then return emit .string (.string (← t.readString))
  if t.floating then
    let f := match expected with | some (.real fmt) => fmt | _ => BinaryFloat.Format.binary64
    match FloatLiteral.round f t.text with
    | .ok bits => return emit (.real f) (.real f bits)
    | .error message => throw (problem "E_LITERAL" message t.span)
  if t.number then
    let s := digits t.text
    requireAt (s.length ≤ 1000000) t.span "integer spelling exceeds the compilation limit" "E_LIMIT"
    let ty := (expected.filter (·.integer)).getD .int
    if ty == .i32 then
      requireAt (s.length < 10 || (s.length == 10 && s ≤ "2147483647"))
        t.span "I32 literal out of range" "E_TYPE"
    if ty == .i64 then
      requireAt (s.length < 19 || (s.length == 19 && s ≤ "9223372036854775807"))
        t.span "I64 literal out of range" "E_TYPE"
    if ty.unsigned then
      let limit := if ty == .u8 then "255" else "18446744073709551615"
      requireAt (s.length < limit.length || (s.length == limit.length && s ≤ limit))
        t.span s!"{ty.display} literal out of range" "E_TYPE"
    return emit ty (.integer (ty == .nat || ty.unsigned) s)
  match t.text with
  | "()" => return emit .unit (.scalar 0)
  | "true" => return emit .bool (.scalar 1)
  | "false" => return emit .bool (.scalar 0)
  | "None" | "Option::None" =>
    let ty := match expected with | some (.option ty) => ty | _ => .unit
    return emit (.option ty) (.scalar 0)
  | _ =>
    if t.text.startsWith "ErrorKind::" then
      let (tag, _) ← Ty.errorKind.variant t
      return emit .errorKind (.scalar tag)
    if t.text.startsWith "IOError::" then
      let (tag, payload) ← Ty.ioError.variant t
      requireAt payload.isNone t.span "expected an error detail" "E_TYPE"
      return emit .ioError (.scalar tag)
    return ← lookup t

private def construct (infer : Infer) (t : Tok) (args : Array Expr) (expected : Option Ty) : M Value := do
  arity args 1 t
  let arg := args[0]!
  if t.text.startsWith "IOError::" then
    let (tag, payload) ← Ty.ioError.variant t
    let some ty := payload | throw (problem "E_TYPE" "this error needs no payload" t.span)
    let v ← infer arg ty
    return emit .ioError (.box tag) #[v.term]
  let ok := t.text == "Ok"
  let someValue := t.text == "Some"
  let v ← infer arg (if ok || someValue then expected.bind Ty.element? else expected.bind Ty.failure?)
  requireAt (!v.ty.capability) t.span "a capability cannot escape in a constructor" "E_EFFECT"
  let ty := if someValue then Ty.option v.ty
    else if ok then .result v.ty ((expected.bind Ty.failure?).getD .ioError)
    else .result ((expected.bind Ty.element?).getD .unit) v.ty
  return { v with ty, term := .op (.box (if ok then 0 else 1)) #[v.term] }

private def profile (ctx : Context) (site : Span) : M Unit :=
  requireAt ctx.native site "write `float NativeFast { … }` around the expression" "E_OPERATOR"

private def conversion (ctx : Context) (t : Tok) : M Unit :=
  requireAt ctx.native t.span s!"`{t.text}` needs a `float NativeFast \{ … }` block around the call" "E_OPERATOR"

/-- Only the shared value types enter the ordinary operator rules.
In particular I64 is neither Int nor Nat, and text equality is local. -/
private def scalar? : Ty → Option Indexed.Core.DataType
  | .nat => some (.pure .nat)
  | .int => some (.pure .int)
  | .bool => some (.pure .bool)
  | .unit => some (.pure .unit)
  | .real f => some (.pure (.real f))
  | .complex f => some (.pure (.complex f))
  | _ => none

/-- A literal tree cannot borrow a stream, read a variable or call user
code. Only such trees may take a hint from the operand on the right. -/
def literalLike : Nat → Bool → Expr → Bool
  | 0, _, _ => false
  | _, floats, .atom t => t.floating || (!floats && t.number)
  | fuel+1, floats, .call t args _ =>
    if t.text == "@negate" then args.size == 1 && literalLike fuel floats args[0]!
    else if ["+", "-", "*", "/"].contains t.text && args.size == 2 then
      let floats := floats || t.text == "/"
      literalLike fuel floats args[0]! && literalLike fuel floats args[1]!
    else false
  | _, _, _ => false

/-- Whether each result of an expression, through blocks, conditionals and
arms, is a `Nat` without help or takes its type from the context: an
integer literal, an arithmetic operation, a `Nat` local or a call of a
function with a `Nat` result. The ordinary checker gives the argument of
`int` the expected type `Nat`. This checker also converts fixed-width
integers, which only a local, a call or a method can have, so it gives the
expected type exactly where no result can be one of them. -/
def natResult (ctx : Context) : Nat → Expr → M Bool
  | 0, _ => pure false
  | _, .atom t => do
    if t.number then return true
    unless identifier t.text && !t.literal do return false
    let locals := (← get).locals
    charge locals.size t.span
    return (locals.findRev? (sameName t ·.name)).any (·.ty == .nat)
  | fuel+1, .block _ _ tail => natResult ctx fuel tail
  | fuel+1, .cases _ _ arms => arms.allM fun arm => natResult ctx fuel arm.2
  | fuel+1, .call t args _ => do
    if let some i := t.callee then return ctx.program.bodies[i]?.any (·.decl.result == .nat)
    if t.text == "if" then
      unless args.size == 3 do return false
      return (← natResult ctx fuel args[1]!) && (← natResult ctx fuel args[2]!)
    return ["+", "-", "*", "/", "@negate"].contains t.text
  | _, _ => pure false

private def intOperand (v : Value) : Term :=
  if v.ty == .nat then .op .cast #[v.term] else v.term

private def numeric (ctx : Context) (infer : Infer) (t : Tok) (operator : BinaryOp)
    (op : Arithmetic) (args : Array Expr) (expected : Option Ty) : M Value := do
  arity args 2 t
  let floating := fun ty => (scalar? ty).any (·.scalar)
  let equality := op == .eq || op == .ne
  let operand : Infer := fun e hint => do
    if equality then
      if let .atom name := e then
        if identifier name.text && !name.literal && name.text != "None" then
          let ty := (← find name).ty
          if ty.byteSequence || ty == .mutVec || ty.pathLike then
            let a ← lookup name false
            return {a with loan := ← sourceLoan e a}
    infer e hint
  let (a, b) ← SourceTyping.operands (m := M) (β := Value) operator expected floating
    (fun v => if v.ty.pathLike || v.ty.byteSequence then none else some v.ty)
    (fun division => pure (literalLike maxDepth division args[0]! && !literalLike maxDepth false args[1]!))
    (operand args[0]!) (operand args[1]!)
  valid a t.span
  if equality && a.ty == .errorKind && b.ty == .errorKind then
    let eq := emit .bool .equalBool #[a.term,b.term]
    return if op == .eq then eq else emit .bool .not #[eq.term]
  if equality && ((a.ty.text && b.ty.text) || (a.ty.byteSequence && b.ty.byteSequence) ||
      (!a.ty.text && !b.ty.text && a.ty.pathLike && b.ty.pathLike)) then
    let eq := emit .bool .equalText #[a.term, b.term]
    return if op == .eq then eq else emit .bool .not #[eq.term]
  if a.ty.unsigned then
    requireAt (op.comparison && b.ty == a.ty) t.span
      s!"convert {a.ty.display} with int before arithmetic" "E_TYPE"
    return emit .bool (.numeric true op) #[a.term,b.term]
  if a.ty == .i64 || a.ty == .i32 then
    requireAt (op.comparison && b.ty == a.ty) t.span s!"convert {a.ty.display} with int before arithmetic" "E_TYPE"
    return emit .bool (.numeric false op) #[a.term,b.term]
  if a.ty matches .real _ | .complex _ then profile ctx t.span
  let result := do SourceTyping.binary? operator (← scalar? a.ty) (← scalar? b.ty)
  let some ty := result
    | if let .complex _ := a.ty then throw (problem "E_OPERATOR" "complex values have no order" t.span)
      else if a.ty == b.ty then throw (problem "E_OPERATOR" s!"operator '{t.text}' is unavailable for {a.ty.display}" t.span)
      else if (a.ty == .int || a.ty == .nat) && (b.ty == .int || b.ty == .nat) then
        throw (problem "E_TYPE" s!"expected two integers of the same type, found {a.ty.display} and {b.ty.display}" t.span)
      else if op.comparison then
        throw (problem "E_TYPE" s!"cannot compare {a.ty.display} with {b.ty.display}" t.span)
      else throw (problem "E_TYPE"
        s!"operator '{t.text}' needs two values of one type, found {a.ty.display} and {b.ty.display}" t.span)
  if ty == .pure .int then
    return emit .int (.numeric false op) #[intOperand a, intOperand b]
  let out := if ty == .pure .bool then Ty.bool else a.ty
  match a.ty with
  | .real f => return emit out (.floating f op) #[a.term,b.term]
  | .complex f => return emit out (.complexOp f op) #[a.term,b.term]
  | .bool | .unit =>
    let eq := emit .bool .equalBool #[a.term, b.term]
    return if op == .eq then eq else emit .bool .not #[eq.term]
  | _ => return emit out (.numeric (a.ty == .nat) op) #[a.term, b.term]

private def textOp (infer : Infer) (t : Tok) (args : Array Expr) : M Value := do
  let name := if t.text.startsWith "." then (t.text.drop 1).copy else t.text
  arity args (if name == "slice" then 3 else if name == "is_boundary" then 2 else 1) t
  if name == "from_bytes" then
    let v ← infer args[0]! (some .bytes)
    return emit (.result .string .utf8Error) (.text .fromBytes) #[v.term]
  let a ← inspectValue infer args[0]!
  if name == "offset" then
    expect a.ty (some .utf8Error) t.span
    return value .nat a.term
  if name == "as_bytes" && (a.ty.text || (t.text == ".as_bytes" && [.osStr,.osString].contains a.ty)) then
    return {ty := .bytes, loan := ← sourceLoan args[0]! a, term := .op (.text .asBytes) #[a.term]}
  requireAt a.ty.text t.span "expected String or &String" "E_TYPE"
  match name with
  | "byte_len" => return emit .nat (.text .bytes) #[a.term]
  | "scalar_len" => return emit .nat (.text .scalars) #[a.term]
  | "is_boundary" =>
    let held ← sourceLoan args[0]! a
    let pos ← byteOffset infer args[1]!
    valid {a with loan := held} t.span
    return emit .bool (.text .boundary) #[a.term, pos]
  | "slice" =>
    -- Slicing a loan keeps its original owner. A named owned string
    -- lends a view of its current cell, even for an empty interval.
    let source ← if a.ty == .token then pure a else do
      let .atom n := args[0]! | throw (problem "E_BORROW" "slice a named string or a loan" t.span)
      requireAt (!n.string) t.span "bind the string before borrowing a view" "E_BORROW"
      let l ← find n
      pure { a with loan := some (← loan (.cell l.slot)) }
    let start ← byteOffset infer args[1]!
    let stop ← byteOffset infer args[2]!
    valid source t.span
    return { ty := .option .token, loan := source.loan,
             term := .op (.text .slice) #[source.term, start, stop] }
  | _ => throw (problem "E_NAME" "unknown text operation" t.span)

def operation (ctx : Context) (infer : Infer) (t : Tok) (args : Array Expr) (expected : Option Ty) : M Value := do
  if let some operator := BinaryOp.ofString? t.text then
    if let some op := Arithmetic.ofBinary operator then
      return ← numeric ctx infer t operator op args expected
  if let some v ← fileOperation ctx infer t args then return v
  if t.text == "IOError::from_raw_os_error" then
    return ← construct infer {t with text := "IOError::Os"} args expected
  if t.text == "IOError::from" then
    arity args 1 t
    let v ← infer args[0]! none
    if v.ty == .intoInnerError then return emit .ioError (.file .innerError) #[v.term]
    if v.ty == .ioError then return v
    expect v.ty (some .errorKind) t.span
    let (tag, _) ← Ty.ioError.variant {t with text := "IOError::Kind"}
    return emit .ioError (.box tag) #[v.term]
  if t.text.startsWith "IOError::" || ["Ok", "Err", "Some"].contains t.text then
    return ← construct infer t args expected
  match t.text with
  | "Path::new" | "PathBuf::new" | "PathBuf::from" | "OsString::new" | "OsString::from"
  | "OsStr::new" | "OsStr::from_bytes" | "OsString::from_vec" | ".as_os_str" | ".as_path"
  | ".to_path_buf" | ".to_os_string" | ".to_str" | ".into_vec" | ".into_os_string" =>
    pathOperation infer t args
  | ".kind" | ".raw_os_error" =>
    arity args 1 t
    let err ← inspectValue infer args[0]!
    requireAt (err.ty == .ioError || err.ty == .ioErrorRef) t.span "expected IOError or &IOError" "E_TYPE"
    if t.text == ".kind" then return emit .errorKind (.text .errorKind) #[err.term]
    return emit (.option .i32) (.text .rawError) #[err.term]
  | "Vec::new" | "Vec::with_capacity" =>
    arity args (if t.text == "Vec::new" then 0 else 1) t
    if args.isEmpty then return emit (.vec .u8) (.vector .u8)
    let n ← infer args[0]! (some .usize)
    return emit (.vec .u8) (.text .byteCapacity) #[n.term]
  | ".as_slice" | ".as_mut_slice" =>
    arity args 1 t
    let v ← borrow infer args[0]! (t.text == ".as_mut_slice")
    requireAt v.ty.byteSequence t.span "expected a byte vector" "E_TYPE"
    return v
  | "new" =>
    arity args 0 t
    return emit .string (.string "")
  | "!" =>
    arity args 1 t
    return emit .bool .not #[(← infer args[0]! (some .bool)).term]
  | "@negate" =>
    arity args 1 t
    if expected == some .i32 && args[0]!.head.number then
      let s := digits args[0]!.head.text
      requireAt (s.length < 10 || (s.length == 10 && s ≤ "2147483648"))
        t.span "I32 literal out of range" "E_TYPE"
      return emit .i32 .negate #[.op (.integer false s) #[]]
    if expected == some .i64 && args[0]!.head.number then
      let s := digits args[0]!.head.text
      requireAt (s.length < 19 || (s.length == 19 && s ≤ "9223372036854775808"))
        t.span "I64 literal out of range" "E_TYPE"
      return emit .i64 .negate #[.op (.integer false s) #[]]
    let v ← infer args[0]! expected
    unless ((scalar? v.ty).bind (SourceTyping.unary? .neg)).isSome do
      expect v.ty (some .int) t.span
    if let .real f := v.ty then
      unless args[0]!.head.floating do profile ctx t.span
      return emit v.ty (.realNeg f) #[v.term]
    if let .complex f := v.ty then
      profile ctx t.span
      return emit v.ty (.complexNeg f) #[v.term]
    return emit .int .negate #[v.term]
  | "@set" =>
    let l ← find args[0]!.head
    requireAt (l.mutable && l.ty != .string && !l.ty.affine) t.span "assignment requires a mutable scalar" "E_MUTABILITY"
    requireAt (!(← get).reserved.contains (.cell l.slot)) t.span "variable is already borrowed" "E_BORROW"
    let v ← infer args[1]! l.ty
    return emit .unit .setCell #[.localVar l.slot, v.term]
  | "f32_of_int" | "f64_of_int" =>
    arity args 1 t
    conversion ctx t
    let f := if t.text == "f32_of_int" then BinaryFloat.Format.binary32 else .binary64
    return emit (.real f) (.ofInt f) #[(← infer args[0]! (some .int)).term]
  | "floor_int" =>
    arity args 1 t
    conversion ctx t
    let x ← infer args[0]! none
    let .real f := x.ty | throw (problem "E_TYPE" "floor_int needs a represented real" t.span)
    return emit .int (.floor f) #[x.term]
  | "complex" =>
    arity args 2 t
    let hint := match expected with | some (.complex f) => some (Ty.real f) | _ => none
    let (re,im) ← if hint.isNone && args[0]!.head.floating && !args[1]!.head.floating then do
      let im ← infer args[1]! none
      pure (← infer args[0]! im.ty, im)
    else do
      let re ← infer args[0]! hint
      pure (re, ← infer args[1]! re.ty)
    let .real f := re.ty | throw (problem "E_TYPE" "complex needs two reals of one width" t.span)
    return emit (.complex f) (.complex f) #[re.term, im.term]
  | "real_part" | "imag_part" =>
    arity args 1 t
    let hint := match expected with | some (.real f) => some (Ty.complex f) | _ => none
    let z ← infer args[0]! hint
    let .complex f := z.ty | throw (problem "E_TYPE" "expected a complex scalar" t.span)
    return emit (.real f) (.component f (t.text == "imag_part")) #[z.term]
  | "int" =>
    arity args 1 t
    let hint := if ← natResult ctx maxDepth args[0]! then some Ty.nat else none
    let a ← infer args[0]! hint
    requireAt (a.ty == .nat || a.ty == .i32 || a.ty == .i64 || a.ty.unsigned) t.span "expected Nat or a fixed-width integer" "E_TYPE"
    return if a.ty == .nat || a.ty.unsigned then emit .int .cast #[a.term] else value .int a.term
  | "pair" =>
    arity args 2 t
    let a ← infer args[0]! none
    let b ← infer args[1]! none
    let element := do SourceTyping.pairElement? (← scalar? a.ty) (← scalar? b.ty)
    let some element := element
      | throw (problem "E_TYPE" "pair operands must independently infer the same Nat or Int type" t.span)
    return emit (.pair a.ty) (.pair (element == .nat)) #[a.term, b.term]
  | "pair_first" | "pair_second" =>
    arity args 1 t
    let v ← infer args[0]! none
    let .pair ty := v.ty | throw (problem "E_TYPE" "expected a Pair" t.span)
    return emit ty (.project (ty == .nat) (t.text == "pair_second")) #[v.term]
  | "&" | "&mut" =>
    arity args 1 t
    borrow infer args[0]! (t.text == "&mut")
  | "@vec" | "@filled" | ".to_vec" | "get" | ".get" | "len" | ".len" => sequence infer t args expected
  | ".slice" | "slice" | ".offset" | ".byte_len" | ".scalar_len" | ".is_boundary" | ".as_bytes"
  | "byte_len" | "scalar_len" | "is_boundary" | "from_bytes" | "as_bytes" =>
    textOp infer t args
  | "@subBytes" =>
    -- A range of bytes is a view of its owner. Only a borrow gives it a value.
    let owner := match args[0]? with
      | some (.atom name) => name.text
      | _ => "v"
    throw (problem "E_BORROW" s!"a byte range is a view of its owner; write `&` before it, as in `&{owner}[1..]`" t.span)
  | _ => throw (problem "E_NAME" s!"unsupported operation '{t.text}'" t.span)

end VastitasKernel.Effects.Audit
