import VastitasKernel.Effects.Syntax

set_option autoImplicit false

/-! Expressions before name resolution. A macro argument includes the
original token sequence, so neither parsing a fragment nor selecting a
pattern expands nested macro invocations. -/
namespace VastitasKernel.Effects

structure Binder where
  name : Tok
  annotation : Option Ty := none
  mutable : Bool := false
  deriving Inhabited

inductive Pattern where
  | var (name : Tok)
  | alt (name : Tok) (inner : Option Pattern)
  deriving Inhabited

inductive Piece where
  | text (value : String)
  | field (index width : Nat) (binary : Bool) (span : Span)
  deriving Inhabited, Repr

inductive Expr where
  | atom (t : Tok)
  | call (name : Tok) (args : Array Expr) (typeArgs : Array Ty := #[])
  | invoke (name : Tok) (raw : Tokens)
  | callback (start : Tok) (signature : Tokens) (body : Expr)
  | line (name : Tok) (pieces : Array Piece) (values : Array Expr)
  | block (openToken : Tok) (items : Array (Option Binder × Expr)) (tail : Expr)
  | cases (start : Tok) (scrutinee : Expr) (arms : Array (Pattern × Expr))
  deriving Inhabited

def Expr.head : Expr → Tok
  | .atom t | .line t .. | .call t .. | .invoke t .. | .callback t .. | .block t .. | .cases t .. => t

def maxDepth := 128

namespace Parse

def path (ts : Tokens) : Check Tok := do
  let t := ts.token 0
  requireAt (ts.size % 2 == 1) t.span "expected a qualified name"
  let mut result := ""
  for p in ts, i in [:ts.size] do
    if i % 2 == 0 then
      requireAt (identifier p.text && (!strictKeywords.contains p.text || p.text == "generic") &&
        p.text != "_" &&
        !p.text.startsWith "__vastitas_") p.span "expected an identifier"
    else requireAt (p.text == "::") p.span "expected '::' in a path"
    result := result ++ p.text
  return { t with text := result }

def pattern : Nat → Tokens → Check Pattern
  | 0, ts => .error (problem "E_LIMIT" "pattern nesting limit exceeded" ts.site)
  | fuel+1, ts => do
    if ts.size == 1 && ["true", "false"].contains (ts.val 0) then return .alt (ts.token 0) none
    if (ts.token 0).literal || (ts.val 0 == "-" && (ts.token 1).literal) then
      .error (problem "E_UNSUPPORTED" "a pattern cannot be a number or a string; compare with `==` in an `if`" ts.site)
    if ts.size == 1 && (ts.val 0 == "_" || binding (ts.val 0) && !(ts.val 0).front.isUpper) then
      return .var (ts.token 0)
    if let some i := ts.find "(" then
      requireAt (ts.after i == ts.size) ts.site "unexpected tokens after a pattern"
      return .alt (← path (ts.slice 0 i)) (some (← pattern fuel (ts.inside i)))
    return .alt (← path ts) none

private def precedence : String → Nat
  | "||" => 1
  | "&&" => 2
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => 3
  | "+" | "-" => 4
  | "*" | "/" => 5
  | _ => 0

private def control (ts : Tokens) (i : Nat) : Bool :=
  ["if", "fn", "for"].contains (ts.val i) ||
    (ts.val i == "float" && ts.val (i+1) == "NativeFast") ||
    (ts.val i == "match" && ts.val (i+1) != "::" && (i == 0 || ts.val (i-1) != "::"))

private def prefixPosition (s : String) : Bool :=
  precedence s > 0 || ["!", "&", "mut"].contains s

/-- Find the first body and the end of a control expression. A block
may itself be the subject of a match. Operators in the subject and
angle brackets in a callback signature belong to that operand. -/
private def bounds (ts : Tokens) : Nat → Nat → Check (Nat × Nat)
  | 0, start => .error (problem "E_LIMIT" "control expression nesting limit exceeded" (ts.token start).span)
  | fuel+1, start => do
    let kind := ts.val start
    let mut after := start + 1
    let mut operand := true
    for i in [start+1:ts.size] do
      if i < after then continue
      let s := ts.val i
      after := ts.after i
      if kind == "fn" then
        if s == "{" && ts.val (i-1) != "!" then return (i, after)
        continue
      if s == "{" && !operand then
        if kind != "if" || ts.val after != "else" then return (i, after)
        if ts.val (after+1) == "if" then
          return (i, (← bounds ts fuel (after+1)).2)
        ts.expect (after+1) "{"
        return (i, ts.after (after+1))
      if kind == "for" && ["in", "..", "..="].contains s then
        -- Either bound can itself begin with a block or a conditional.
        operand := true
      else if operand && control ts i then
        after := (← bounds ts fuel i).2
        operand := false
      else operand := prefixPosition s
    throw (problem "E_PARSE" "missing expression body" (ts.token start).span)

/-- The rightmost weakest infix operator. Angle brackets immediately
following a path separator enclose explicit type arguments. -/
private def infixAt (ts : Tokens) (fuel : Nat) : Check (Option Nat) := do
  let mut best := none
  let mut low := 6
  let mut depth := 0
  let mut unary := true
  let mut comparison := false
  let mut after := 0
  for i in ts.top do
    if i < after then continue
    let s := ts.val i
    if s == "<" && (depth > 0 || (i > 0 && ts.val (i-1) == "::")) then
      depth := depth + 1
      continue
    if depth > 0 then
      if s == ">" then depth := depth - 1
      continue
    if unary && control ts i then
      after := (← bounds ts fuel i).2
      unary := false
      continue
    let p := precedence s
    if p > 0 && !unary then
      if p == 3 && comparison then
        throw (problem "E_PARSE" "comparisons cannot be chained" (ts.token i).span)
      if p ≤ 3 then comparison := p == 3
      if p ≤ low then
        low := p
        best := some i
    unary := prefixPosition s
  requireAt (depth == 0) ts.site "unclosed type arguments"
  return best

/-- Whether a branch or an arm of the last expression has a value. The ordinary
parser ends an `if` before `-` by the same rule. Read the tokens, so that a
nested block is not parsed again at every level. -/
private def valued : Nat → Tokens → Bool
  | 0, _ => true
  | fuel+1, ts =>
    let tops := ts.top
    let block := fun i =>
      let inner := ts.inside i
      if (inner.find "=>").isNone then valued fuel inner
      else match inner.comma with
        | .error _ => true
        | .ok arms => arms.any fun arm => (arm.find "=>").any fun at_ => valued fuel (arm.rest (at_+1))
    match tops.back? with
    | none => false
    | some i =>
      if ts.val i == ";" then false
      else if ts.val i == "(" then
        -- The literal `()`, and not the arguments of a call.
        !(ts.inside i).isEmpty || !(i == 0 || [";", "}"].contains (ts.val (i-1)))
      else if ts.val i != "{" then true
      else block i || tops.any fun j => ts.val j == "{" && ts.val (ts.after j) == "else" && block j

/-- A nonempty, single expression inside brackets indexes the preceding
result. Empty brackets or an argument separator start a vector instead.
Commas inside calls and explicit type arguments belong to the expression. -/
private def continuesControl (ts : Tokens) (start stop : Nat) : Check Bool := do
  let next := ts.val stop
  -- Without a value the statement ends here, and `-` begins the next one.
  if next == "-" && !valued maxDepth (ts.slice start stop) then return false
  if next != "[" then return precedence next > 0 || [".", "?"].contains next
  let inside := ts.inside stop
  if inside.isEmpty || inside.val (inside.size - 1) == "," then return false
  return (← inside.comma).size == 1

private def binder (ts : Tokens) : Check Binder := do
  let mutable := ts.val 1 == "mut"
  let i := if mutable then 2 else 1
  let name ← ts.name i true
  if ts.size == i+1 then return { name, mutable }
  ts.expect (i+1) ":"
  return { name, mutable, annotation := some (← Ty.parse Limits.typeNesting (ts.rest (i+2))) }

private def callee (ts : Tokens) : Check (Tok × Array Ty) := do
  if let some i := ts.find "<" then
    requireAt (i > 1 && ts.val (i-1) == "::" && ts.val (ts.size-1) == ">")
      ts.site "expected explicit type arguments after '::'"
    let args ← (ts.slice (i+1) (ts.size-1)).comma true
    requireAt (!args.isEmpty) ts.site "empty type arguments"
    return (← path (ts.slice 0 (i-1)), ← args.mapM (Ty.parse Limits.typeNesting))
  return (← path ts, #[])

/-- The evidence that a loop ends belongs to the ordinary function bodies. A
function is read here when it uses a macro or IO, or names such a function. -/
private def noLoop (word : String) : String :=
  s!"a function with macros or IO has no `{word}`; write `for _ in 0..bound \{ if done \{ break; } … }`, " ++
    "or move the loop to a function without macros and IO"

def expr : Nat → Tokens → Check Expr
  | 0, ts => .error (problem "E_LIMIT" "expression nesting limit exceeded" ts.site)
  | fuel+1, ts => do
    let first := ts.token 0
    let atEnd := fun (i : Nat) => ts.after i == ts.size
    requireAt (!ts.isEmpty) first.span "expected an expression"
    let ctl ← if control ts 0 then some <$> bounds ts fuel 0 else pure none
    let complete := ctl.any (·.2 == ts.size)
    if ["while", "loop"].contains first.text then
      throw (problem "E_UNSUPPORTED" (noLoop first.text) first.span)
    if complete && first.text == "fn" then
      ts.expect 1 "("
      ts.expect (ts.after 1) "->"
      let some (start, _) := ctl | throw (problem "E_PARSE" "missing callback body" first.span)
      -- A callback is still an expression fragment when a macro drops it.
      -- Parse its body here and pass that same tree to the declaration checker.
      return .callback first (ts.slice 1 start) (← expr fuel (ts.rest start))
    if ts.size == 1 && first.literal then
      if first.string then discard first.readString
      return .atom first
    if first.text == "{" && atEnd 0 then
      let body := ts.inside 0
      let mut start := 0
      let mut items := #[]
      for i in body.top do
        if i < start then continue
        if i == start && control body i && body.val i != "fn" then
          let (_, stop) ← bounds body fuel i
          -- Only a statement can start with a range loop. The other
          -- blocks can also be operands, including before an index.
          if stop < body.size && body.val stop != ";" &&
              (body.val i == "for" || !(← continuesControl body i stop)) then
            items := items.push (none, ← expr fuel (body.slice i stop))
            start := stop
            continue
        if body.val i != ";" then continue
        let stmt := body.slice start i
        start := i+1
        if stmt.val 0 == "let" then
          let some eq := stmt.find "=" | throw (problem "E_PARSE" "expected '=' after a binding" stmt.site)
          items := items.push (some (← binder (stmt.slice 0 eq)), ← expr fuel (stmt.rest (eq+1)))
        else if stmt.size == 1 && ["break", "continue"].contains (stmt.val 0) then
          items := items.push (none, .call {stmt.token 0 with text := "@" ++ stmt.val 0} #[])
        else if stmt.val 1 == "=" then
          let name ← stmt.name 0
          items := items.push (none, .call {name with text := "@set"} #[.atom name, ← expr fuel (stmt.rest 2)])
        else items := items.push (none, ← expr fuel stmt)
      let tail ← if start == body.size then pure (Expr.atom { first with text := "()" })
        else expr fuel (body.rest start)
      return .block first items tail
    if let some (start, _) := ctl.filter (·.2 == ts.size) then
      if first.text == "float" then
        ts.expect 2 "{"
        return .call {first with text := "@float"} #[← expr fuel (ts.rest 2)]
      if first.text == "for" then
        let index ← ts.name 1 true
        ts.expect 2 "in"
        let some pos := ts.top.find? (fun i => i < start && ["..", "..="].contains (ts.val i))
          | throw (problem "E_PARSE" "expected a bounded range after 'in'" first.span)
        let op := if ts.val pos == ".." then "@range" else "@rangeClosed"
        return .call {first with text := op} #[.atom index, ← expr fuel (ts.slice 3 pos),
          ← expr fuel (ts.slice (pos+1) start), ← expr fuel (ts.rest start)]
      let value ← expr fuel (ts.slice 1 start)
      if first.text == "if" then
        let stop := ts.after start
        if stop == ts.size then
          return .call first #[value, ← expr fuel (ts.rest start), .atom {first with text := "()"}]
        ts.expect stop "else"
        requireAt (["{", "if"].contains (ts.val (stop+1))) first.span "expected an else body"
        return .call first #[value, ← expr fuel (ts.slice start stop), ← expr fuel (ts.rest (stop+1))]
      requireAt (atEnd start) first.span "unexpected tokens after match"
      let mut arms := #[]
      for raw in ← (ts.inside start).comma do
        let some arrow := raw.find "=>" | throw (problem "E_PARSE" "expected '=>' in match arm" raw.site)
        arms := arms.push (← pattern fuel (raw.slice 0 arrow), ← expr fuel (raw.rest (arrow+1)))
      requireAt (!arms.isEmpty) first.span "empty match"
      return .cases first value arms
    if let some i ← infixAt ts fuel then
      requireAt (i+1 < ts.size) (ts.token i).span s!"expected an expression after '{ts.val i}'"
      return .call (ts.token i) #[← expr fuel (ts.slice 0 i), ← expr fuel (ts.rest (i+1))]
    if ["-", "!", "&"].contains first.text then
      let mutRef := first.text == "&" && ts.val 1 == "mut"
      let op := if mutRef then "&mut" else if first.text == "-" then "@negate" else first.text
      return .call { first with text := op } #[← expr fuel (ts.rest (if mutRef then 2 else 1))]
    let i := ts.top.back?.getD 0
    let last := ts.token i
    if last.text == "?" then
      return .call last #[← expr fuel (ts.slice 0 i)]
    if last.text == "[" then
      let part := ts.inside i
      if i > 0 then
        if let some sep := part.find ".." then
          let lo ← if sep == 0 then pure (Expr.atom {last with text := "0"})
            else expr fuel (part.slice 0 sep)
          let mut args := #[← expr fuel (ts.slice 0 i), lo]
          if sep+1 < part.size then args := args.push (← expr fuel (part.rest (sep+1)))
          return .call {last with text := "@subBytes"} args
        return .call { last with text := ".get" } #[← expr fuel (ts.slice 0 i), ← expr fuel (ts.inside i)]
      if let some sep := part.find ";" then
        return .call {last with text := "@filled"} #[← expr fuel (part.slice 0 sep), ← expr fuel (part.rest (sep+1))]
      return .call { last with text := "@vec" } (← (← (ts.inside i).comma).mapM (expr fuel))
    if last.text == "(" then
      if i == 0 then
        if ts.size == 2 then return .atom { first with text := "()" }
        return ← expr fuel (ts.inside i)
      if ts.val (i-1) == "!" then return .invoke (← path (ts.slice 0 (i-1))) (ts.inside i)
      let args ← (← (ts.inside i).comma).mapM (expr fuel)
      if i ≥ 3 && ts.val (i-2) == "." then
        let name ← path (ts.slice (i-1) i)
        return .call { name with text := "." ++ name.text } (#[← expr fuel (ts.slice 0 (i-2))] ++ args)
      let (name, types) ← callee (ts.slice 0 i)
      return .call name args types
    if i ≥ 2 && ts.val (i-1) == "." then
      let name ← path (ts.rest i)
      return .call { name with text := "." ++ name.text } #[← expr fuel (ts.slice 0 (i-1))]
    return .atom (← path ts)

end Parse
end VastitasKernel.Effects
