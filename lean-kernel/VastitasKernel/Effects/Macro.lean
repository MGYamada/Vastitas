import VastitasKernel.Effects.Parser

set_option autoImplicit false

/-! Pattern languages are finite products of syntactic fragments with at
most one repeated suffix. Specificity compares all accepted arities. -/
namespace VastitasKernel.Effects.Macro

inductive Fragment where
  | tt | expr | ident | literal | stringLiteral
  deriving Inhabited, BEq

def Fragment.subset (a b : Fragment) : Bool :=
  a == b || match a, b with
    | .stringLiteral, .literal => true
    | .literal, .expr | .ident, .expr | .stringLiteral, .expr => true
    | .literal, .tt | .ident, .tt | .stringLiteral, .tt => true
    | _, _ => false

structure Param where
  name : String
  kind : Fragment
  deriving Inhabited

structure Decl where
  name : Tok
  isPublic : Bool
  fixed : Array Param
  indices : Std.TreeMap String Nat
  repeated : Option Param
  positive : Bool
  /-- A sole $(...:tt)* with no separator accepts the complete forest. -/
  forest : Bool
  body : Tokens
  deriving Inhabited

private def param (ts : Tokens) : Check Param := do
  ts.expect 0 "$"
  let name ← ts.name 1
  ts.expect 2 ":"
  let kind ← match ts.val 3 with
    | "ident" => pure Fragment.ident
    | "literal" => pure Fragment.literal
    | "string_literal" => pure Fragment.stringLiteral
    | "expr" => pure Fragment.expr
    | "tt" => pure Fragment.tt
    | _ => throw (problem "E_MACRO" "unknown fragment kind" (ts.token 3).span)
  return ⟨name.text, kind⟩

/-- Validate every placeholder, even for a declaration that never wins. -/
private def placeholders (d : Decl) (body : Tokens) (repeating : Bool) : Check Unit := do
  let mut skip := 0
  let mut used := false
  for t in body, i in [:body.size] do
    if i < skip || t.text != "$" then continue
    let n := body.token (i+1)
    if n.text == "(" then
      requireAt (!repeating && d.repeated.isSome) n.span "unexpected quote repetition" "E_MACRO"
      let e := body.after (i+1)
      let endPos := if body.val e == "," then e+1 else e
      requireAt (["*", "+"].contains (body.val endPos)) n.span "expected '*' or '+'" "E_MACRO"
      skip := endPos+1
    else if d.repeated.any (·.name == n.text) then used := true
    else if !d.indices.contains n.text then
      throw (problem "E_MACRO" "undeclared macro parameter" n.span)
  if repeating && !used then throw (problem "E_MACRO" "repetition needs a repeated parameter" body.site)

def declare (ts : Tokens) (isPublic : Bool) : Check Decl := do
  ts.expect 0 "macro"
  let name ← ts.name 1
  ts.expect 2 "("
  let e := ts.after 2
  ts.expect e "->"
  ts.expect (e+1) "expr"
  ts.expect (e+2) "{"
  ts.expect (e+3) "quote"
  ts.expect (e+4) "{"
  let body := ts.inside (e+4)
  requireAt (ts.after (e+4)+1 == ts.size && !body.isEmpty) name.span "expected a single nonempty quote"
  let spec := ts.inside 2
  let mut fixed : Array Param := #[]
  let mut indices : Std.TreeMap String Nat := {}
  let mut repeated := none
  let mut positive := false
  let mut forest := false
  let mut skip := 0
  for i in [:spec.size] do
    if i < skip then continue
    spec.expect i "$"
    if spec.val (i+1) == "(" then
      let endPos := spec.after (i+1)
      let comma := spec.val endPos == ","
      let last := endPos + (if comma then 1 else 0)
      positive := spec.val last == "+"
      requireAt (last+1 == spec.size && (positive || spec.val last == "*"))
        (spec.token i).span "only a final '*' or '+' repetition is allowed" "E_MACRO"
      let raw := spec.inside (i+1)
      let leading := raw.val 0 == ","
      let raw := if leading then raw.rest 1 else raw
      let p ← param raw
      requireAt (raw.size == 4 && (!indices.contains p.name)) raw.site "invalid repeated parameter" "E_MACRO"
      forest := !leading && !comma
      requireAt ((!forest || (fixed.isEmpty && p.kind == .tt)) &&
          (!leading || (!fixed.isEmpty && spec.val (i-1) != "," && !comma)))
        raw.site "use comma separation or a single repeated tt" "E_MACRO"
      repeated := some p
      break
    let p ← param (spec.slice i (i+4))
    requireAt ((!indices.contains p.name)) (spec.token (i+1)).span "duplicate macro parameter" "E_MACRO"
    indices := indices.insert p.name fixed.size
    fixed := fixed.push p
    skip := i+4
    if skip < spec.size then
      if spec.val skip == "," then skip := skip+1
      else requireAt (spec.val skip == "$" && spec.val (skip+1) == "(" &&
        (spec.inside (skip+1)).val 0 == ",") (spec.token skip).span "missing parameter separator"
  let d := Decl.mk name isPublic fixed indices repeated positive forest body
  placeholders d body false
  for t in body, i in [:body.size] do
    if t.text == "$" && body.val (i+1) == "(" then placeholders d (body.inside (i+1)) true
  return d

structure Arg where
  raw : Tokens
  expression : Bool
  deriving Inhabited

private def accepts (f : Fragment) (arg : Arg) : Bool :=
  let t := arg.raw.token 0
  match f with
  | .expr => arg.expression
  | .tt => t.size == arg.raw.size
  | .ident => arg.raw.size == 1 && binding t.text
  | .literal => arg.raw.size == 1 && t.literal
  | .stringLiteral => arg.raw.size == 1 && t.string

def Decl.minimum (d : Decl) : Nat := d.fixed.size + (if d.positive then 1 else 0)

def Decl.atIndex (d : Decl) (i : Nat) : Option Fragment :=
  (d.fixed[i]?.or d.repeated).map (·.kind)

def Decl.subset (p q : Decl) : Bool := Id.run do
  if q.forest then return p.minimum ≥ q.minimum
  if p.forest || p.minimum < q.minimum then return false
  for i in [:p.minimum] do
    let some f := p.atIndex i | return false
    unless (q.atIndex i).any (f.subset ·) do return false
  if let some f := p.repeated then return q.repeated.any (f.kind.subset ·.kind)
  return true

private def matchesArgs (p : Decl) (args : Option (Array Arg)) (raw : Tokens) : Bool := Id.run do
  if p.forest then return !p.positive || !raw.isEmpty
  let some args := args | return false
  if args.size < p.minimum then return false
  for a in args, i in [:args.size] do
    unless (p.atIndex i).any (accepts · a) do return false
  return true

def select (ds : Array Decl) (raw : Tokens) (site : Span) : Check (Decl × Array Tokens) := do
  requireAt (ds.size * (raw.size+1) ≤ Limits.elaborationWork) site "macro dispatch work limit" "E_LIMIT"
  let mut args := none
  if ds.any (fun d => !d.forest) then
    -- A stand-alone comma is one token tree. A forest never needs
    -- expression parsing, even if it contains a long operator chain.
    let parts : Check (Array Tokens) := if raw.size == 1 && raw.val 0 == "," then .ok #[raw] else raw.comma
    if let .ok parts := parts then
      let needsExpr := ds.any fun d =>
        d.fixed.any (·.kind == .expr) || d.repeated.any (·.kind == .expr)
      let mut values := #[]
      for part in parts do
        let mut expression := false
        if needsExpr then
          let parsed := Parse.expr maxDepth part
          if let .error d := parsed then
            if d.code == "E_LIMIT" then throw d
          expression := parsed.isOk
        values := values.push (Arg.mk part expression)
      args := some values
  let candidates := ds.filter (matchesArgs · args raw)
  let some first := candidates[0]? | throw (problem "E_MACRO" "no matching macro declaration" site)
  let mut best := first
  for d in candidates do
    if d.subset best then best := d
  for d in candidates do
    if d.name.span != best.name.span && (!best.subset d || d.subset best) then
      throw { problem "E_MACRO" "ambiguous macro declarations" site with
        notes := [⟨"candidate", best.name.span⟩, ⟨"candidate", d.name.span⟩] }
  if best.forest then return (best, raw.top.map fun i => raw.slice i (raw.after i))
  return (best, (args.getD #[]).map (·.raw))

/-- Bytes and token count are charged before concatenating a splice. -/
structure Expansion where
  tokens : Tokens := #[]
  bytes : Nat := 0
  work : Nat := 0

private def emit (out : Expansion) (t : Tok) : Check Expansion := do
  let bytes := out.bytes + t.text.utf8ByteSize
  requireAt (out.tokens.size < tokenLimit && bytes ≤ Limits.elaborationWork)
    t.span "macro expansion size exceeded" "E_LIMIT"
  return { out with tokens := out.tokens.push t, bytes, work := out.work+1 }

private def splice (out : Expansion) (arg : Tokens) (kind : Fragment) (gap : Bool) :
    Check Expansion := do
  let mut out := out
  let bracket := kind == .expr && arg.size > 1 && arg.after 0 != arg.size
  if bracket then out ← emit out { text := "(", span := arg.site, gap, hidden := true }
  for t in arg, i in [:arg.size] do
    out ← emit out (if i == 0 then { t with gap } else t)
  if bracket then out ← emit out { text := ")", span := arg.site, hidden := true }
  return out

private def template (d : Decl) (args : Array Tokens) (mark : Nat) :
    Nat → Expansion → Tokens → Option Nat → Check Expansion
  | 0, _, ts, _ => .error (problem "E_MACRO" "nested quote repetition" ts.site)
  | fuel+1, start, ts, iteration => do
    let mut out := start
    let mut skip := 0
    for t in ts, i in [:ts.size] do
      if i < skip then continue
      if t.text != "$" then
        out ← emit out { t with mark }
        continue
      let n := ts.token (i+1)
      if n.text == "(" then
        let j := ts.after (i+1)
        let comma := ts.val j == ","
        let op := j + (if comma then 1 else 0)
        skip := op + 1
        if ts.val op == "+" && args.size == d.fixed.size then
          throw (problem "E_MACRO" "empty one-or-more substitution" n.span)
        let inside := ts.inside (i+1)
        requireAt (inside.size * (args.size - d.fixed.size) ≤ Limits.elaborationWork)
          n.span "macro repetition work exceeded" "E_LIMIT"
        for k in [d.fixed.size:args.size] do
          if comma && k > d.fixed.size then out ← emit out { ts.token j with mark }
          out ← template d args mark fuel out inside (some k)
      else
        skip := i+2
        if let some j := d.indices[n.text]? then
          let some arg := args[j]? | throw (problem "E_MACRO" "missing argument" n.span)
          out ← splice out arg d.fixed[j]!.kind t.gap
        else
          let some p := d.repeated | throw (problem "E_MACRO" "unknown substitution" n.span)
          let beginAt := iteration.getD d.fixed.size
          let stopAt := (iteration.map (·+1)).getD args.size
          for j in [beginAt:stopAt] do
            if iteration.isNone && !d.forest && j > d.fixed.size then
              out ← emit out { t with text := ",", gap := false, mark }
            let gap := if j == d.fixed.size then t.gap
              else if d.forest then t.gap || (args[j]!.token 0).gap
              else if iteration.isSome then t.gap else (args[j]!.token 0).gap
            out ← splice out args[j]! p.kind gap
    return out

def expand (d : Decl) (args : Array Tokens) (mark : Nat) : Check Expansion := do
  let out ← template d args mark 2 {} d.body none
  let tokens ← out.tokens.group
  return { out with tokens }

/-- Token trees that stand for a `tt`: an operand, a name, a type, an operator
and a separator. -/
private def trees : List (List String) :=
  [["0"], ["sample"], ["Int"], ["-"], [","], ["(", "0", ")"], ["{", "0", "}"]]

/-- Syntax audit even for an uncalled or nonwinning declaration. Use
representative fragments, not executable specialization keys. The syntax of a
template can depend on a `tt`, and every expansion is parsed again. So reject
only when each tree meets the same error in the text of the template. -/
def audit (d : Decl) : Check Unit := do
  let attempt := fun (tree : List String) => show Check Unit from do
    let sample := fun p : Param =>
      let words := match p.kind with
        | .stringLiteral => ["\"\""]
        | .ident => ["sample"]
        | .tt => tree
        | _ => ["0"]
      words.toArray.map fun text => { d.name with text }
    let args := d.fixed.map sample
    let args := match d.repeated with | some p => args.push (sample p) | none => args
    let out ← expand d args 1
    discard <| (Parse.expr maxDepth out.tokens).mapError fun e =>
      if e.code == "E_PARSE" then { e with code := "E_MACRO", message := "invalid quote: " ++ e.message }
      else e
  let .error first := attempt ["0"] | return
  if first.code == "E_LIMIT" || !(d.fixed ++ d.repeated.toArray).any (·.kind == .tt) then throw first
  if first.span == d.name.span then return
  for tree in trees.drop 1 do
    let .error e := attempt tree | return
    if e.code == "E_LIMIT" then throw e
    if e.span != first.span || e.message != first.message then return
  throw first

end VastitasKernel.Effects.Macro
