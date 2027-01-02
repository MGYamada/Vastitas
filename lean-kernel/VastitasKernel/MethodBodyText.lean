import VastitasKernel.SourceText
import VastitasKernel.Keywords
import VastitasKernel.JsonDecode
import VastitasKernel.IndexedFunctionSource

set_option autoImplicit false

/-! Check named function and family method syntax against the original tokens.
The authority checker has already typed the decoded body. Consume the physical
tokens in order, checking spans, operator precedence and the parentheses erased
by the frontend. The reader holds one lookahead token. -/
namespace VastitasKernel.MethodBodyText
open SourceText Indexed FunctionSource

private structure Stream where
  last : Token
  ahead : Option (String × Token) := none
  -- The innermost policy wins. A literal zero restores ordinary division.
  policies : List (String × Bool) := []
  -- Inside the body of a loop, outside a function value.
  inLoop : Bool := false
  /-- Stream names are reserved throughout their callback body. A plan
  belongs only to the outer block of a function returning StdIO. -/
  entry : FunctionSource.Entry := .direct
  plan : Option ActionPlan := none
  /-- The `[` that follows a conditional statement with every arm or a
  floating-point statement. -/
  afterControl : Option Span := none

private abbrev Parser := ReaderT File (EStateM String Stream)

/-- The end of a number whose first digits run from `start` to `stop`. A point
or an exponent makes it a floating-point literal. In `0..n` the points belong
to the range. -/
private def number (s : ManifestMetadata.Reader) (start stop : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let exponent (marks : List Char) (p : String.Pos.Raw) := Id.run do
    unless (s.peek p).any marks.contains do return p
    let next := s.next p
    return s.skip Char.isDigit (if (s.peek next).any ['+','-'].contains then s.next next else next)
  if s.extract start stop == "0" && (s.peek stop).any ['x','X'].contains then
    return exponent ['p','P'] (s.skip (fun c => c.isHexDigit || c == '.') (s.next stop))
  let point := s.peek stop == some '.' && s.peek (s.next stop) != some '.'
  return exponent ['e','E'] (if point then s.skip Char.isDigit (s.next stop) else stop)

private def look : Parser (String × Token) := do
  let state ← get
  if let some pair := state.ahead then return pair
  let f ← read
  let .ok t := f.next state.last.after | throw "expected another token in family method"
  set {state with ahead := some ("", t)}
  let pair ← match t.kind with
    | .word name => pure (name, t)
    | .separator => pure ("::", t)
    -- A string literal is its text with the two quotes. No other token
    -- begins with a quote.
    | .opaque => pure (f.input.extract ⟨t.span.start - f.base⟩ t.after.pos, t)
    | .symbol ch => do
      if ch.isDigit then
        let first : String.Pos.Raw := ⟨t.span.start - f.base⟩
        let stop := number f.input first (f.input.skip Char.isDigit t.after.pos)
        let suffix := f.input.peek stop
        -- `0..n` is a range. The first point does not belong to the number.
        if suffix.any (fun ch => ch.isAlpha || ch == '_' || ch == '.') &&
            !(suffix == some '.' && f.input.peek (f.input.next stop) == some '.') then
          throw "unexpected suffix on a method integer"
        let after := t.after.ascii (stop.byteIdx - t.after.pos.byteIdx)
        pure (f.input.extract first stop, {t with after, span := {t.span with «end» := f.base + stop.byteIdx}})
      else pure (String.singleton ch, t)
    | _ => throw "unexpected token in family method"
  set {state with ahead := some pair}
  return pair

private def peek : Parser String := do return (← look).1
private def here : Parser Span := do return (← look).2.span

private def takeText (s : String) : Parser Unit := do
  let (found, t) ← look
  unless found == s do throw "function token differs from its source"
  modify fun s => {s with last := t, ahead := none}

private def spell (tokens : List String) : Parser Unit :=
  tokens.forM takeText

private def optional (s : String) : Parser Bool := do
  if (← peek) == s then
    takeText s
    return true
  return false

private def sameSpan (first expected : Span) : Parser Unit := do
  unless {first with «end» := (← get).last.span.end} == expected do
    throw "function node span differs from its source"

private def separated {α : Type} (items : List α) (check : α → Parser Unit)
    (endToken : String) (trailing := true) : Parser Unit := do
  for (item, i) in items.zipIdx do
    if i != 0 then takeText ","
    check item
  if trailing && !items.isEmpty then discard <| optional ","
  takeText endToken

private def identifier (name : String) (allowGeneric := false) : Parser Unit := do
  if let .fromFn out err := (← get).entry then
    if out == some name || err == some name then
      throw "a standard stream parameter cannot be rebound or used as data"
  unless (name.toList.head?.any fun ch => ch.isAlpha || ch == '_') &&
      (!strictKeywords.contains name || (allowGeneric && name == "generic")) do
    throw "invalid identifier in family method"
  takeText name

private def path (parts : List String) : Parser Unit := do
  if parts.isEmpty then throw "empty method path"
  for (part, i) in parts.zipIdx do
    if i != 0 then takeText "::"
    identifier part true

private def reference (p : Source.Path) : Parser Unit := do
  let start ← here
  path p.path
  sameSpan start p.span

private def endpoint (p : Source.Path) : Parser Unit := do
  let start ← here
  let mut depth := 0
  let mut first := true
  for part in p.path do
    if !first then takeText "::"
    if part == "T<>" then
      if first then throw "a Monad endpoint requires a qualified T"
      takeText "T"
      takeText "<"
      depth := depth + 1
      first := true
    else
      identifier part true
      first := false
  if first then throw "missing Hom endpoint"
  for _ in [:depth] do takeText ">"
  sameSpan start p.span

private def decimal (expected : String) : Parser Unit := do
  let digits ← peek
  unless !digits.isEmpty && digits.all Char.isDigit do throw "expected a decimal in family method"
  let trimmed := (digits.dropWhile (· == '0')).toString
  unless (if trimmed.isEmpty then "0" else trimmed) == expected do throw "method integer differs from its source"
  takeText digits

private def rawIndex : RawIndex → Parser Unit
  | .name name => identifier name
  | .base ring => do
    spell ["Base", "("]
    path (JsonDecode.splitPath ring)
    takeText ")"

private def twoArgs (name : String) (a b : Parser Unit) : Parser Unit := do
  spell [name, "<"]
  a
  takeText ","
  b
  takeText ">"

private def pureType : Core.PureType → Parser Unit
  | .nat => takeText "Nat"
  | .int => takeText "Int"
  | .bool => takeText "Bool"
  | .unit => takeText "Unit"
  | .pair elem => spell ["Pair", "<", (match elem with | .nat => "Nat" | .int => "Int"), ">"]
  | .real format => spell [format.label, "<", "RR", ">"]
  | .complex format => spell [format.label, "<", "CC", ">"]
  | .option payload => do
    spell ["Option", "<"]
    pureType payload
    takeText ">"
  | .vec element => spell ["Vec", "<", element.label, ">"]
  | .fixed kind => takeText kind.label
  | .code kind => takeText kind.label
  | .result value error => do
    spell ["Result", "<"]
    pureType value
    takeText ","
    pureType error
    takeText ">"
  | .ioError => takeText "IOError"
  | .string => takeText "String"

private def dataType : Source.DataType → Parser Unit
  | .pure type => pureType type
  | .legacy (.named name) => identifier name
  | .legacy (.point a b) => twoArgs "Point" (rawIndex a) (rawIndex b)
  | .legacy (.morphism a b) => twoArgs "Morphism" (rawIndex a) (rawIndex b)
  | .legacy (.pointed setting base) => twoArgs "Pointed" (identifier setting) (path (JsonDecode.splitPath base))
  | .object obj => twoArgs "Object" (reference obj.domain) (reference obj.marker)
  | .finiteHom cat src dst => do
    spell ["Hom", "<"]
    reference cat
    takeText ","
    endpoint src
    takeText ","
    endpoint dst
    takeText ">"
  | .application family args => do
    reference family
    takeText "<"
    separated args (fun | .name p => reference p | .natural n => decimal (toString n)) ">"
  | .legacy (.pair _) | .inferredPackage => throw "unexpected method type annotation"

private def signature : Nat → SignatureSyntax → Parser Unit
  | 0, _ => throw "method function type nesting limit"
  | _, .data t => dataType t
  | fuel + 1, .function params result => do
    takeText "Fn"
    takeText "<"
    if ← optional "(" then separated params.toList (signature fuel) ")"
    else
      let [single] := params.toList | throw "expected grouped function parameters"
      signature fuel single
    takeText ","
    signature fuel result
    takeText ">"

private def fnType : FnType → Parser Unit
  | .data t => dataType t
  | .function s => signature Limits.sourceNesting s

private def parameter (p : Param) : Parser Unit := do
  let start ← here
  identifier p.name
  takeText ":"
  fnType p.type
  sameSpan start p.span

/-- For a binary expression or invocation, leading parentheses belonging to
the first operand start at that operand's claimed span. The recursive match
checks that span against the tokens the operand actually consumed. -/
private def openings : Nat → Option Nat → Parser Nat
  | 0, _ => throw "method grouping nesting limit"
  | fuel + 1, operandStart => do
    let next ← here
    if operandStart.any (· ≤ next.start) then return 0
    unless ← optional "(" do return 0
    return (← openings fuel operandStart) + 1

/-- Parenthesizing the name of a direct call does not make it an invocation. -/
private def remainingGroups : Nat → Parser Nat
  | 0 => return 0
  | n + 1 => do
    if ← optional ")" then remainingGroups n else return n + 1

private def precedence : String → Option Nat
  | "||" => some 1 | "&&" => some 3
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => some 5
  | "+" | "-" => some 9 | "*" | "/" => some 11
  | _ => none

private def operator (op : String) : Parser Unit := do
  let start ← here
  for ch in op.toList do takeText (String.singleton ch)
  unless start.start + op.utf8ByteSize == (← get).last.span.end do throw "spaced method operator"

private def withPolicies (policies : List (String × Bool)) (body : Parser Unit) : Parser Unit := do
  let outer := (← get).policies
  modify fun s => {s with policies}
  body
  modify fun s => {s with policies := outer}

private def withLoop (inLoop : Bool) (body : Parser Unit) : Parser Unit := do
  let outer := (← get).inLoop
  modify fun s => {s with inLoop}
  body
  modify fun s => {s with inLoop := outer}

private def controls (word : String) : Bool := word == "break" || word == "continue"

/-- `match` is a name in an ordinary function. Only `as` can follow a name
directly, so another word or a number begins the subject of a `match`. -/
private def operandWord (word : String) : Bool :=
  word != "as" && word.toList.head?.any fun ch => ch.isAlphanum || ch == '_'

/-- The text of a pattern. `None`, `Some`, `Ok` and `Err` are constructors
here, so a binding has none of these names. -/
private def pattern (p : Pattern) : Parser Unit := do
  let start ← here
  match p with
  | .bind name _ =>
    if ["None", "Some", "Ok", "Err"].contains name then throw "a pattern cannot bind the name of a constructor"
    identifier name
  | .boolean value _ => takeText (if value then "true" else "false")
  | .absent _ => takeText "None"
  | .present payload _ =>
    spell ["Some", "("]
    pattern payload
    takeText ")"
  | .success payload _ =>
    spell ["Ok", "("]
    pattern payload
    takeText ")"
  | .failure payload _ =>
    spell ["Err", "("]
    pattern payload
    takeText ")"
  | .plainFault name _ => path ["IOError", name]
  | .fault name payload _ =>
    path ["IOError", name]
    takeText "("
    pattern payload
    takeText ")"
  sameSpan start p.span

/-- A generated policy binding cannot be read by spelling its internal name. -/
private def variableName (name : String) : Parser Unit := do
  if (← get).policies.any (·.1 == name) then throw "unexpected reference to a division policy"
  identifier name

/-- Replay the one synthetic let against the signed integer or binding in
the header. The boolean is true exactly when slash uses the library call. -/
private def policyHeader (stmt : Stmt) : Parser (String × Bool) := do
  let start ← here
  takeText "newmath"
  let .letE name annotation value header := stmt
    | throw "expected a division policy binding"
  let some key := divisionPolicyKey? name annotation value header
    | throw "invalid division policy binding"
  let first ← here
  let arg ← match key with
    | .unary "-" x _ => takeText "-"; pure x
    | x => pure x
  let place ← here
  let active ← match arg with
    | .integer n _ => decimal n; pure (n != "0")
    | .variable n _ => variableName n; pure true
    | _ => throw "expected an integer or a binding for newmath"
  sameSpan place arg.span
  sameSpan first key.span
  sameSpan start header
  return (name, active)

/-- Replay the marker let of a `float NativeFast { … }` block. -/
private def floatHeader (stmt : Stmt) : Parser Unit := do
  let start ← here
  let .letE name annotation value header := stmt | throw "expected the first let of a float block"
  if (nativeFloat name annotation value header).isNone then throw "invalid float block"
  spell ["float", "NativeFast"]
  sameSpan start header

/-- Only a call with the innermost generated key can replay as infix slash.
Explicit library calls still consume their full written path and arguments. -/
private def slashView (policies : List (String × Bool)) (e : Expr) : Except String (Expr × Option Span) := do
  let (name, true) :: _ := policies | return (e, none)
  match e with
  | .binary "/" .. => throw "ordinary slash under an active division policy"
  | .call callee [.variable k site, a, b] span =>
    if k == name && callee.path == ["newmath", "div"] then return (.binary "/" a b span, some site)
    return (e, none)
  | _ => return (e, none)

/-- A conditional statement with `else` on every condition. The span of an
`else if` is that of its `if`; a written block also holds its braces. -/
private def complete : Stmt → Bool
  | .ifE _ _ (some (.mk [.ifE c inner no span] (.unit _) outer)) _ =>
    span != outer || complete (.ifE c inner no span)
  | .ifE _ _ no _ => no.isSome
  | _ => false

/- Does a `break` with an expression leave the loop with this body? The `break`
of an inner loop leaves only that loop. -/
mutual
  private def leaves : Block → Bool
    | .mk statements result _ => (statements.map leavesStatement).any id || leavesResult result
  private def leavesStatement : Stmt → Bool
    | .breakE value _ => value.isSome
    | .ifE _ yes no _ => leaves yes || (match no with | some body => leaves body | none => false)
    | _ => false
  private def leavesResult : Expr → Bool
    | .branch _ yes no _ => leaves yes || leaves no
    | .block body _ => leaves body
    | _ => false
end

/- Does a block end in an expression that could be an operand? A conditional or
a `loop` at its end is one only when an arm or a `break` gives a value. -/
mutual
  private def valued : Block → Bool
    | .mk _ result _ => valuedResult result
  private def valuedResult : Expr → Bool
    | .unit _ => false
    | .branch _ yes no _ => valued yes || valued no
    | .block body _ => valued body
    | .loopE body _ => leaves body
    | _ => true
end

/-- Does an arm of a conditional statement end in a value? -/
private def valuedArm : Stmt → Bool
  | .ifE _ yes (some (.mk [.ifE c inner no span] (.unit _) outer)) _ =>
    valued yes || (span == outer && valuedArm (.ifE c inner no span))
  | .ifE _ yes no _ => valued yes || no.any valued
  | _ => false

/-- A conditional or `loop` with a value position at the end of a block is the
result of the block, not its last statement. -/
private def resultForm : Stmt → Bool
  | .loopE .. => true
  | .ifE c yes no span => floatStatement c yes no || complete (.ifE c yes no span)
  | s => complete s

/-- Match the transfer of each saved action exactly once. Reversing the
opening binds recovers the order in which the closing arguments occur. -/
private def actionGroups (groups : List ActionGroup) (base : Parser Unit) : Parser Unit := do
  if groups.isEmpty then return ← base
  let mut pending := none
  let mut used : Std.HashSet String := {}
  for g in groups do
    if let some name := g.save then
      takeText "let"
      identifier name
      takeText "="
      used := used.insert name
    for _ in g.continuations do
      if ← optional "StdIO" then takeText "::"
      spell ["bind", "("]
    if let some name := pending then identifier name
    else base
    for k in g.continuations do
      takeText ","
      if let [name] := k.path then
        if used.contains name then throw "a moved action cannot be a continuation"
      reference k
      takeText ")"
    if g.save.isSome then takeText ";"
    pending := g.save

private def resultEffects (effects : Option (List String)) : Parser Unit := do
  if let some names := effects then
    spell ["!", "{", "result", "("]
    separated names (fun name => spell ["io", ".", name]) ")" false
    takeText "}"

/-- The tokens of a macro call after its `(`, up to the `)` that closes it.
No tree describes them: the kernel reads them from the tokens of the file when
it expands the call. A string is one token, and the groups of the file are
balanced before any function is read. `depth` counts the open groups. -/
private def macroTokens : Nat → Nat → Parser Unit
  | 0, _ => throw "unclosed macro call"
  | fuel + 1, depth => do
    let state ← get
    let .ok t := (← read).next state.last.after | throw "expected another token in a macro call"
    set {state with last := t, ahead := none}
    match t.kind with
    | .eof => throw "unclosed macro call"
    | .symbol ch =>
      if ch == '(' || ch == '[' || ch == '{' then macroTokens fuel (depth + 1)
      else if ch == ')' || ch == ']' || ch == '}' then
        match depth with
        | 0 => unless ch == ')' do throw "mismatched delimiter in a macro call"
        | inner + 1 => macroTokens fuel inner
      else macroTokens fuel depth
    | _ => macroTokens fuel depth

/-- The receiver and method must agree with the checked stream binding.
There is no observation spelling for a direct (pure) entry. -/
private def streamWrite (printed : Bool) : Parser Unit := do
  let .fromFn out err := (← get).entry | throw "output outside a stream callback"
  let some stream := (if printed then out else err) | throw "missing stream permission"
  spell [stream, ".", if printed then "write_line_or_exit" else "show_or_exit", "("]

mutual
  private def expr : Nat → Nat → Expr → Parser Unit
    | 0, _, _ => throw "method expression nesting limit"
    | fuel + 1, minPower, e => do
      let start ← here
      let .ok (e, slash) := slashView (← get).policies e | throw "missing scoped division call"
      let firstOperand := match e with
        | .binary _ left _ _ | .invoke left _ _ => some left.span.start
        -- An index and a method follow their first operand.
        | .vector form (left :: _) _ => if form == .literal then none else some left.span.start
        | .text _ (left :: _) _ | .propagate left _ => some left.span.start
        | _ => none
      let mut grouped ← openings Limits.sourceNesting firstOperand
      let required := if grouped > 0 then 0 else minPower
      match e with
      | .integer n _ => decimal n
      | .float text _ => takeText text
      | .boolean b _ => takeText (if b then "true" else "false")
      | .unit _ => unless grouped > 0 do throw "expected a unit expression"
      | .variable name _ =>
        variableName name
        if name == "match" && operandWord (← peek) then throw "`match` before an operand begins a match expression"
      | .functionValue p _ => path p.path
      | .call callee args _ =>
        if callee.path == ["generic"] then throw "generic alone is not a callee"
        path callee.path
        grouped ← remainingGroups grouped
        takeText "("
        separated args (expr fuel 0) ")"
      | .finiteLookup table args _ =>
        path ["finite", "lookup"]
        spell ["::", "<"]
        reference table
        takeText ">"
        takeText "("
        separated args (expr fuel 0) ")"
      | .finiteCall callee (.ordered indices) args _ =>
        if callee.path == ["finite","lookup"] || indices.isEmpty then throw "invalid finite method call"
        reference callee
        spell ["::", "<"]
        separated indices reference ">"
        takeText "("
        separated args (expr fuel 0) ")"
      | .finiteCall callee (.metric metric evidence) args _ =>
        reference callee
        grouped ← remainingGroups grouped
        takeText "("
        for arg in args do
          expr fuel 0 arg
          takeText ","
        spell ["using", "="]
        reference metric
        spell [",", "evidence", "="]
        reference evidence
        discard <| optional ","
        takeText ")"
      | .invoke callee args _ =>
        if callee matches .variable .. | .functionValue .. then throw "a named method call must retain its path"
        expr fuel 15 callee
        takeText "("
        separated args (expr fuel 0) ")"
      | .lambda params result body _ =>
        spell ["fn", "("]
        separated params parameter ")"
        operator "->"
        fnType result
        withPolicies [] (withLoop false (block [] fuel body))
      | .lifted .. => throw "a lifted symbol has no source spelling"
      | .macroCall callee _ | .expansion callee _ _ =>
        -- The expansion is the kernel's reading of these tokens, and no part
        -- of the tree that they are compared with.
        path callee.path
        takeText "!"
        takeText "("
        macroTokens ((← read).remaining (← get).last.after) 0
      | .unary op operand _ =>
        unless ["!", "-"].contains op && required ≤ 13 do throw "invalid unary operator or grouping"
        operator op
        expr fuel 13 operand
      | .binary op left right _ =>
        let some power := precedence op | throw "unrecognized method operator"
        unless required ≤ power do throw "method operator grouping differs from source"
        expr fuel (if power == 5 then power + 1 else power) left
        if let some site := slash then
          unless site == (← here) do throw "division policy reference differs from slash site"
        operator op
        expr fuel (power + 1) right
      | .branch condition yes no _ =>
        takeText "if"
        expr fuel 0 condition
        block [] fuel yes
        takeText "else"
        if (← peek) == "if" then
          let .mk [] inner s := no | throw "expected an else-if branch"
          unless (inner matches .branch ..) && inner.span == s do throw "invalid synthetic else-if span"
          expr fuel 0 inner
        else block [] fuel no
      | .block body _ =>
        if (← peek) == "newmath" then
          let .mk (header :: rest) result span := body | throw "missing division policy binding"
          let policy ← policyHeader header
          withPolicies (policy :: (← get).policies) (block [] fuel (.mk rest result span))
        else if (← peek) == "float" then
          let .mk (header :: rest) result span := body | throw "missing float block"
          floatHeader header
          block [] fuel (.mk rest result span)
        else block [] fuel body
      | .pack ty witness fields _ =>
        takeText "pack"
        if ty matches .inferredPackage then
          let [point] := fields | throw "expected a scheme and point"
          spell ["{", "scheme", ":"]
          expr fuel 0 witness
          spell [",", "point", ":"]
          expr fuel 0 point
        else
          dataType ty
          spell ["{", "witness", ":"]
          expr fuel 0 witness
          spell [",", "fields", ":", "["]
          separated fields (expr fuel 0) "]"
        discard <| optional ","
        takeText "}"
      | .loopE body _ =>
        takeText "loop"
        withLoop true (block [] fuel body)
      | .matchE scrutinee patterns values _ =>
        takeText "match"
        unless operandWord (← peek) do throw "a match expression begins before a name or a literal"
        unless patterns.length == values.length && !patterns.isEmpty do throw "a match has one value for each pattern"
        expr fuel 0 scrutinee
        takeText "{"
        for ((p, value), i) in (patterns.zip values).zipIdx do
          if i != 0 then takeText ","
          pattern p
          operator "=>"
          expr fuel 0 value
        discard <| optional ","
        takeText "}"
      | .vector .literal items _ =>
        -- After a conditional with every arm or a floating-point block, one
        -- expression in brackets reads an item of its value. A vector there
        -- is empty or has a comma after its first item.
        let follows := (← get).afterControl == some (← here)
        takeText "["
        match items with
        | first :: rest =>
          if follows then
            expr fuel 0 first
            unless (← peek) == "," do
              throw "one expression in brackets after a conditional or a floating-point block reads an item of its value"
            takeText ","
            separated rest (expr fuel 0) "]"
          else separated items (expr fuel 0) "]"
        | [] => takeText "]"
      | .vector .index [value, index] _ =>
        expr fuel 15 value
        takeText "["
        expr fuel 0 index
        takeText "]"
      | .vector .length [value] _ =>
        expr fuel 15 value
        spell [".", "len", "(", ")"]
      | .vector .get [value, index] _ =>
        expr fuel 15 value
        spell [".", "get", "("]
        separated [index] (expr fuel 0) ")"
      | .vector .. => throw "a vector form has one or two operands"
      | .text (.literal spelling) [] _ =>
        unless spelling.startsWith "\"" do throw "a string literal begins with a quote"
        takeText spelling
      | .text .byteLength [value] _ =>
        expr fuel 15 value
        spell [".", "byte_len", "(", ")"]
      | .text .scalarLength [value] _ =>
        expr fuel 15 value
        spell [".", "scalar_len", "(", ")"]
      | .text .boundary [value, index] _ =>
        expr fuel 15 value
        spell [".", "is_boundary", "("]
        separated [index] (expr fuel 0) ")"
      | .text .. => throw "a string form has no operand, one or two"
      | .propagate operand _ =>
        expr fuel 15 operand
        takeText "?"
      for _ in [:grouped] do takeText ")"
      sameSpan start e.span

  private def block (shown : List Nat) : Nat → Block → Parser Unit
    | 0, _ => throw "method block nesting limit"
    | fuel + 1, .mk statements result span => do
      let plan := (← get).plan
      if plan.isSome then modify fun s => { s with plan := none }
      let start ← here
      takeText "{"
      let mut pending := shown
      for (s, i) in statements.zipIdx do
        let observed := pending.head? == some i
        if observed then pending := pending.drop 1
        statement observed fuel s
        -- `-` and `(` also begin an expression. They take the value of a
        -- conditional before them, unless it has none. The type check refuses
        -- the other mistake, because `-` and a call take no `Unit`.
        if complete s then
          let next ← peek
          if (next == "-" || next == "(") && valuedArm s then
            throw "an operator after a conditional takes its value"
        -- A vector after a conditional or a floating-point block begins the
        -- result of the block: no statement begins with `[`.
        let floating := match s with
          | .ifE condition yes no _ => floatStatement condition yes no
          | _ => false
        if (complete s || floating) && (← peek) == "[" then
          let bracket ← here
          modify fun stream => { stream with afterControl := some bracket }
      -- An output in the result has the number of the statements.
      unless pending.isEmpty || pending == [statements.length] do throw "observation outside the source block"
      if let some p := plan then
        actionGroups p.groups do
          match (← get).entry with
          | .pure =>
            if ← optional "StdIO" then takeText "::"
            spell ["pure", "("]
            expr fuel 0 result
            takeText ")"
          | .named | .factory =>
            let .call callee args site := result | throw "expected a StdIO target"
            let named := (← get).entry == .named
            if named then spell ["StdIO", "::", "from_fn", "("]
            else if callee.path.head?.any (["StdIO", "pure", "bind"].contains ·) then
              throw "a StdIO constructor cannot name an ordinary action builder"
            let first ← here
            path callee.path
            if !named then takeText "("
            if let [arg] := args then
              if named then takeText ","
              expr fuel 0 arg
            else unless args.isEmpty do throw "expected at most one argument"
            takeText ")"
            sameSpan first site
          | _ => throw "expected a StdIO computation"
      else if (← peek) == "}" then
        let .unit s := result | throw "an empty method block returns Unit"
        unless s == (← here) do throw "invalid implicit Unit span"
        if statements.getLast?.any resultForm then throw "the last form of a method block is its result"
      else
        if (← get).inLoop && controls (← peek) then throw "a result in a loop begins with a control word"
        expr fuel 0 result
      takeText "}"
      sameSpan start span

  private def statement (observed : Bool) : Nat → Stmt → Parser Unit
    | 0, _ => throw "method statement nesting limit"
    | fuel + 1, s => do
      let start ← here
      -- The checker decides where an output can stand. Here an observed
      -- statement has the text of its form.
      match s with
        | .letE name annotation value span => do
          let printing := printBinding name annotation span
          let observed := observed && !(value matches .loopE ..)
          if printing then
            streamWrite true
          else
            takeText "let"
            identifier name
            if let some ty := annotation then
              takeText ":"
              fnType ty
            takeText "="
            if observed then streamWrite false
          expr fuel 0 value
          if observed || printing then takeText ")"
          takeText ";"
        | .mutE name annotation value _ => do
          spell ["let", "mut"]
          identifier name
          if let some ty := annotation then
            takeText ":"
            fnType ty
          takeText "="
          expr fuel 0 value
          takeText ";"
        | .assign name value _ => do
          if (← get).inLoop && controls name then throw "an assignment in a loop begins with a control word"
          identifier name
          takeText "="
          expr fuel 0 value
          takeText ";"
        | .ifE condition yes no _ => do
          if floatStatement condition yes no then
            let .mk (header :: rest) result span := yes | throw "missing float block"
            floatHeader header
            block [] fuel (.mk rest result span)
          else
            takeText "if"
            expr fuel 0 condition
            block [] fuel yes
          if let some no := no then
            takeText "else"
            if (← peek) == "if" then
              let .mk [link] (.unit unit) s := no | throw "expected an else-if statement"
              unless (link matches .ifE ..) && link.span == s && unit == s do throw "invalid synthetic else-if span"
              statement false fuel link
            else block [] fuel no
        | .forE name first last inclusive body _ => do
          takeText "for"
          identifier name
          takeText "in"
          expr fuel 0 first
          operator (if inclusive then "..=" else "..")
          expr fuel 0 last
          withLoop true (block [] fuel body)
        | .whileE condition body _ => do
          takeText "while"
          expr fuel 0 condition
          withLoop true (block [] fuel body)
        | .loopE body _ => do
          takeText "loop"
          withLoop true (block [] fuel body)
        | .breakE value _ => do
          takeText "break"
          if let some value := value then expr fuel 0 value
          takeText ";"
        | .continueE _ => spell ["continue", ";"]
        | .unpack value witness fields _ => do
          takeText "unpack"
          expr fuel 0 value
          spell ["as", "{"]
          if ← optional "scheme" then
            let [point] := fields | throw "expected an unpacked point"
            takeText ":"
            identifier witness
            spell [",", "point", ":"]
            identifier point
          else
            spell ["witness", ":"]
            identifier witness
            takeText ","
            spell ["fields", ":", "["]
            separated fields (fun n => identifier n) "]"
          discard <| optional ","
          takeText "}"
          takeText ";"
      sameSpan start s.span
end

-- Evaluate concrete syntax with the unconditional equations of this mutual parser.
attribute [cbv_eval] expr.eq_def block.eq_def statement.eq_def

private def staticBinder (b : StaticBinder) : Parser Unit := do
  let start ← here
  let span ← match b with
    | .canonical name domain span => do
      identifier name
      spell [":", "Canonical", "<"]
      reference domain
      takeText ">"
      pure span
    | .metricOn name object span => do
      identifier name
      spell [":", "MetricOn", "<"]
      identifier object
      takeText ">"
      pure span
    | .nondegenerate name metric cotangent tangent span => do
      identifier name
      spell [":", "Nondegenerate", "<"]
      identifier metric
      takeText ","
      reference cotangent
      takeText ","
      reference tangent
      takeText ">"
      pure span
    | .category name schema span => do
      identifier name
      takeText ":"
      reference schema
      pure span
    | .object name owner span | .monadObject name owner span => do
      identifier name
      spell [":", "Obj", "<"]
      identifier owner
      if b matches .monadObject .. then spell ["::", "category"]
      takeText ">"
      pure span
  sameSpan start span

private def emptyRequires (permitted : Bool) : Parser Bool := do
  if ← optional "requires" then
    unless permitted do throw "unexpected dispatch requirement on a function"
    spell ["(", ")"]
    return true
  return false

/-- Match the stream parameters and the effect list independently. Order
may differ, but every parameter is bound once to its own stream. -/
private def streamList (out err : Option String) (effects : Bool)
    (params : List Param := []) : Parser Unit := do
  let mut remaining := [("stdout", "StdOut", out), ("stderr", "StdErr", err)].filter
    (fun p => p.2.2.isSome)
  let close := if effects then "}" else ")"
  for i in [:remaining.length] do
    if i > 0 then takeText ","
    if effects then spell ["io", "."]
    let key ← peek
    let some (stream, ty, some name) := remaining.find? (fun p =>
        if effects then p.1 == key else p.2.2 == some key)
      | throw "unexpected standard stream binding"
    if name.startsWith "__vastitas_" || name == "_" then throw "invalid standard stream name"
    if effects then
      spell [stream, "("]
      identifier name
      takeText ")"
    else
      identifier name
      spell [":", "&", "mut", ty]
    remaining := remaining.filter (·.1 != stream)
  if let [p] := params then
    if out == some p.name || err == some p.name then throw "duplicate callback parameter"
    takeText ","
    parameter p
  else unless params.isEmpty do throw "expected a single data argument"
  takeText close

/-- Replay the whole named declaration, including finite binder and schema
spans. The scanner supplied the original fn token in the declaring module. -/
def checkFunction (file : File) (first : Token) (function : Function) (shown : List Nat) : Except Diagnostic Unit := do
  let check : Parser Unit := do
    takeText "fn"
    identifier function.name
    unless function.finiteBinders.isEmpty do
      takeText "<"
      separated function.finiteBinders staticBinder ">"
    takeText "("
    if let .callback out err := function.entry then
      streamList out err false function.params
      operator "->"
      fnType function.result
      spell ["!", "{"]
      streamList out err true
      modify fun s => { s with entry := .fromFn out err }
      block shown Limits.sourceNesting function.body
    else
      separated function.params parameter ")"
      let before ← emptyRequires function.finiteBinders.isEmpty
      operator "->"
      if function.entry == .direct then
        fnType function.result
        discard <| emptyRequires (function.finiteBinders.isEmpty && !before)
        block shown Limits.sourceNesting function.body
      else
        if before then throw "unexpected requirements on the StdIO declaration"
        spell ["StdIO", "<"]
        fnType function.result
        takeText ">"
        resultEffects function.plan.effects
        if let .fromFn out err := function.entry then
          takeText "{"
          actionGroups function.plan.groups do
            spell ["StdIO", "::", "from_fn", "(", "fn", "("]
            streamList out err false
            operator "->"
            fnType (.data (.pure (function.plan.callbackResult.getD .int)))
            spell ["!", "{"]
            streamList out err true
            modify fun s => { s with entry := function.entry }
            block shown Limits.sourceNesting function.body
            modify fun s => { s with entry := .direct }
            takeText ")"
          takeText "}"
        else
          modify fun s => { s with entry := function.entry, plan := some function.plan }
          block shown Limits.sourceNesting function.body
    sameSpan first.span function.span
  let code := if function.finiteBinders.isEmpty then "E_FUNCTION_SOURCE" else "E_FINITE_SOURCE"
  unless first.kind matches .word "fn" do
    throw { code, message := "expected a named function", span := first.span }
  match check.run file {last := first, ahead := some ("fn", first)} with
  | .ok _ _ => return ()
  | .error message state =>
    let token := state.ahead.map Prod.snd |>.getD state.last
    throw { code, message, span := token.span }

def check (f : File) (opening : Span) (body : Block) : Except Diagnostic Token := do
  let errorAt := fun (span : Span) (message : String) => ({ code := "E_ASSEMBLY", message, span } : Diagnostic)
  unless f.base ≤ opening.start && opening.end ≤ f.base + f.input.utf8ByteSize do
    throw (errorAt opening "method outside its file")
  let first ← (f.next ⟨⟨opening.start - f.base⟩, opening.line, opening.column⟩).mapError (errorAt opening)
  unless (first.kind matches .symbol '{') && first.span == opening do
    throw (errorAt first.span "missing method opening brace")
  match (block [] Limits.sourceNesting body).run f {last := first, ahead := some ("{", first)} with
  | .ok _ state => return state.last
  | .error message state =>
    let token := state.ahead.map Prod.snd |>.getD state.last
    throw (errorAt token.span message)

/-- In a storage payload the original, explicitly sized constructors
take precedence. In particular the two literal arguments of `complex`
have the exact decimal contract of `ResourceLiteralText`. -/
private def explicitPayload : Parser Bool := do
  let head ← peek
  takeText head
  unless ← optional "(" do return false
  if head != "complex" then
    return ["f32", "f64", "f32_bits", "f64_bits", "complex32", "complex_bits", "complex32_bits"].contains head
  for stop in [",", ")"] do
    unless ← optional "-" do discard (optional "+")
    let text ← peek
    unless text.toList.head?.any Char.isDigit do return false
    takeText text
    unless ← optional stop do return false
  return (← peek) == ")"

/-- One expression at its actual place after the last argument separator.
The caller must consume the closing parenthesis and statement terminator. -/
def checkPayload (file : File) (before : Cursor) (value : Expr) : Except String Cursor := do
  let start : Stream := {last := ⟨.symbol ',', {}, before⟩}
  if let .ok true _ := explicitPayload.run file start then
    throw "a literal cell payload cannot be reinterpreted as an expression"
  match (expr Limits.sourceNesting 0 value).run file start with
  | .ok _ state => return state.last.after
  | .error message _ => throw message

end VastitasKernel.MethodBodyText
