import cli.Flat.Parser

/-! Pratt expressions and block statements. Descent and tree depth are
separate limits: parsing a left-associated chain uses no recursive descent
through its left operands, but subsequent consumers traverse the tree. -/
namespace Vastitas.Flat.Parser

private def node (kind : ExprKind) (span : Span) (childDepth := 0) : Parser Expr := do
  let limit := (← get).limits.depth
  if childDepth ≥ limit then
    throw ⟨"E_LIMIT", s!"expression tree exceeds the supported depth limit of {limit}", span⟩
  return ⟨kind, span, childDepth+1⟩

private def power : String → Nat
  | "||" => 1
  | "&&" => 3
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => 5
  | "+" | "-" => 9
  | "*" | "/" => 11
  | _ => 0

private def macroError (name : String) (span : Span) : Diagnostic :=
  let message := match name with
    | "show" => "`show!` is allowed only as the whole initializer of a `let` statement at the top level of `fn main`"
    | "println" => "`println!` is allowed only as a standalone statement at the top level of `fn main`"
    | _ => s!"`{name}!` is not supported: the built-in macros are `show!` and `println!`"
  ⟨"E_UNSUPPORTED", message, span⟩

private def macroInvocation : Parser Bool := do
  if (← peek).kind != .name then return false
  unless ← secondIs "!" do return false
  return (← lookahead 2).value == "("

private def field (name : String) : Parser Unit := do
  unless ← consume name do
    throw ⟨"E_PARSE", "package fields must be written as `scheme`, then `point`", (← peek).span⟩
  discard (expect ":")

private def observe (i : Nat) (label : Option String) : Parser Unit :=
  modify fun c => { c with observations := c.observations.push ⟨i, label⟩ }

private def beginsStatement (observing : Bool) : Parser Bool := do
  match (← peek).value with
  | "let" | "unpack" => return true
  | "println" => if observing then macroInvocation else pure false
  | _ => return false

private structure Arguments where
  items : Array Expr := #[]
  depth : Nat := 0
  metric : Option StaticIndices := none
  deriving Inhabited

private def pathOf (name : String) (span : Span) : Path :=
  ⟨(name.splitOn "::").toArray, span⟩

/-- `match` is an ordinary name. Only `as` can follow a name directly, so
another word or a number begins the subject of a `match` expression. -/
private def beginsSubject : Parser Bool := do
  let t ← peek
  return t.kind == .number || (t.kind == .name && t.value != "as")

mutual
  partial def block (observing := false) : Parser Block := do
    let start ← expect "{"
    let mut statements := #[]
    let mut deepest := 0
    while ← beginsStatement observing do
      let stmt ← statement statements.size observing
      deepest := max deepest (stmt.value.depth + 1)
      statements := statements.push stmt
    if ← atToken "}" then
      let stop := (← advance).span
      return ⟨statements, ⟨.unit, stop, 1⟩, start.through stop, 1 + max deepest 1⟩
    let result ← expression 0
    let t ← peek
    if t.value == "as" then
      if ← secondIs "{" then
        throw ⟨"E_PARSE", "to open a package, write `unpack value as { scheme: X, point: p };`", t.span⟩
    if t.value == ";" then
      throw ⟨"E_UNSUPPORTED", "expression statements are not supported; use a `let` binding or leave the final expression without `;`", t.span⟩
    let stop ← expect "}"
    return ⟨statements, result, start.through stop, 1 + max deepest result.depth⟩

  private partial def statement (position : Nat) (observing : Bool) : Parser Statement := do
    let t ← advance
    let start := t.span
    if t.value == "println" then
      discard (expect "!")
      discard (expect "(")
      let value ← expression 0
      discard (expect ")")
      let stop ← expect ";"
      observe position none
      return ⟨.localName s!"$println_{start.start}" none, value, start.through stop⟩
    if t.value == "let" then
      if ← atToken "mut" then
        if (← lookahead).kind == .name then
          throw ⟨"E_UNSUPPORTED", "mutable bindings are not supported", (← peek).span⟩
      let name := (← bindingName).value
      let annotation ← if ← consume ":" then some <$> ty else pure none
      discard (expect "=")
      let value ← if observing then initializer position else expression 0
      let stop ← expect ";"
      return ⟨.localName name annotation, value, start.through stop⟩
    let value ← expression 0
    discard (expect "as")
    discard (expect "{")
    field "scheme"
    let scheme := (← bindingName).value
    discard (expect ",")
    field "point"
    let point := (← bindingName).value
    discard (consume ",")
    discard (expect "}")
    let stop ← expect ";"
    return ⟨.unpack scheme point, value, start.through stop⟩

  private partial def initializer (i : Nat) : Parser Expr := do
    unless ← macroInvocation do return ← expression 0
    let t ← advance
    let bang ← advance
    unless t.value == "show" do throw (macroError t.value (t.span.through bang.span))
    discard advance
    let value ← expression 0
    let stop ← expect ")"
    unless ← atToken ";" do throw (macroError "show" (t.span.through stop))
    observe i (some (label (← get).file value.span))
    return value

  private partial def expression (minPower : Nat) (conditionalOnly := false) : Parser Expr := nested do
    let mut left ← leading
    -- The synthetic block of an else-if link ends exactly at its conditional.
    if conditionalOnly then return left
    let mut comparison := false
    repeat
      let t ← peek
      if t.value == "(" then
        discard advance
        left ← call left
        continue
      let p := power t.value
      if p == 0 || p < minPower then break
      if p == 5 && comparison then
        throw ⟨"E_PARSE", "comparisons cannot be chained; use parentheses or combine comparisons with `&&`", t.span⟩
      discard advance
      let right ← expression (p+1)
      left ← node (.binary t.value left right) (left.span.through right.span) (max left.depth right.depth)
      comparison := p == 5
    return left

  private partial def arguments (direct : Bool) : Parser Arguments := do
    let mut args : Arguments := {}
    while !(← consume ")") do
      if direct && (← atToken "using") then
        if ← secondIs "=" then
          discard advance
          discard (expect "=")
          let selected ← typePath
          discard (expect ",")
          discard (expect "evidence")
          discard (expect "=")
          let evidence ← typePath
          discard (consume ",")
          discard (expect ")")
          return { args with metric := some (.metric selected evidence) }
      let arg ← expression 0
      args := { args with items := args.items.push arg, depth := max args.depth arg.depth }
      if ← consume ")" then break
      discard (expect ",")
    return args

  private partial def call (callee : Expr) : Parser Expr := do
    match callee.kind with
    | .variable name =>
      let args ← arguments true
      let kind := match args.metric with
        | some indices => ExprKind.finiteCall (pathOf name callee.span) indices args.items
        | none => .call name args.items
      node kind (← through callee.span) args.depth
    | _ =>
      let args ← arguments false
      node (.invoke callee args.items) (← through callee.span) (max callee.depth args.depth)

private partial def reference (t : Token) : Parser Expr := do
    let mut name := t.value
    if name == "self" && (← atToken "::") then
      if exactOperators.contains (← lookahead).value then
        discard advance
        name := name ++ "::" ++ (← identifier).value
    if name == "std" then
      while ← atToken "::" do
        let calleeSpan ← through t.span
        discard advance
        if ← consume "<" then
          let first ← typePath
          let mut indices := #[first]
          if ← consume "," then indices := indices ++ (← commaList ">" typePath)
          else discard (expect ">")
          discard (expect "(")
          let args ← arguments false
          return ← node (.finiteCall (pathOf name calleeSpan) (.ordered indices) args.items)
            (← through t.span) args.depth
        name := name ++ "::" ++ (← identifier).value
    if ← atToken "!" then
      if ← secondIs "(" then throw (macroError name (t.span.through (← peek).span))
    node (.variable name) (← through t.span)

  private partial def conditional (start : Span) : Parser Expr := do
    let condition ← expression 0
    let yes ← block false
    discard (expect "else")
    let no ← if ← atToken "if" then do
        modify fun c => { c with elseIf := c.elseIf + 1 }
        let result ← expression 0 true
        modify fun c => { c with elseIf := c.elseIf - 1 }
        pure (⟨#[], result, result.span, result.depth+1⟩ : Block)
      else block false
    node (.conditional condition yes no) (← through start)
      (max condition.depth (max yes.depth no.depth))

  private partial def leading : Parser Expr := do
    if ← atToken "{" then
      let body ← block false
      return ← node (.block body) body.span body.depth
    let t ← advance
    let start := t.span
    match t.kind with
    | .text => throw ⟨"E_UNSUPPORTED", "string literals are not supported", start⟩
    | .floating =>
      throw ⟨"E_UNSUPPORTED", "floating-point literals are only supported as exact resource payloads inside f64(...) or complex(...); pure expressions require Nat or Int literals", start⟩
    | .number =>
      let digits := (t.value.dropWhile (· == '0')).toString
      return ← node (.integer (if digits.isEmpty then "0" else digits)) start
    | .name =>
      if let some message := unsupportedKeyword t.value then
        throw ⟨"E_UNSUPPORTED", message, start⟩
      match t.value with
      | "true" | "false" => return ← node (.boolean (t.value == "true")) start
      | "if" => return ← conditional start
      | "pack" =>
        discard (expect "{")
        field "scheme"
        let scheme ← expression 0
        discard (expect ",")
        field "point"
        let point ← expression 0
        discard (consume ",")
        discard (expect "}")
        return ← node (.pack scheme point) (← through start) (max scheme.depth point.depth)
      | "fn" =>
        let params ← parens lambdaParam
        discard (expect "->")
        let result ← ty
        let body ← block false
        return ← node (.lambda params result body) (← through start) body.depth
      | _ =>
        if t.value == "match" && (← beginsSubject) then
          throw ⟨"E_UNSUPPORTED", "`match` is not supported; choose between values with `if … { … } else { … }`", start⟩
        unless keywords.contains t.value do return ← reference t
    | .symbol =>
      if t.value == "-" || t.value == "!" then
        let operand ← expression 13
        return ← node (.unary t.value operand) (← through start) operand.depth
      if t.value == "(" then
        if ← consume ")" then return ← node .unit (← through start)
        let inner ← expression 0
        if ← atToken "," then
          throw ⟨"E_UNSUPPORTED", "tuples are not supported; `pair(a, b)` holds two values that are both Nat or both Int", start.through (← peek).span⟩
        let stop ← expect ")"
        return { inner with span := start.through stop }
      if t.value == "[" then
        throw ⟨"E_UNSUPPORTED", "array literals are not supported", start⟩
      if t.value == "||" then throw ⟨"E_UNSUPPORTED", closureError, start⟩
    | .eof => pure ()
    throw ⟨"E_PARSE", s!"expected an expression, found {t.description}", start⟩
end

end Vastitas.Flat.Parser
