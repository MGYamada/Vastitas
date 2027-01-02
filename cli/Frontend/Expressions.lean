import cli.Frontend.Parser
import cli.Frontend.TokenTree

/-! Pratt expressions and block statements. Descent and tree depth are
separate limits: parsing a left-associated chain uses no recursive descent
through its left operands, but subsequent consumers traverse the tree. -/
namespace Vastitas.Frontend.Parser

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

def macroError (name : String) (span : Span) (_action : Entry := .direct) : Diagnostic :=
  if name == "println" || name == "show" then
    let spelling := if name == "println" then "println!(\"{}\", value)" else "let value = show!(x)"
    ⟨"E_EFFECT", "output requires `fn main() -> StdIO<Int>` and a fallible stream callback; " ++
      s!"import `use monad::io::{name};` and write `{spelling}` in the callback", span⟩
  else ⟨"E_NAME", s!"unknown macro `{name}!`", span⟩

def macroInvocation : Parser Bool := do
  if (← peek).kind != .name then return false
  unless ← secondIs "!" do return false
  return (← lookahead 2).value == "("

/-- The explicit receiver is checked even in an unused indexed callback.
These two fail-fast stream methods take one exact value. Quoted macros
enter through the library and propagate a Result in their own callback. -/
private def streamMethod (name : String) : Parser Bool := do
  unless (← peek).kind == .name && (← secondIs ".") do return false
  return (← lookahead 2).value == name

/-- The methods of a string, each with the number of its arguments. -/
private def textMethods : List (String × Nat) := [("byte_len", 0), ("scalar_len", 0), ("is_boundary", 1)]

/-- Whether a method of a vector or of a string begins here: `.len(`,
`.get(`, `.byte_len(`, `.scalar_len(` or `.is_boundary(`. -/
private def vectorMethod : Parser Bool := do
  unless ← atToken "." do return false
  let name := (← lookahead).value
  return (["len", "get"].contains name || textMethods.any (·.1 == name)) && (← lookahead 2).value == "("

private def field (name : String) : Parser Unit := do
  unless ← consume name do
    throw ⟨"E_PARSE", "package fields must be written as `scheme`, then `point`", (← peek).span⟩
  discard (expect ":")

/-- Where a block stands: the body of a function, a block among its statements,
or a block that writes nothing. A block of the statement `position` of the body
writes lines for that statement. -/
inductive Outputs where
  | none
  | entry
  | inside (position : Nat)

/-- The statement of the body that a statement of the block belongs to. The
result of the body has the number of its statements. -/
private def Outputs.position (outputs : Outputs) (index : Nat) : Option Nat :=
  match outputs with
  | .none => Option.none
  | .entry => some index
  | .inside position => some position

private def Outputs.within (position : Option Nat) : Outputs := position.elim .none .inside

/-- A statement of the body has one record, also with several lines. -/
private def observe (i : Nat) (label : Option String) (span : Span) : Parser Unit :=
  modify fun c => if c.observations.back?.any (·.statement == i) then c
    else { c with observations := c.observations.push ⟨i, label, span⟩ }

/-- The starts of the `{` from `p` on whose block an `else` follows. -/
private def elseBraces (file : Source) (p : Position) : Except Diagnostic (Std.HashSet Nat) := do
  let mut found := {}
  let mut p := p
  let mut opened : Array Nat := #[]
  let mut closed : Option Nat := none
  let mut afterColon := false
  repeat
    let (t, next) ← lex file p afterColon
    afterColon := t.value == ":"
    p := next
    if let some start := closed then
      if t.value == "else" then found := found.insert start
    closed := none
    if t.kind == .eof then break
    if t.value == "{" then opened := opened.push t.span.start
    if t.value == "}" then
      closed := opened.back?
      opened := opened.pop
  return found

/-- `newmath KEY {` is contextual in packages only. A path, a call or a plain
variable of that name still parses as before. In `if x == newmath - 1 { … }
else …` the brace belongs to the conditional, and only a signed header has
this ambiguity. One pass over the rest of the file serves all of them. -/
private def newmathHeader : Parser Bool := do
  let c ← get
  unless c.package do return false
  let scan := fun p => (ofExcept (lex c.file p) : Parser (Token × Position))
  let signed := c.token.value == "-" && c.token.kind == .symbol
  let mut (key, p) := (c.token, c.next)
  if signed then (key, p) := ← scan p
  unless key.kind == .number || key.kind == .name do return false
  let (brace, _) ← scan p
  unless brace.value == "{" do return false
  unless signed do return true
  let elses ← match c.elses with
    | some elses => pure elses
    | none => ofExcept (elseBraces c.file p)
  modify fun c => { c with elses }
  return !elses.contains brace.span.start

/-- `$` cannot occur in a source identifier. The kernel reconstructs the same
binding from the position of the header. -/
private def policyName (start : Nat) : String := s!"$newmath_{start}"

/-- `float PROFILE {` is contextual in packages only. No other expression has
two words in a row, so every other use of the name parses as before. -/
private def floatHeader : Parser Bool := do
  let c ← get
  return c.package && c.token.kind == .name && (← lookahead).value == "{"

/-- A `newmath` block and a `float` block each select a division by zero. -/
private def selecting (word : String) (span : Span) (body : Parser α) : Parser α := do
  let outer := (← get).selected
  if outer.any (· != word) then
    throw ⟨"E_UNSUPPORTED", "a `newmath` block and a `float` block do not nest: each selects its own division by zero", span⟩
  modify fun c => { c with selected := some word }
  let result ← body
  modify fun c => { c with selected := outer }
  return result

private def zero (e : Expr) : Bool :=
  match e.kind with
  | .integer value => value == "0"
  | .unary op operand => op == "-" && (operand.kind matches .integer "0")
  | _ => false

private def deeper (childDepth : Nat) (span : Span) : Parser Unit := do
  let limit := (← get).limits.depth
  if childDepth ≥ limit then
    throw ⟨"E_LIMIT", s!"expression tree exceeds the supported depth limit of {limit}", span⟩

/-- Whether the `?` at the cursor begins `a ? b : c`: an operand follows it, and
after the operand a `:` outside all brackets. No expression has such a `:`. The
search reads 64 tokens at most, so each `?` has a bounded cost. -/
private def ternary : Parser Bool := do
  let cursor ← get
  let .ok (first, _) := lex cursor.file cursor.next | return false
  unless (first.kind matches .number | .floating | .text) || (first.kind == .name && first.value != "as") ||
      ["(", "[", "{", "-", "!"].contains first.value do return false
  let mut place := cursor.next
  let mut depth := 0
  for _ in [:64] do
    let .ok (t, next) := lex cursor.file place | return false
    if t.kind == .eof then return false
    if ["(", "[", "{"].contains t.value then depth := depth + 1
    else if [")", "]", "}"].contains t.value then
      if depth == 0 then return false
      depth := depth - 1
    else if depth == 0 then
      if t.value == ":" then return true
      -- The expression of the `?` ends here.
      if [";", ",", "=", "=>", "..", "..=", "let", "unpack", "for", "while"].contains t.value then return false
    place := next
  return false

/-- `name =`, and a hint for `name += …`. -/
private def assigns : Parser Bool := do
  let t ← peek
  if t.kind != .name || keywords.contains t.value then return false
  let op ← lookahead
  if op.value == "=" then return true
  if ["+", "-", "*"].contains op.value then
    let eq ← lookahead 2
    if eq.value == "=" && eq.span.start == op.span.stop then
      throw ⟨"E_UNSUPPORTED", s!"`{op.value}=` is not supported; write `{t.value} = {t.value} {op.value} …;`", op.span.through eq.span⟩
  return false

private def beginsStatement (observing : Bool) : Parser Bool := do
  if observing && (← streamMethod "write_line_or_exit") then return true
  match (← peek).value with
  | "let" | "unpack" | "for" | "while" => return true
  | "break" | "continue" =>
    if (← get).inLoop then return true
    if ← assigns then return true
    -- Outside a loop the words are names. No expression continues with one of
    -- these tokens after a name, so the text means the statement.
    let after ← lookahead
    return (after.kind matches .name | .number | .floating | .text) || [";", "{", "!"].contains after.value
  | _ => assigns

/-- A form that ends in a block at the start of a statement: a statement, the
result of the block, or a statement before that result. -/
private inductive Form where
  | statement (s : Statement)
  | result (e : Expr)
  | before (s : Statement) (e : Expr)

/-- The parts of an `if`, before its place decides whether it has a value. -/
private inductive Conditional where
  | link (span : Span) (condition : Expr) (yes : Block) (no : Conditional)
  | last (no : Option Block)

private def Conditional.complete : Conditional → Bool
  | .link _ _ _ no => no.complete
  | .last no => no.isSome

/- Does a `break` with an expression leave the loop with this body? The `break`
of an inner loop leaves only that loop. -/
mutual
  private partial def leaves (b : Block) : Bool :=
    b.statements.any leavesStatement || match b.result.kind with
      | .conditional _ yes no => leaves yes || leaves no
      | .block body => leaves body
      | _ => false
  private partial def leavesStatement (s : Statement) : Bool :=
    match s.kind with
    | .leave value => value.isSome
    | .choose _ yes no => leaves yes || no.any leaves
    | _ => false
end

/-- Does a block end in an expression that could be an operand? A conditional or
a `loop` at its end is one only when an arm or a `break` gives a value. -/
private partial def valued (b : Block) : Bool :=
  match b.result.kind with
  | .unit => false
  | .conditional _ yes no => valued yes || valued no
  | .block body => valued body
  | .loop body => leaves body
  | _ => true

private def Conditional.valued : Conditional → Bool
  | .link _ _ yes no => Parser.valued yes || no.valued
  | .last no => no.any Parser.valued

private def Conditional.expression : Conditional → Parser Expr
  | .last _ => throw ⟨"E_PARSE", "expected `else`", {}⟩
  | .link span condition yes no => do
    let no ← match no with
      | .last (some block) => pure block
      | rest => do
        let result ← rest.expression
        pure ⟨#[], result, result.span, result.depth+1⟩
    node (.conditional condition yes no) span (max condition.depth (max yes.depth no.depth))

private def Conditional.statement : Conditional → Parser Statement
  | .last _ => throw ⟨"E_PARSE", "expected `if`", {}⟩
  | .link span condition yes no => do
    let no ← match no with
      | .last block => pure block
      | rest => do
        let inner ← rest.statement
        pure (some ⟨#[inner], ⟨.unit, inner.span, 1⟩, inner.span, 2 + inner.depth⟩)
    let statement : Statement := ⟨.choose condition yes no, span⟩
    deeper statement.depth span
    return statement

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

/-- The pattern of an arm. `true`, `false`, `None`, `Some`, `Ok` and `Err`
are the constructors here; another name binds the value, and `_` binds
nothing. -/
private partial def pattern : Parser Pattern := nested do
  let t ← peek
  unless t.kind == .name do throw ⟨"E_PARSE", s!"expected a pattern, found {t.description}", t.span⟩
  match t.value with
  | "true" | "false" =>
    discard advance
    return .boolean (t.value == "true") t.span
  | "None" =>
    discard advance
    return .absent t.span
  | "Some" =>
    discard advance
    discard (expect "(")
    let payload ← pattern
    return .present payload (t.span.through (← expect ")"))
  | "Ok" | "Err" =>
    discard advance
    discard (expect "(")
    let payload ← pattern
    let span := t.span.through (← expect ")")
    return if t.value == "Ok" then .success payload span else .failure payload span
  | _ =>
    if t.value == "ErrorKind" && (← lookahead).value == "::" then
      throw ⟨"E_UNSUPPORTED", "this `match` has no pattern for a kind of an IO error; " ++
        "compare the value with `==`, as in `kind == ErrorKind::NotFound`", t.span⟩
    -- `IOError::Name` and `IOError::Name(p)`: a constructor of an IO error.
    -- The kernel reads the name of the constructor.
    if t.value == "IOError" && (← lookahead).value == "::" then
      discard advance
      discard advance
      let name ← identifier
      if ← consume "(" then
        let payload ← pattern
        return .fault name.value (some payload) (t.span.through (← expect ")"))
      return .fault name.value none (t.span.through name.span)
    -- A name before `(` is no constructor of this grammar.
    if (← lookahead).value == "(" then
      throw ⟨"E_PARSE", s!"`{t.value}(…)` is no pattern; a pattern with parentheses is `Some(…)`, `Ok(…)`, " ++
        "`Err(…)` or `IOError::Name(…)`", t.span⟩
    return .bind (← bindingName).value t.span

private def spelling (file : Source) (span : Span) : String :=
  String.Pos.Raw.extract file.text ⟨span.start - file.offset⟩ ⟨span.stop - file.offset⟩

private def actionLet : Parser Bool := do
  unless ← atToken "let" do return false
  unless (← lookahead 2).value == "=" do return false
  let head := (← lookahead 3).value
  return (head == "StdIO" && (← lookahead 4).value == "::") ||
    (["pure", "bind"].contains head && (← lookahead 4).value == "(")

mutual
  partial def statementsBeforeResult (outputs : Outputs) (actions := false) :
      Parser (Array Statement × Option Expr × Nat) := do
    let mut statements := #[]
    let mut deepest := 0
    let mut value := none
    repeat
      if actions then
        if ← actionLet then break
      let mut item := none
      let position := outputs.position statements.size
      if ← beginsStatement position.isSome then item := some (← statement position (outputs matches .entry))
      else if (← atToken "if") || (← atToken "loop") ||
          ((← atToken "float") && (← get).package && (← lookahead).kind == .name &&
            (← lookahead 2).value == "{") then
        match ← blockForm (.within position) with
        | .statement control => item := some control
        | .result result => value := some result
        | .before control result =>
          deepest := max deepest (control.depth + 1)
          statements := statements.push control
          value := some result
      let some stmt := item | break
      deepest := max deepest (stmt.depth + 1)
      statements := statements.push stmt
    return (statements, value, deepest)

  partial def block (outputs : Outputs := .none) : Parser Block := do
    let start ← expect "{"
    let (statements, value, deepest) ← statementsBeforeResult outputs
    if value.isNone && (← atToken "}") then
      let stop := (← advance).span
      return ⟨statements, ⟨.unit, stop, 1⟩, start.through stop, 1 + max deepest 1⟩
    let result ← match value with
      | some result => pure result
      | none => expression 0
    let t ← peek
    if t.value == "as" then
      if ← secondIs "{" then
        throw ⟨"E_PARSE", "to open a package, write `unpack value as { scheme: X, point: p };`", t.span⟩
    if t.value == ";" then
      throw ⟨"E_UNSUPPORTED", "expression statements are not supported; use a `let` binding or leave the final expression without `;`", t.span⟩
    let stop ← expect "}"
    return ⟨statements, result, start.through stop, 1 + max deepest result.depth⟩

  private partial def statement (position : Option Nat) (entry : Bool) : Parser Statement := do
    let inner := Outputs.within position
    let t ← advance
    let start := t.span
    if (← atToken ".") && (← secondIs "write_line_or_exit") then
      let .fromFn out _ := (← get).action | throw ⟨"E_EFFECT", "a stream write requires a callback", start⟩
      unless out == some t.value do throw ⟨"E_EFFECT", "expected the io.stdout receiver", start⟩
      discard advance
      discard (expect "write_line_or_exit")
      discard (expect "(")
      let value ← expression 0
      let close ← expect ")"
      let stop ← expect ";"
      if let some position := position then observe position none (start.through close)
      return ⟨.bind (.localName s!"$println_{start.start}" none) value, start.through stop⟩
    if t.value == "let" then
      let isMutable := (← atToken "mut") && (← lookahead).kind == .name
      if isMutable then discard advance
      let name := (← bindingName).value
      let annotation ← if ← consume ":" then some <$> ty else pure none
      discard (expect "=")
      if isMutable && (← streamMethod "show_or_exit") then
        throw ⟨"E_UNSUPPORTED", "use an immutable let for show_or_exit", (← peek).span⟩
      let value ← if ← atToken "loop" then loopValue inner
        else if let (true, false, some position) := (entry, isMutable, position) then initializer position
        else expression 0
      let stop ← expect ";"
      return ⟨.bind (.localName name annotation isMutable) value, start.through stop⟩
    -- In a loop, the words of control are never the target of an assignment.
    let control := (← get).inLoop && (t.value == "break" || t.value == "continue")
    if !control && (← atToken "=") then
      ofExcept (checkAssigned t.value t.span)
      discard advance
      let value ← if ← atToken "loop" then loopValue inner else expression 0
      let stop ← expect ";"
      return ⟨.assign t.value value, start.through stop⟩
    if t.value == "continue" then
      let stop ← expect ";"
      return ⟨.next, start.through stop⟩
    if t.value == "break" then
      let value ← if ← atToken ";" then pure none else some <$> expression 0
      let stop ← expect ";"
      return ⟨.leave value, start.through stop⟩
    if t.value == "while" || t.value == "for" then return ← nested (loopStatement t inner)
    let value ← expression 0
    discard (expect "as")
    discard (expect "{")
    if (← get).package && (← atToken "witness") then
      usesIndexed
      discard advance
      discard (expect ":")
      let witness := (← bindingName).value
      discard (expect ",")
      discard (expect "fields")
      discard (expect ":")
      discard (expect "[")
      let fields ← commaList "]" (do return (← bindingName).value)
      discard (consume ",")
      discard (expect "}")
      let stop ← expect ";"
      return ⟨.bind (.unpackFields witness fields) value, start.through stop⟩
    field "scheme"
    let scheme := (← bindingName).value
    discard (expect ",")
    field "point"
    let point := (← bindingName).value
    discard (consume ",")
    discard (expect "}")
    let stop ← expect ";"
    return ⟨.bind (.unpack scheme point) value, start.through stop⟩

  private partial def loopBody (outputs : Outputs) : Parser Block := do
    let outer := (← get).inLoop
    modify fun c => { c with inLoop := true }
    let body ← block outputs
    modify fun c => { c with inLoop := outer }
    return body

  /-- After a statement that ends in a block. -/
  private partial def closed (t : Token) (kind : StatementKind) : Parser Statement := do
    let span ← through t.span
    if ← atToken ";" then
      throw ⟨"E_PARSE", s!"the `{t.value}` statement ends at its `}`; remove this `;`", (← peek).span⟩
    let statement : Statement := ⟨kind, span⟩
    deeper statement.depth span
    return statement

  private partial def loopStatement (t : Token) (outputs : Outputs) : Parser Statement := do
    if t.value == "while" then
      if ← atToken "let" then
        throw ⟨"E_UNSUPPORTED", "`while let` is not supported", t.span.through (← peek).span⟩
      let condition ← expression 0
      return ← closed t (.whileLoop condition (← loopBody outputs))
    let name := (← bindingName).value
    discard (expect "in")
    let first ← expression 0
    let range ← peek
    if range.value == "::" && !(← get).package then
      throw ⟨"E_PARSE", "a path with `::` in an expression requires package input", range.span⟩
    unless range.value == ".." || range.value == "..=" do
      throw ⟨"E_UNSUPPORTED", s!"a `for` loop runs over a range `a..b` or `a..=b`; found {range.description}", range.span⟩
    discard advance
    let last ← expression 0
    closed t (.range name first last (range.value == "..=") (← loopBody outputs))

  private partial def loopValue (outputs : Outputs) : Parser Expr := nested do
    let start := (← advance).span
    let body ← loopBody outputs
    node (.loop body) (← through start) body.depth

  /-- The brackets after a conditional with every arm or a floating-point
  block at the start of a statement. One expression in the brackets reads an
  item of the value. No expression, or a comma after the first one, makes a
  vector: the result of the block after the statement. -/
  private partial def brackets (value : Parser Expr) (control : Parser Statement) : Parser Form := do
    let start := (← advance).span
    if ← atToken "]" then
      return .before (← control) (← operators (← vector start #[]) 0)
    let first ← expression 0
    if ← atToken "]" then
      let value ← value
      discard advance
      let item ← node (.index value first) (← through value.span) (max value.depth first.depth)
      return .result (← operators item 0)
    discard (expect ",")
    return .before (← control) (← operators (← vector start #[first]) 0)

  /-- An `if`, `float` or `loop` at the start of a statement. It is the result of the
  block when the block ends after it, or when an operator takes its value. -/
  private partial def blockForm (outputs : Outputs) : Parser Form := nested do
    let t ← advance
    if t.value == "float" then
      let header := t.span.through (← peek).span
      let value ← native t.span outputs
      let next := (← peek).value
      let .block body := value.kind | throw ⟨"E_PARSE", "expected a floating-point block", t.span⟩
      -- No statement begins with `.` or `?`: a method of a vector and `?` take
      -- the value.
      if next == "}" || next == "as" || next == "?" || (← vectorMethod) ||
          ((power next > 0 || next == "(") && ((next != "-" && next != "(") || valued body)) then
        return .result (← operators value 0)
      -- A one-arm scope on the wire. The checker replays the header and
      -- removes the synthetic condition before it checks control flow.
      let control ← closed t (.choose ⟨.boolean true, header, 1⟩ body none)
      if next == "[" then return ← brackets (pure value) (pure control)
      return .statement control
    if t.value == "loop" then
      let body ← loopBody outputs
      if ← atToken "}" then return .result (← node (.loop body) (← through t.span) body.depth)
      return .statement (← closed t (.loop body))
    let conditional ← conditional t.span true outputs
    let next := (← peek).value
    if conditional.complete then
      let taken := power next > 0 || next == "("
      if next == "}" || (taken && ((next != "-" && next != "(") || conditional.valued)) ||
          next == ";" || next == "as" || next == "?" || (← vectorMethod) then
        return .result (← operators (← conditional.expression) 0)
      if next == "[" then return ← brackets conditional.expression conditional.statement
    if next == ";" then
      throw ⟨"E_PARSE", "the `if` statement ends at its `}`; remove this `;`", (← peek).span⟩
    return .statement (← conditional.statement)

  private partial def initializer (i : Nat) : Parser Expr := do
    unless ← streamMethod "show_or_exit" do return ← expression 0
    let t ← advance
    let .fromFn _ err := (← get).action | throw ⟨"E_EFFECT", "a stream write requires a callback", t.span⟩
    unless err == some t.value do throw ⟨"E_EFFECT", "expected the io.stderr receiver", t.span⟩
    discard (expect ".")
    discard (expect "show_or_exit")
    discard (expect "(")
    let value ← expression 0
    let stop ← expect ")"
    unless ← atToken ";" do
      throw ⟨"E_UNSUPPORTED", "show_or_exit must initialize a whole let", t.span.through stop⟩
    let file := (← get).file
    let fragment := { file with text := spelling file value.span, offset := value.span.start }
    let text := (← ofExcept (Macro.capture fragment (← get).limits)).stringify
    observe i (some text) (t.span.through stop)
    return value

  private partial def expression (minPower : Nat) : Parser Expr := nested do
    operators (← leading) minPower

  /-- A vector literal after its `[` and the items that are read already,
  each with its comma: the other items, then `]`. A comma can follow the last
  item. -/
  private partial def vector (start : Span) (read : Array Expr) : Parser Expr := do
    let mut items := read
    while !(← consume "]") do
      items := items.push (← expression 0)
      if ← consume "]" then break
      discard (expect ",")
    let span ← through start
    let limit := (← get).limits.vectorItems
    if items.size > limit then throw ⟨"E_LIMIT", s!"a vector literal has at most {limit} items", span⟩
    node (.vector items) span (items.foldl (fun d e => max d e.depth) 0)

  /-- A method of a vector or of a string after a value, when its tokens
  follow the value: `.len()`, `.get(i)`, `.byte_len()`, `.scalar_len()` or
  `.is_boundary(i)`. -/
  private partial def method (receiver : Expr) : Parser (Option Expr) := do
    unless ← vectorMethod do return none
    let name ← lookahead
    discard advance
    discard advance
    discard advance
    let args ← commaList ")" (expression 0)
    let span ← through receiver.span
    let (owner, expected) := match textMethods.lookup name.value with
      | some count => ("string", count)
      | none => ("vector", if name.value == "len" then 0 else 1)
    unless args.size == expected do
      throw ⟨"E_ARITY", s!"`{name.value}` of a {owner} expects {expected} argument{if expected == 1 then "" else "s"}, " ++
        s!"found {args.size}", name.span.through span⟩
    some <$> node (.method name.value receiver args) span (args.foldl (fun d e => max d e.depth) receiver.depth)

  /-- The calls, the indices, the methods, each `?` and the binary operators
  after a first operand. -/
  private partial def operators (first : Expr) (minPower : Nat) : Parser Expr := do
    let mut left := first
    let mut comparison := false
    repeat
      let t ← peek
      if t.value == "(" then
        discard advance
        left ← call left
        continue
      if t.value == "[" then
        discard advance
        let index ← expression 0
        discard (expect "]")
        left ← node (.index left index) (← through left.span) (max left.depth index.depth)
        continue
      if let some read ← method left then
        left := read
        continue
      if t.value == "?" then
        if ← ternary then
          throw ⟨"E_UNSUPPORTED", "`a ? b : c` is not supported; choose between values with `if … { … } else { … }`", t.span⟩
        discard advance
        left ← node (.propagate left) (← through left.span) left.depth
        continue
      let p := power t.value
      if p == 0 || p < minPower then break
      if p == 5 && comparison then
        throw ⟨"E_PARSE", "comparisons cannot be chained; use parentheses or combine comparisons with `&&`", t.span⟩
      discard advance
      let right ← expression (p+1)
      let kind := match t.value, (← get).policy with
        | "/", some start =>
          ExprKind.call "newmath::div" #[⟨.variable (policyName start), t.span, 1⟩, left, right]
        | op, _ => .binary op left right
      left ← node kind (left.span.through right.span) (max left.depth right.depth)
      comparison := p == 5
    return left

  private partial def arguments (direct : Bool) : Parser Arguments := do
    let mut args : Arguments := {}
    while !(← consume ")") do
      if direct && (← atToken "using") then
        if ← secondIs "=" then
          usesIndexed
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

  /-- A macro call after its name, at `!`. The tokens between the parentheses
  are tokens of the grammar of macros and IO, and no expression of this
  grammar. The kernel reads them from the file when it expands the call, so
  the tree has the name and the place of the call. -/
  private partial def macroCall (name : String) (start : Span) : Parser Expr := do
    discard advance
    let c ← get
    let first := c.token
    let mut p := c.next
    let mut depth := 0
    let mut last := first
    repeat
      let (t, next) ← ofExcept (lexQuoted c.file p)
      if t.kind == .eof then throw ⟨"E_PARSE", s!"unclosed macro call `{name}!(`", start.through first.span⟩
      p := next
      last := t
      if t.kind == .text then continue
      if ["(", "[", "{"].contains t.value then depth := depth + 1
      else if [")", "]", "}"].contains t.value then
        if depth == 0 then
          unless t.value == ")" do
            throw ⟨"E_PARSE", s!"expected `)` at the end of the macro call, found `{t.value}`", t.span⟩
          break
        depth := depth - 1
    let (token, next) ← ofExcept (lex c.file p)
    set { c with token, next, previous := last.span }
    node (.macroCall name) (← through start)

private partial def reference (t : Token) : Parser Expr := do
    let mut name := t.value
    if name == "self" && (← atToken "::") then
      if exactOperators.contains (← lookahead).value then
        discard advance
        name := name ++ "::" ++ (← identifier).value
    let package := (← get).package
    -- `ErrorKind::Name` is the kind of an IO error and `IOError::Name` a
    -- constructor of one, also in a program without a manifest.
    if package || name == "std" || name == "ErrorKind" || name == "IOError" then
      while ← atToken "::" do
        let calleeSpan ← through t.span
        discard advance
        if ← consume "<" then
          usesIndexed
          let first ← typePath
          let mut indices := #[first]
          let lookup := package && name == "finite::lookup"
          if lookup then discard (expect ">")
          else if ← consume "," then indices := indices ++ (← commaList ">" typePath)
          else discard (expect ">")
          discard (expect "(")
          let args ← arguments false
          let kind := if lookup then ExprKind.finiteLookup first args.items
            else .finiteCall (pathOf name calleeSpan) (.ordered indices) args.items
          return ← node kind (← through t.span) args.depth
        name := name ++ "::" ++ (← if package then pathComponent else identifier).value
    if ← atToken "!" then
      if ← secondIs "(" then
        unless (← get).macros do throw (macroError name (t.span.through (← peek).span) (← get).action)
        return ← macroCall name t.span
    node (.variable name) (← through t.span)

  /-- An `if` after its keyword. Only a statement can be without `else`, and
  only when its arm has no value. -/
  private partial def conditional (start : Span) (statement := false) (outputs : Outputs := .none) :
      Parser Conditional := do
    let condition ← expression 0
    let yes ← block outputs
    let bare := statement &&
      (yes.result.kind matches .unit | .conditional .. | .block _ | .loop _)
    if bare && !(← atToken "else") then
      return .link (← through start) condition yes (.last none)
    discard (expect "else")
    -- An else-if link ends exactly at its conditional.
    let no ← if ← atToken "if" then do
        modify fun c => { c with elseIf := c.elseIf + 1 }
        let link ← nested do conditional (← advance).span statement outputs
        modify fun c => { c with elseIf := c.elseIf - 1 }
        pure link
      else pure (.last (some (← block outputs)))
    return .link (← through start) condition yes no

  /-- A `match` after its word: the subject, then the arms in braces. -/
  private partial def choice (start : Span) : Parser Expr := do
    let subject ← expression 0
    discard (expect "{")
    let mut patterns := #[]
    let mut values := #[]
    let mut depth := subject.depth
    while !(← atToken "}") do
      patterns := patterns.push (← pattern)
      discard (expect "=>")
      let value ← expression 0
      values := values.push value
      depth := max depth value.depth
      unless ← consume "," do break
    let stop ← expect "}"
    if patterns.isEmpty then throw ⟨"E_MATCH", "empty match", start.through stop⟩
    node (.choice subject patterns values) (← through start) depth

  /-- Evaluate even a very long key just once. The kernel reconstructs the
  synthetic `let` and each division independently. -/
  private partial def newmath (start : Span) : Parser Expr := do
    let key ← expression 13
    let header := start.through key.span
    let outer := (← get).policy
    modify fun c => { c with policy := if zero key then none else some start.start }
    let body ← selecting "newmath" header block
    modify fun c => { c with policy := outer }
    let ask : Expr := ⟨.call "newmath::ask" #[key], header, key.depth + 1⟩
    let policy : Statement := ⟨.bind (.localName (policyName start.start) none) ask, header⟩
    -- The call, the let and the block each contribute an edge above the key.
    node (.block { body with statements := #[policy] ++ body.statements }) (← through start)
      (max body.depth (key.depth + 3))

  /-- `float NativeFast { … }`. The kernel resolves the call of the synthetic
  `let` and keeps nothing of it. -/
  private partial def native (start : Span) (outputs : Outputs := .none) : Parser Expr := do
    let profile ← advance
    let header := start.through profile.span
    unless profile.value == "NativeFast" do
      throw ⟨"E_UNSUPPORTED", s!"`{profile.value}` is not an executable profile of `monad::float`; write `float NativeFast \{ … }`", profile.span⟩
    let body ← selecting "float" header (block outputs)
    let marker : Expr := ⟨.call "float::native_fast" #[], header, 1⟩
    let mark : Statement := ⟨.bind (.localName s!"$float_{start.start}" none) marker, header⟩
    node (.block { body with statements := #[mark] ++ body.statements }) (← through start) (max body.depth 3)

  private partial def packed (start : Span) : Parser Expr := do
    if (← get).package && !(← atToken "{") then
      usesIndexed
      let package ← ty
      discard (expect "{")
      discard (expect "witness")
      discard (expect ":")
      let witness ← expression 0
      discard (expect ",")
      discard (expect "fields")
      discard (expect ":")
      discard (expect "[")
      let fields ← commaList "]" (expression 0)
      discard (consume ",")
      discard (expect "}")
      return ← node (.indexedPack package witness fields) (← through start)
        (fields.foldl (fun d e => max d e.depth) witness.depth)
    discard (expect "{")
    field "scheme"
    let scheme ← expression 0
    discard (expect ",")
    field "point"
    let point ← expression 0
    discard (consume ",")
    discard (expect "}")
    node (.pack scheme point) (← through start) (max scheme.depth point.depth)

  private partial def leading : Parser Expr := do
    if (← streamMethod "show_or_exit") || (← streamMethod "write_line_or_exit") then
      throw ⟨"E_EFFECT", "a stream method requires its statement position in a stream callback", (← peek).span⟩
    if ← atToken "{" then
      let body ← block
      return ← node (.block body) body.span body.depth
    let t ← advance
    let start := t.span
    match t.kind with
    | .text =>
      -- The lexer gives a literal without a closing quote no spelling.
      if t.value.isEmpty then throw ⟨"E_LEX", "unterminated string literal", start⟩
      return ← node (.text t.value) start
    | .floating =>
      if (← get).package then
        if t.value.startsWith "." then
          throw ⟨"E_LITERAL", s!"a floating-point literal begins with a digit; write `0{t.value}`", start⟩
        return ← node (.floating t.value) start
      throw ⟨"E_UNSUPPORTED", "floating-point literals are only supported as exact resource payloads inside f64(...) or complex(...); pure expressions require Nat or Int literals", start⟩
    | .number =>
      let digits := (t.value.dropWhile (· == '0')).toString
      return ← node (.integer (if digits.isEmpty then "0" else digits)) start
    | .name =>
      if let some message := unsupportedKeyword t.value then
        throw ⟨"E_UNSUPPORTED", message, start⟩
      match t.value with
      | "true" | "false" => return ← node (.boolean (t.value == "true")) start
      | "if" => return ← (← conditional start).expression
      | "pack" => return ← packed start
      | "fn" =>
        let params ← parens lambdaParam
        discard (expect "->")
        let result ← ty
        -- Independent lambdas cannot capture the enclosing policy.
        let { policy, selected, inLoop, .. } ← get
        modify fun c => { c with policy := none, selected := none, inLoop := false }
        let body ← block
        modify fun c => { c with policy, selected, inLoop }
        return ← node (.lambda params result body) (← through start) body.depth
      | _ =>
        if t.value == "match" && (← beginsSubject) then return ← choice start
        if t.value == "newmath" then
          if ← newmathHeader then return ← newmath start
        if t.value == "float" then
          if ← floatHeader then return ← native start
        if !keywords.contains t.value ||
            (t.value == "generic" && (← get).package && (← atToken "::")) then
          return ← reference t
    | .symbol =>
      if t.value == "-" || t.value == "!" then
        let operand ← expression 13
        return ← node (.unary t.value operand) (← through start) operand.depth
      if t.value == "(" then
        if ← consume ")" then return ← node .unit (← through start)
        let inner ← expression 0
        if ← atToken "," then
          throw ⟨"E_UNSUPPORTED", "tuples are not supported; `pair(a, b)` holds two values that are both Nat or both Int", start.through (← peek).span⟩
        let next ← peek
        if next.value == ".." || next.value == "..=" then
          throw ⟨"E_UNSUPPORTED", "a range is a part of a `for` loop and takes no parentheses and no methods; write " ++
            "`for i in a..b`, use `n - 1 - i` for the reversed order of `0..n`, and `k * i` for steps of `k`", next.span⟩
        let stop ← expect ")"
        return { inner with span := start.through stop }
      if t.value == "[" then return ← vector start #[]
      if t.value == "||" then throw ⟨"E_UNSUPPORTED", closureError, start⟩
    | .eof => pure ()
    throw ⟨"E_PARSE", s!"expected an expression, found {t.description}", start⟩
end

/-- Parse an expression fragment under the ordinary nesting and depth limits.
The caller checks the fragment's terminator. -/
def expressionFragment : Parser Expr := expression 0

end Vastitas.Frontend.Parser
