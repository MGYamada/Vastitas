import Std.Data.HashSet.Basic
import cli.Frontend.Lexer

/-! Token operations, names, and the type grammar shared by declarations and
expressions. The cursor never advances into a different physical file. -/
namespace Vastitas.Frontend

def builtins : List String :=
  ["Affine", "Base", "origin", "id", "compose", "apply", "dim", "int", "pair", "pair_first", "pair_second",
   "f32_of_int", "f64_of_int", "floor_int", "complex", "real_part", "imag_part"]

def keywords : List String :=
  ["fn", "let", "unpack", "as", "pack", "if", "else", "true", "false", "return", "while",
   "for", "loop", "mut", "generic", "method", "domain", "requires", "abstract", "type", "subtype"]

def exactOperators : List String := ["add", "sub", "neg", "mul", "div"]

def scalar (name : String) : Bool := ["Nat", "Int", "Bool", "Unit"].contains name
/-- The integer types of a fixed width. Each is a name and not a reserved
word: it is a type where a type stands alone. -/
def fixedWidth (name : String) : Bool := ["I64", "I32", "U8", "USize", "U64"].contains name
/-- The error types of one number. Each is a name and not a reserved word. -/
def errorCode (name : String) : Bool := ["ErrorKind", "UTF8Error"].contains name
/-- The error types: those of one number and `IOError`. Each is a name and
not a reserved word. -/
def errorType (name : String) : Bool := errorCode name || name == "IOError"
/-- The types of the libraries of IO and of UTF-8: the error types and the
string type `String`. Each is a name and not a reserved word. -/
def libraryType (name : String) : Bool := errorType name || name == "String"
/-- A name that is a type where a type stands alone and nothing of the module
has the name: an integer type of a fixed width, an error type or the string
type. -/
def namedType (name : String) : Bool := fixedWidth name || libraryType name
def setting (name : String) : Bool := name == "Scheme" || name == "CInfScheme"
def ring (name : String) : Bool := name == "CInfReal"
def abstractSelector (name : String) : Bool := name == "Any" || name == "Number"
def concreteType (name : String) : Bool :=
  scalar name || setting name || ["Point", "Morphism", "Pointed", "Fn", "Pair"].contains name

def reserved (name : String) : Bool :=
  name.startsWith "__vastitas_" || builtins.contains name || keywords.contains name ||
  concreteType name || abstractSelector name || ring name

def formatName (name : String) : Bool :=
  name.toSlice.front?.any (fun c => c.isAlpha || c == '_') &&
    name.all (fun c => c.isAlphanum || c == '_') && !reserved name && name != "_"

def privateName (span : Span) : Diagnostic :=
  ⟨"E_RESERVED", "the `__vastitas_` prefix is reserved for compiler-generated names", span⟩

def unsupportedKeyword (name : String) : Option String :=
  match name with
  | "return" => some "`return` is not supported; the final expression of a block is its result"
  | "while" | "for" => some s!"a `{name}` loop is a statement and has no value"
  | "loop" => some "a `loop` with a value is allowed only as the whole value of a `let` or an assignment, or at the end of a block"
  | "mut" => some "`mut` is allowed only in `let mut`"
  | _ => none

structure Cursor where
  limits : Limits
  file : Source
  token : Token
  next : Position
  /-- Package input has modules, qualified names and indexed syntax. -/
  package : Bool := false
  /-- The current module is the root module, which can hold `fn main`. -/
  entry : Bool := true
  /-- The host lends these streams to the current StdIO callback. -/
  action : Entry := .direct
  previous : Span := {}
  nesting : Nat := 0
  elseIf : Nat := 0
  /-- The statements belong to the body of a loop. There `break` and
  `continue`, which are names otherwise, begin a statement. -/
  inLoop : Bool := false
  /-- The start of the innermost `newmath` header whose policy divides. -/
  policy : Option Nat := none
  /-- The word of the innermost `newmath` or `float` block. -/
  selected : Option String := none
  /-- The starts of the `{` whose block an `else` follows, from the first signed
  `newmath` header on. -/
  elses : Option (Std.HashSet Nat) := none
  indexed : Bool := false
  observations : Array Observation := #[]
  /-- The text is the proposal of a file with macros or IO. There a macro
  call is an expression whose tokens the kernel reads. -/
  macros : Bool := false
  deriving Inhabited

abbrev Parser := EStateM Diagnostic Cursor

namespace Parser

@[inline] def peek : Parser Token := return (← get).token
@[inline] def atToken (s : String) : Parser Bool := return (← peek).value == s
@[inline] def previous : Parser Span := return (← get).previous
@[inline] def through (s : Span) : Parser Span := return s.through (← previous)

def lookahead (n : Nat := 1) : Parser Token := do
  let cursor ← get
  let mut p := cursor.next
  let mut token := cursor.token
  for _ in [:n] do
    let (t, next) ← ofExcept (lex cursor.file p (token.value == ":"))
    token := t
    p := next
  return token

def secondIs (s : String) : Parser Bool := return (← lookahead).value == s

def advance : Parser Token := do
  let c ← get
  let t := c.token
  unless t.kind == .eof do
    let (token, next) ← ofExcept (lex c.file c.next (c.token.value == ":"))
    set { c with token, next, previous := t.span }
  return t

def consume (s : String) : Parser Bool := do
  unless ← atToken s do return false
  discard advance
  return true

def expect (s : String) : Parser Span := do
  let t ← peek
  unless t.value == s do
    throw ⟨"E_PARSE", s!"expected `{s}`, found {t.description}", t.span⟩
  return (← advance).span

/-- Only a type closer can split the longest-match token `>=`. -/
def closeType : Parser Span := do
  let t ← peek
  if t.value != ">=" then return ← expect ">"
  let s := t.span
  let closer := { s with stop := s.start + 1 }
  let eq := { s with start := s.start + 1, column := s.column + 1 }
  modify fun c => { c with token := ⟨.symbol, "=", eq⟩, previous := closer }
  return closer

def commaList (close : String) (item : Parser α) : Parser (Array α) := do
  let mut items := #[]
  while !(← consume close) do
    items := items.push (← item)
    if ← consume close then break
    discard (expect ",")
  return items

def parens (item : Parser α) : Parser (Array α) := do
  discard (expect "(")
  commaList ")" item

def identifier : Parser Token := do
  let t ← advance
  let name := t.value
  if ["while", "for", "loop", "mut"].contains name then
    throw ⟨"E_RESERVED", s!"`{name}` is reserved and cannot be used as a name", t.span⟩
  if name == "return" then
    throw ⟨"E_UNSUPPORTED", (unsupportedKeyword name).getD "", t.span⟩
  if t.kind != .name || keywords.contains name then
    throw ⟨"E_PARSE", "expected an identifier", t.span⟩
  return t

/-- Also for the name that a `use` without `as` binds. The names of modules and
paths are reserved without packages too. The kernel rejects them at the whole
declaration or statement, the frontend at the name (#747). -/
def checkBinding (name : String) (span : Span) : Except Diagnostic Unit := do
  if builtins.contains name then
    let reason := match name with
      | "int" => "Nat-to-Int conversion"
      | "pair" | "pair_first" | "pair_second" => "Pair construction or projection"
      | "f32_of_int" | "f64_of_int" | "floor_int" | "complex" | "real_part" | "imag_part" => "scalar operations"
      | _ => "geometry operations"
    throw ⟨"E_RESERVED", s!"`{name}` is reserved for builtin {reason}; choose another declaration or binding name", span⟩
  if reserved name || ["mod", "use", "pub", "self", "super"].contains name then
    throw ⟨"E_RESERVED", s!"`{name}` is reserved and cannot be used as a declaration or binding name", span⟩

/-- The target of an assignment. No declaration can bind these names, so a
message must not advise one. -/
def checkAssigned (name : String) (span : Span) : Except Diagnostic Unit := do
  if keywords.contains name then
    throw ⟨"E_RESERVED", s!"`{name}` is reserved and cannot be used as a name", span⟩
  checkBinding name span

def bindingName : Parser Token := do
  let t ← identifier
  ofExcept (checkBinding t.value t.span)
  if let .fromFn out err := (← get).action then
    if out == some t.value || err == some t.value then
      throw ⟨"E_EFFECT", "a stream parameter cannot be rebound", t.span⟩
  return t

/-- The keyword `generic` can still name a module in a path. -/
def pathComponent : Parser Token := do
  if ← atToken "generic" then advance else identifier

/-- The components after the first one of a path that starts at `span`. -/
def qualified (first : String) (span : Span) : Parser Path := do
  let mut parts := #[first]
  while ← consume "::" do parts := parts.push (← pathComponent).value
  return ⟨parts, ← through span⟩

def typePath : Parser Path := do
  if (← get).package then
    let t ← pathComponent
    return ← qualified t.value t.span
  let t ← identifier
  if ← consume "::" then
    discard identifier
    while ← consume "::" do discard identifier
    throw ⟨"E_NAME", "qualified type paths require package input", ← through t.span⟩
  return ⟨#[t.value], t.span⟩

def usesIndexed : Parser Unit := modify fun c => { c with indexed := true }

def nested (action : Parser α) : Parser α := do
  let n := (← get).limits.nesting
  if (← get).nesting ≥ n then
    let message := if 2 * (← get).elseIf > n then
        s!"`else if` chain exceeds the supported nesting limit; a standalone chain supports at most {n-2} conditions, and enclosing expressions also consume nesting budget"
      else s!"combined type/expression nesting exceeds the supported limit of {n}"
    throw ⟨"E_LIMIT", message, (← peek).span⟩
  modify fun c => { c with nesting := c.nesting + 1 }
  let result ← action
  modify fun c => { c with nesting := c.nesting - 1 }
  return result

/-- The source text of `span` with one space for each run of whitespace. -/
def label (src : Source) (span : Span) : String := Id.run do
  let text := String.Pos.Raw.extract src.text ⟨span.start - src.offset⟩ ⟨span.stop - src.offset⟩
  let mut out := ""
  let mut space := false
  for c in text do
    if whitespace c then space := !out.isEmpty
    else
      if space then out := out.push ' '
      out := out.push c
      space := false
  return out

private def index : Parser Index := do
  let t ← identifier
  if t.value == "Base" then
    discard (expect "(")
    let r ← typePath
    discard (expect ")")
    return .base (joined r.parts)
  if t.value.startsWith "__vastitas_" then throw (privateName t.span)
  if reserved t.value then
    throw ⟨"E_TYPE", "an endpoint index must name an object or use Base(K)", t.span⟩
  return .name t.value

private def callable : Ty → Bool
  | .named name => scalar name
  | .function .. | .finiteHom .. | .real _ | .complex _ => true
  | _ => false

/-- One or more applications of a selected endofunctor to a static object.
Angle brackets cannot occur in a source identifier, so `T<>` is unambiguous. -/
private partial def homEndpoint : Parser Path := do
  let endpoint ← typePath
  unless ← consume "<" do return endpoint
  unless endpoint.parts.size > 1 && endpoint.parts.back! == "T" do
    throw ⟨"E_TYPE", "a Hom endpoint application requires a selected Monad's T", endpoint.span⟩
  let argument ← nested homEndpoint
  let stop ← closeType
  return ⟨endpoint.parts.pop.push "T<>" ++ argument.parts, endpoint.span.through stop⟩

private def indexedType (first : Token) : Parser Ty := do
  usesIndexed
  let family ← qualified first.value first.span
  discard (expect "<")
  if family.parts == #["Hom"] then
    let category ← typePath
    discard (expect ",")
    let source ← homEndpoint
    discard (expect ",")
    let target ← homEndpoint
    discard closeType
    return .finiteHom category source target
  if family.parts == #["Object"] then
    let domain ← typePath
    discard (expect ",")
    let marker ← typePath
    discard closeType
    return .indexedObject domain marker
  let closes := do
    let t ← peek
    return t.value == ">" || t.value == ">="
  let mut args := #[]
  while !(← closes) do
    let t ← peek
    if t.kind == .number then args := args.push (.natural (← advance).value)
    else args := args.push (.name (← typePath))
    unless ← consume "," do break
  discard closeType
  return .indexedApply family args

/-- A represented scalar after its first word. Both words are contextual. -/
private def represented (first : Token) : Parser Ty := do
  discard (expect "<")
  let target ← advance
  discard closeType
  if target.value == "CC" then return .complex first.value
  unless target.value == "RR" do
    throw ⟨"E_TYPE", "a numerical representation target must be RR or CC", target.span⟩
  return .real first.value

/-- The types of the values that an option or a result holds, as a message names them. -/
def heldTypes : String :=
  "`Nat`, `Int`, an integer of a fixed width, `ErrorKind`, `UTF8Error`, `IOError`, `String`, a pair, a vector " ++
    "or an option"

/-- Whether a type has the form of a pure type, which the request names as
the part of an option or a result. The kernel decides which of them a part
can be. -/
def pureForm : Ty → Bool
  | .named name => scalar name || namedType name
  | .pair _ | .option _ | .vec _ | .result .. | .real _ | .complex _ => true
  | _ => false

partial def ty : Parser Ty := nested do
  if ← atToken "fn" then
    throw ⟨"E_PARSE", "function types use Fn<Input, Output>; fn(...) -> ... introduces a function expression",
      (← advance).span⟩
  let t ← identifier
  let name := t.value
  -- `Option` is a name. Before `<` in a type it is the option type.
  if name == "Option" && (← atToken "<") then
    discard (expect "<")
    let first ← peek
    let payload ← ty
    -- The kernel names a payload type without an object, such as `Bool`.
    -- Its request has no place for a payload that is no pure type.
    unless pureForm payload do
      throw ⟨"E_UNSUPPORTED", s!"the payload of an option is {heldTypes}", first.span⟩
    discard closeType
    return .option payload
  -- `Result` is a name. Before `<` in a type it is the result type.
  if name == "Result" && (← atToken "<") then
    discard (expect "<")
    let first ← peek
    let value ← ty
    discard (expect ",")
    let second ← peek
    let error ← ty
    -- The kernel names a part without an object, as for an option.
    for (part, place) in [(value, first), (error, second)] do
      unless pureForm part do
        throw ⟨"E_UNSUPPORTED", s!"the value and the error of a result are {heldTypes}", place.span⟩
    discard closeType
    return .result value error
  -- `Vec` is a name. Before `<` and a scalar type it is the type of a vector.
  -- `Vec<X>` with another name is a type of the program.
  if name == "Vec" && (← atToken "<") && ["Int", "Nat", "Bool", "Unit", "I64", "U8"].contains (← lookahead).value then
    discard (expect "<")
    let item ← advance
    unless item.value == "Int" do throw ⟨"E_UNSUPPORTED", "the items of a vector are `Int`", item.span⟩
    discard closeType
    return .vec (.named "Int")
  if (← get).package then
    if (name == "F32" || name == "F64") && (← atToken "<") then return ← represented t
    if (← atToken "::") || name == "Object" ||
        (!concreteType name && !abstractSelector name && (← atToken "<")) then
      return ← indexedType t
  if scalar name || setting name then return .named name
  if namedType name then return .named name
  match name with
  | "Pair" =>
    discard (expect "<")
    let el ← identifier
    if el.value != "Nat" && el.value != "Int" then
      throw ⟨"E_TYPE", "Pair elements must be Nat or Int", el.span⟩
    discard closeType
    return .pair el.value
  | "Fn" =>
    discard (expect "<")
    let component := do
      let start := (← peek).span
      let type ← ty
      return (type, ← through start)
    let grouped ← consume "("
    let params ← if grouped then commaList ")" component else pure #[← component]
    discard (expect ",")
    let result ← component
    if !grouped && (← atToken ",") then
      unless [">", ">="].contains (← lookahead).value do
        throw ⟨"E_PARSE", "expected `>`, found `,`; help: a function type with several inputs has them in parentheses, as in `Fn<(Int, Int), Int>`",
          (← peek).span⟩
    let stop ← closeType
    let mut position := 0
    for (type, span) in params.push result do
      position := position + 1
      unless callable type do
        let place := if position > params.size then "the result" else s!"parameter {position}"
        let help := match type with
          | .pair .. => "; help: a function with a pair in its signature can be called by name, but not passed as an `Fn` value"
          | _ => ""
        throw ⟨"E_TYPE", s!"Fn signatures support scalars, finite Hom and recursive Fn types; {place} is `{label (← get).file span}`{help}",
          t.span.through stop⟩
    return .function (params.map (·.1)) result.1
  | "Point" | "Morphism" =>
    discard (expect "<")
    let a ← index
    discard (expect ",")
    let b ← index
    discard closeType
    return if name == "Point" then .point a b else .morphism a b
  | "Pointed" =>
    discard (expect "<")
    let a ← identifier
    discard (expect ",")
    let b ← typePath
    discard closeType
    unless setting a.value do
      throw ⟨"E_TYPE", "Pointed expects a geometric setting and coefficient path", t.span⟩
    return .pointed a.value (joined b.parts)
  | "F32" | "F64" =>
    let help := if (← get).package then s!"write `{name}<RR>` for a represented real"
      else "put the source in a package and pass `--manifest-path Vastitas.toml`"
    throw ⟨"E_UNSUPPORTED", s!"type `{name}` is not supported; help: {help}", t.span⟩
  | _ => throw ⟨"E_UNSUPPORTED", s!"type `{name}` is not supported", t.span⟩

/-- The name of a function parameter, with advice for `mut` before it. -/
def parameterName : Parser Token := do
  let t ← peek
  if t.value == "mut" then
    let name ← lookahead
    if name.kind == .name then
      let copy := if name.value == "m" then "k" else "m"
      throw ⟨"E_UNSUPPORTED", s!"a parameter does not change; copy it to a variable of another name, such as `let mut {copy} = {name.value};`",
        t.span.through name.span⟩
  bindingName

def lambdaParam : Parser Param := do
  let t ← parameterName
  discard (expect ":")
  let ty ← ty
  return ⟨t.value, ty, ← through t.span⟩

end Parser
end Vastitas.Frontend
