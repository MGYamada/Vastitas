import VastitasKernel.SourceText
import VastitasKernel.FloatLiteral
import VastitasKernel.Keywords

set_option autoImplicit false

/-! Unexpanded syntax for ordinary functions with IO effects. Token marks
are allocated by expansion, never decoded from the wire. The same forest
supports arbitrary balanced input to stringify and expression fragments. -/
namespace VastitasKernel.Effects

abbrev Check := Except Diagnostic

def problem (code message : String) (span : Span := {}) : Diagnostic :=
  { code, message, span }

def requireAt (ok : Bool) (span : Span) (message : String) (code := "E_PARSE") : Check Unit :=
  if ok then .ok () else .error (problem code message span)

def tokenLimit := 65536

structure Scope where
  owner : String := ""
  path : List String := []
  deriving BEq, Inhabited, Hashable, Repr

def Scope.key (s : Scope) (name : String) : String :=
  String.intercalate "::" (s.owner :: s.path ++ [name])

structure Tok where
  text : String := ""
  span : Span := {}
  scope : Scope := {}
  mark : Nat := 0
  /-- Group size including the opening and closing tokens. -/
  size : Nat := 1
  gap : Bool := false
  /-- Grouping inserted around an expression splice never prints. -/
  hidden : Bool := false
  /-- Only the expander can manufacture an already-decoded string. -/
  decoded : Option String := none
  /-- Filled only by definition-site resolution. -/
  callee : Option Nat := none
  deriving Inhabited, Repr

def identifier (s : String) : Bool :=
  s.toSlice.front?.any (fun c => c.isAlpha || c == '_') &&
    s.all (fun c => c.isAlphanum || c == '_')

def binding (s : String) : Bool :=
  identifier s && s != "_" && !s.startsWith "__vastitas_" && !strictKeywords.contains s &&
    !["macro", "quote", "match", "package", "self", "super", "use", "mod", "pub",
      "Int", "Nat", "Unit", "Bool", "Pair", "Fn", "String", "StdIO", "StdIn", "StdOut", "StdErr",
      "U8", "USize", "U64", "I32", "I64", "Result", "Option", "IOError", "UTF8Error", "Vec", "Some", "None", "Ok", "Err",
      "int", "pair", "pair_first", "pair_second",
      "f32_of_int", "f64_of_int", "floor_int", "complex", "real_part", "imag_part",
      "Affine", "Base", "origin", "id", "compose",
      "apply", "dim", "Scheme", "CInfScheme", "Point", "Morphism", "Pointed", "Any", "Number",
      "QQ", "CInfReal"].contains s

def Tok.number (t : Tok) : Bool := !t.text.isEmpty && t.text.all Char.isDigit

def Tok.floating (t : Tok) : Bool :=
  (t.text.front.isDigit || (t.text.front == '.' && t.text.length > 1 && (t.text.drop 1).front.isDigit)) && !t.number

def Tok.string (t : Tok) : Bool := t.decoded.isSome || t.text.startsWith "\""

def Tok.literal (t : Tok) : Bool :=
  t.string || t.number || t.floating || t.text == "true" || t.text == "false"

def Tok.readString (t : Tok) : Check String := do
  if let some s := t.decoded then return s
  requireAt t.string t.span "expected a string literal"
  let mut value := ""
  let mut escape := false
  for c in (t.text.drop 1).dropEnd 1 do
    if escape then
      let ch ← match c with
        | '0' => pure (Char.ofNat 0)
        | 'n' => pure '\n'
        | 't' => pure '\t'
        | 'r' => pure '\r'
        | '"' | '\\' => pure c
        | _ => throw (problem "E_LEX" "unknown string escape" t.span)
      value := value.push ch
      escape := false
    else if c == '\\' then escape := true
    else value := value.push c
  if escape then throw (problem "E_LEX" "unterminated escape" t.span)
  return value

abbrev Tokens := Array Tok

namespace Tokens

def token (ts : Tokens) (i : Nat) : Tok :=
  ts[i]?.getD {span := (ts.back?.getD {}).span}

def val (ts : Tokens) (i : Nat) : String := (token ts i).text
def site (ts : Tokens) : Span := (token ts 0).span
def slice (ts : Tokens) (i j : Nat) : Tokens := ts.extract i j
def rest (ts : Tokens) (i : Nat) : Tokens := ts.extract i ts.size
def inside (ts : Tokens) (i : Nat) : Tokens := ts.extract (i+1) (i + (token ts i).size - 1)
def after (ts : Tokens) (i : Nat) : Nat := i + (token ts i).size

def expect (ts : Tokens) (i : Nat) (value : String) : Check Unit :=
  requireAt (val ts i == value) (token ts i).span s!"expected '{value}'"

def name (ts : Tokens) (i : Nat) (wildcard := false) : Check Tok := do
  let t := token ts i
  let message := if identifier t.text && t.text != "_" then
      s!"'{t.text}' is reserved in a module with macros or IO; use another name"
    else "expected a binding name"
  requireAt (binding t.text || (wildcard && t.text == "_")) t.span message "E_RESERVED"
  return t

def top (ts : Tokens) : Array Nat := Id.run do
  let mut last := 0
  let mut out := #[]
  for t in ts, i in [:ts.size] do
    if i < last then continue
    out := out.push i
    last := i + t.size
  return out

def find (ts : Tokens) (s : String) (start := 0) : Option Nat :=
  ts.top.find? fun i => i ≥ start && ts.val i == s

/-- Split at top-level commas. Angle brackets delimit types in a type
list, an explicit application after `::` or a callback result. Outside
these positions `<` and `>` can be comparisons in adjacent arguments. -/
def comma (ts : Tokens) (types := false) : Check (Array Tokens) := do
  let mut start := 0
  let mut parts := #[]
  let mut depth := 0
  let mut resultType := false
  for i in ts.top do
    let t := ts.token i
    if t.text == "->" then resultType := true
    if t.text == "{" || t.text == "!" then resultType := false
    let inType := types || resultType || depth > 0
    if t.text == "<" && (inType || (i > 0 && ts.val (i-1) == "::")) then
      depth := depth + 1
    else if t.text == ">" && inType then
      requireAt (depth > 0) t.span "unexpected closing angle bracket"
      depth := depth - 1
    if depth == 0 && t.text == "," then
      requireAt (i > start) t.span "empty argument"
      parts := parts.push (ts.extract start i)
      start := i+1
  requireAt (depth == 0) ts.site "unclosed type argument list"
  if start < ts.size then parts := parts.push (ts.rest start)
  return parts

private def closing : String → Option String
  | "(" => some ")"
  | "{" => some "}"
  | "[" => some "]"
  | _ => none

def group (ts : Tokens) : Check Tokens := do
  let mut stack : Array (Nat × String) := #[]
  let mut out := #[]
  for t in ts, i in [:ts.size] do
    if let some endToken := closing t.text then
      requireAt (stack.size < Limits.typeNesting) t.span "delimiter nesting limit exceeded" "E_LIMIT"
      stack := stack.push (i, endToken)
    else if [")", "}", "]"].contains t.text then
      let some (j, expected) := stack.back? | throw (problem "E_PARSE" "unmatched delimiter" t.span)
      requireAt (expected == t.text) t.span "mismatched delimiter"
      out := out.modify j fun x => { x with size := i-j+1 }
      stack := stack.pop
    out := out.push { t with size := 1 }
  if let some (i, _) := stack.back? then throw (problem "E_PARSE" "unclosed delimiter" (ts.token i).span)
  return out

/-- A token tree can quote literal spellings from other source profiles.
Recognizing their extent does not introduce a floating-point type into the
exact integer evaluator. In particular the dots of a range stay separate. -/
private def numericEnd (r : ManifestMetadata.Reader) (start : String.Pos.Raw) :
    Except String String.Pos.Raw := do
  let signed := fun p => if (r.peek p).any ['+', '-'].contains then r.next p else p
  let digits := r.skip Char.isDigit start
  if r.extract start digits == "0" && (r.peek digits).any ['x', 'X'].contains then
    let p := r.skip (fun c => c.isHexDigit || c == '.') (r.next digits)
    unless (r.peek p).any ['p', 'P'].contains do throw "hexadecimal payload without exponent"
    return r.skip (fun c => c.isAlphanum || c == '_') (signed (r.next p))
  let point := r.peek digits == some '.' && r.peek (r.next digits) != some '.'
  let decimal := if point then r.skip Char.isDigit (r.next digits) else digits
  let exponent := (r.peek decimal).any ['e', 'E'].contains
  let stop := if exponent then r.skip Char.isDigit (signed (r.next decimal)) else decimal
  if r.peek stop == some 'f' then
    let second := r.next stop
    let last := r.next second
    if (r.peek second == some '3' && r.peek last == some '2') ||
        (r.peek second == some '6' && r.peek last == some '4') then return r.next last
  if !point && !exponent && (r.peek stop).any (fun c => c.isAlpha || c == '_') then
    throw "invalid decimal token"
  return stop

/-- Recover the scanner's multi-byte punctuation and numeric tokens. The
source reader independently validates comments, positions and line breaks. -/
private def next (f : SourceText.File) (c : SourceText.Cursor) :
    Except String (String × Span × SourceText.Cursor) := do
  let t ← f.next c
  let start : String.Pos.Raw := ⟨t.span.start - f.base⟩
  let mut stop := t.after
  match t.kind with
  | .eof => return ("", t.span, stop)
  | .symbol ch =>
    if ch.isDigit || (ch == '.' && (f.input.peek stop.pos).any Char.isDigit) then
      let e ← numericEnd f.input start
      stop := stop.ascii (e.byteIdx - stop.pos.byteIdx)
    else
      unless "(){}[]<>,:;=+-*/!.^&$?|".contains ch do throw "unsupported punctuation"
      if let some b := f.input.peek stop.pos then
        let pair := String.ofList [ch,b]
        if ["->", "=>", "==", "!=", "<=", ">=", "&&", "||", "<:", ".."].contains pair then
          stop := stop.ascii 1
          if pair == ".." && f.input.peek stop.pos == some '=' then stop := stop.ascii 1
        else if ch == '|' || pair == "/=" then throw "unsupported operator"
  | _ => pure ()
  return (f.input.extract start stop.pos, { t.span with «end» := f.base + stop.pos.byteIdx }, stop)

/-- Original contiguous tokens already have a lexical boundary. At a
splice, check the same scanner's first token to keep adjacent identifiers,
punctuation and comment prefixes from acquiring a different spelling. -/
private def joins (a b : Tok) : Bool :=
  if a.mark == b.mark && a.span.end == b.span.start then false
  else match next (SourceText.File.ofText (a.text ++ b.text) 0) {} with
    | .ok (spelling, _, _) => spelling != a.text
    | .error _ => true

def stringify (ts : Tokens) : String := Id.run do
  let mut text := ""
  let mut gap := false
  let mut previous : Option Tok := none
  for t in ts do
    gap := gap || t.gap
    if t.hidden then continue
    if let some left := previous then
      if gap || joins left t then text := text.push ' '
    text := text ++ t.text
    gap := false
    previous := some t
  return text

def scan (s : String) (base : Nat) (scope : Scope) : Check Tokens := do
  let f := SourceText.File.ofText s base
  let mut c : SourceText.Cursor := {}
  let mut out := #[]
  for _ in [:tokenLimit+1] do
    let (text, span, cursor) ← (next f c).mapError fun why =>
      problem "E_LEX" why ⟨base+c.pos.byteIdx, base+c.pos.byteIdx, c.line, c.column⟩
    if text.isEmpty then return ← group out
    out := out.push { text, span, scope, gap := base+c.pos.byteIdx < span.start }
    c := cursor
  throw (problem "E_LIMIT" "token limit exceeded")

end Tokens

inductive Stream where
  | input | output | err
  deriving Inhabited, Repr, BEq, DecidableEq

def Stream.name : Stream → String
  | .input => "stdin"
  | .output => "stdout"
  | .err => "stderr"

def Stream.ofName : String → Option Stream
  | "stdin" => some .input
  | "stdout" => some .output
  | "stderr" => some .err
  | _ => none

inductive HandleKind where
  | file | reader | writer
  deriving Repr, Inhabited, BEq, DecidableEq

def HandleKind.display : HandleKind → String
  | .file => "File"
  | .reader => "BufReader<File>"
  | .writer => "BufWriter<File>"

inductive Ty where
  | int | nat | bool | unit | i64 | string | token | mutString | ioError | utf8Error
  | u8 | usize | u64 | i32 | bytes | mutBytes | mutVec
  | path | pathBuf | osStr | osString | errorKind | ioErrorRef
  | handle (kind : HandleKind) (byRef : Bool)
  | options | optionsRef | seekFrom | intoInnerError
  | real (format : BinaryFloat.Format)
  | complex (format : BinaryFloat.Format)
  | stream (kind : Stream)
  | pair (element : Ty)
  | vec (element : Ty)
  | option (element : Ty)
  | result (value error : Ty)
  | action (value : Ty)
  deriving Repr, Inhabited, BEq, DecidableEq

namespace Ty

def display : Ty → String
  | .int => "Int"
  | .nat => "Nat"
  | .bool => "Bool"
  | .unit => "Unit"
  | .i64 => "I64"
  | .i32 => "I32"
  | .handle kind byRef => (if byRef then "&mut " else "") ++ kind.display
  | .options => "OpenOptions"
  | .optionsRef => "&mut OpenOptions"
  | .seekFrom => "SeekFrom"
  | .intoInnerError => "IntoInnerError<BufWriter<File>>"
  | .path => "&Path"
  | .pathBuf => "PathBuf"
  | .osStr => "&OsStr"
  | .osString => "OsString"
  | .errorKind => "ErrorKind"
  | .ioErrorRef => "&IOError"
  | .u8 => "U8"
  | .usize => "USize"
  | .u64 => "U64"
  | .bytes => "&[U8]"
  | .mutBytes => "&mut [U8]"
  | .mutVec => "&mut Vec<U8>"
  | .real f => f.label ++ "<RR>"
  | .complex f => f.label ++ "<CC>"
  | .string => "String"
  | .token => "&String"
  | .mutString => "&mut String"
  | .ioError => "IOError"
  | .utf8Error => "UTF8Error"
  | .stream s => "&mut " ++ match s with | .input => "StdIn" | .output => "StdOut" | .err => "StdErr"
  | .pair t => "Pair<" ++ t.display ++ ">"
  | .vec t => "Vec<" ++ t.display ++ ">"
  | .option t => "Option<" ++ t.display ++ ">"
  | .result t e => "Result<" ++ t.display ++ ", " ++ e.display ++ ">"
  | .action t => "StdIO<" ++ t.display ++ ">"

def capability : Ty → Bool
  | .stream _ | .mutString | .mutVec | .mutBytes | .handle _ true | .optionsRef => true
  | _ => false

def borrowed : Ty → Bool
  | .token | .bytes | .mutBytes | .path | .osStr | .ioErrorRef => true
  | .option t | .action t => t.borrowed
  | .result t e => t.borrowed || e.borrowed
  | _ => false

def obligation : Ty → Bool
  | .result .. | .action _ => true
  | .option t => t.obligation
  | _ => false

/-- An owner can leave scope unused, but cannot be duplicated. -/
def affine : Ty → Bool
  | .vec .u8 | .mutBytes | .pathBuf | .osString | .handle _ false | .options | .intoInnerError => true
  | .option t => t.affine
  | .result a b => a.affine || b.affine
  | _ => false

def handleKind? : Ty → Option HandleKind
  | .handle k _ => some k
  | _ => none

def ownsFile : Ty → Bool
  | .handle _ false | .intoInnerError => true
  | .option t => t.ownsFile
  | .result a b => a.ownsFile || b.ownsFile
  | _ => false

def unsigned : Ty → Bool
  | .u8 | .usize | .u64 => true
  | _ => false

def pathLike : Ty → Bool
  | .path | .pathBuf | .osStr | .osString => true
  | .string | .token => true
  | _ => false

def byteSequence : Ty → Bool
  | .vec .u8 | .bytes | .mutBytes => true
  | _ => false

def computation : Ty → Bool
  | .action _ => true
  | .option t => t.computation
  | .result t e => t.computation || e.computation
  | _ => false

def text : Ty → Bool
  | .token | .string => true
  | _ => false

def integer : Ty → Bool
  | .int | .nat | .i64 | .i32 | .u8 | .usize | .u64 => true
  | _ => false

def parse : Nat → Tokens → Check Ty
  | 0, ts => .error (problem "E_LIMIT" "type nesting limit exceeded" ts.site)
  | fuel+1, ts => do
    let invalid := problem "E_TYPE" "expected a supported value or capability type" ts.site
    if ts.size == 1 then
      match ts.val 0 with
      | "Int" => return .int
      | "Nat" => return .nat
      | "Bool" => return .bool
      | "Unit" => return .unit
      | "String" => return .string
      | "I64" => return .i64
      | "I32" => return .i32
      | "PathBuf" => return .pathBuf
      | "OsString" => return .osString
      | "ErrorKind" => return .errorKind
      | "File" => return .handle .file false
      | "OpenOptions" => return .options
      | "SeekFrom" => return .seekFrom
      | "U8" => return .u8
      | "USize" => return .usize
      | "U64" => return .u64
      | "IOError" => return .ioError
      | "UTF8Error" => return .utf8Error
      | _ => throw invalid
    if ts.val 0 == "&" then
      if ts.size == 2 && ts.val 1 == "String" then return .token
      match ts.toList.map (·.text) with
      | ["&","mut","File"] => return .handle .file true
      | ["&","mut","BufReader","<","File",">"] => return .handle .reader true
      | ["&","mut","BufWriter","<","File",">"] => return .handle .writer true
      | ["&","Path"] => return .path
      | ["&","IOError"] => return .ioErrorRef
      | ["&","OsStr"] => return .osStr
      | ["&","[","U8","]"] => return .bytes
      | ["&","mut","[","U8","]"] => return .mutBytes
      | ["&","mut","Vec","<","U8",">"] => return .mutVec
      | "&" :: "Vec" :: "<" :: _ | "&" :: "mut" :: "Vec" :: "<" :: _ =>
        throw (problem "E_TYPE" ("a function takes a vector by value; write `Vec<Int>` or `Vec<I64>`, " ++
          "and borrow bytes as `&[U8]` or `&mut Vec<U8>`") ts.site)
      | _ => pure ()
      unless ts.size == 3 && ts.val 1 == "mut" do throw invalid
      match ts.val 2 with
      | "StdIn" => return .stream .input
      | "StdOut" => return .stream .output
      | "StdErr" => return .stream .err
      | "String" => return .mutString
      | _ => throw invalid
    unless ts.size ≥ 4 && ts.val 1 == "<" && ts.val (ts.size-1) == ">" do throw invalid
    if ts.size == 4 && (ts.val 0 == "F32" || ts.val 0 == "F64") then
      let f := if ts.val 0 == "F32" then BinaryFloat.Format.binary32 else .binary64
      if ts.val 2 == "RR" then return .real f
      if ts.val 2 == "CC" then return .complex f
      throw invalid
    let args ← (ts.slice 2 (ts.size-1)).comma true
    if args.any (·.isEmpty) then throw invalid
    let types ← args.mapM (parse fuel)
    if types.any (·.capability) then throw (problem "E_EFFECT" "a capability cannot escape its call" ts.site)
    match ts.val 0, types.toList with
    | "BufReader", [.handle .file false] => return .handle .reader false
    | "BufWriter", [.handle .file false] => return .handle .writer false
    | "IntoInnerError", [.handle .writer false] => return .intoInnerError
    | "Result", [a, b] => return .result a b
    | "Pair", [a] => if a == .nat || a == .int then return .pair a else throw invalid
    | "Vec", [a] => if a == .int || a == .i64 || a == .u8 then return .vec a else throw invalid
    | "Option", [a] => return .option a
    | "StdIO", [a] => return .action a
    | _, _ => throw invalid

end Ty

end VastitasKernel.Effects
