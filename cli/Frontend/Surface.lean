import cli.Frontend.Inputs
import cli.Frontend.Parser

/-! Selection of the token-preserving surface. The module loader still
discovers and protects the entire package graph. It parses the module
headers, leaving the quoted syntax and the bodies to the kernel. -/
namespace Vastitas.Frontend.Surface

private def types := ["String", "I64", "U8", "USize", "U64", "I32", "Path", "PathBuf", "OsStr", "OsString", "ErrorKind", "File", "OpenOptions", "BufReader", "BufWriter", "SeekFrom", "StdIn", "Result", "IOError", "UTF8Error", "Option"]

/-- Module names of `monad` and `std` that provide macros and IO. -/
private def modules := ["io", "utf8", "error", "fs"]

/-- Built-in types that can also qualify a constructor or a function. -/
private def qualifiers := ["Path", "PathBuf", "OsStr", "OsString", "ErrorKind", "IOError", "File",
  "OpenOptions", "BufReader", "BufWriter", "SeekFrom", "Vec"]

/-- Functions of `monad::io` that a program can call without an import. -/
private def inputs := ["read_token", "next_token", "read_token_into", "next_token_into", "read_vec"]

/-- What a file declares and imports. An import maps the bound name to the
first segment of its path, looked up in the imports before it. -/
private structure Bindings where
  declared : Std.HashSet String := {}
  imports : Std.HashMap String String := {}
  /-- Parameters and the names that statements bind, in any function. -/
  locals : Std.HashSet String := {}

private def bindings (file : Source) : Bindings := Id.run do
  let mut found : Bindings := {}
  let mut p : Position := {}
  let mut previous := ""
  let mut before := ""
  -- The first segment of the open `use` item, empty before it is read.
  let mut opened : Option String := none
  repeat
    let .ok (t, next) := lexQuoted file p | return found
    if t.kind == .eof then return found
    if let some head := opened then
      if t.value == ";" then
        found := {found with imports := found.imports.insert previous (found.imports.getD head head)}
        opened := none
      else if head.isEmpty then opened := some t.value
    else if t.value == "use" && ["", "pub", ";", "{", "}"].contains previous then opened := some ""
    else if t.kind == .name && (["mod", "fn"].contains previous || before == "indexed" ||
        (before == "abstract" && previous == "type")) then
      found := {found with declared := found.declared.insert t.value}
    else if t.kind == .name && (["let", "for"].contains previous || (before == "let" && previous == "mut")) then
      found := {found with locals := found.locals.insert t.value}
    else if t.value == ":" then found := {found with locals := found.locals.insert previous}
    p := next
    before := previous
    previous := t.value
  return found

/-- The declared names of a file that would otherwise select the IO grammar. -/
def declared (file : Source) : Array String :=
  (bindings file).declared.toArray.filter fun name => modules.contains name || types.contains name ||
    qualifiers.contains name || inputs.contains name || name == "match"

/-- The surroundings of a file. A name such as `fs` or `File` selects the IO
grammar only when it can come from a library with macros or IO. -/
structure Names where
  /-- By alias, whether a dependency provides macros or IO. -/
  dependencies : Std.HashMap String Bool := {}
  /-- The declared names of the package or of the flat unit, once they are known. -/
  own : Option (Thunk (Std.HashSet String)) := some (.pure {})
  /-- The files of a flat unit share one scope. A module needs an import. -/
  shared := true

inductive Choice where
  | indexed
  | tokens
  /-- The token grammar, unless a module that is not loaded yet declares the name. -/
  | depends
  deriving BEq

/-- Whether a name selects the IO grammar. `head` is the first segment of its
path, and the name itself when the source writes no path. -/
private def Names.choose (names : Names) (here : Bindings) (head name : String) : Choice :=
  let bare := head == name
  let imported := here.imports[head]?
  match names.dependencies[imported.getD head]? with
  | some library => if library then .tokens else .indexed
  | none =>
    if here.declared.contains name then .indexed
    else if bare && imported.isNone && !names.shared then .tokens
    else match names.own with
      | none => .depends
      | some own => if own.get.contains name then .indexed else .tokens

/-- Whether `match` before the token `next` begins an expression with arms.
Before `(`, `{`, `[` and `-` a name can stand too, as in `match(x)`. -/
private def beginsMatch (here : Bindings) (names : Names) (next : Token) : Bool :=
  if ["(", "{", "[", "-"].contains next.value then
    !here.locals.contains "match" && !here.imports.contains "match" &&
      names.choose here "match" "match" != .indexed
  else next.kind == .number || next.kind == .text || ["!", "&"].contains next.value ||
    (next.kind == .name && next.value != "as")

/-- Look past `newmath` at the start of an argument. A plain variable
or a subtraction without a block does not select scoped division. -/
private def divisionArgument (file : Source) (p : Position) : Bool := Id.run do
  let .ok (first, next) := lexQuoted file p | return false
  let .ok (key, after) := if first.value == "-" then lexQuoted file next else .ok (first, next)
    | return false
  unless key.kind == .number || key.kind == .name do return false
  let .ok (brace, _) := lexQuoted file after | return false
  return brace.value == "{"

/-- Decide from the token stream before semantic checking. Let the lexer
skip comments once instead of searching the full file for each marker. Only
a name that the program can declare itself needs the bindings of the file.
The scan reads the tokens from `start` up to the byte `stop` of the file:
the whole file, or one of its items. -/
private def scan (file : Source) (names : Names) (here : Thunk Bindings) (start : Position)
    (stop : Nat) (options := true) : Choice := Id.run do
  let mut head := ""
  let mut p := start
  let mut previous := ""
  let mut before := ""
  let mut named := false
  let mut body := 0
  let mut action := false
  let mut pending := false
  let mut exprStmt := false
  let mut custom := false
  let mut bang := false
  repeat
    let .ok (t, next) := lexQuoted file p | return .indexed
    if t.kind == .eof || t.span.start ≥ file.offset + stop then return .indexed
    if bang && t.value == "(" then
      if options then return .tokens
      -- The ordinary grammar reads a macro call in a function that it alone
      -- can read: the kernel expands the call for it. The tokens between the
      -- parentheses are tokens of the grammar of macros and IO, and choose
      -- nothing here.
      let mut depth := 1
      let mut q := next
      while depth > 0 do
        let .ok (inner, after) := lexQuoted file q | return .indexed
        if inner.kind == .eof || inner.span.start ≥ file.offset + stop then return .indexed
        if inner.kind == .symbol then
          if ["(", "[", "{"].contains inner.value then depth := depth + 1
          if [")", "]", "}"].contains inner.value then depth := depth - 1
        q := after
      p := q
      before := "("
      previous := ")"
      bang := false
      custom := false
      continue
    if t.kind == .name && previous != "::" then head := t.value
    -- These type spellings can also be variable names on the indexed path.
    if t.value == "new" && previous == "::" && before == "String" then return .tokens
    if t.value == "[" && (previous == "&" || (previous == "mut" && before == "&")) then return .tokens
    -- The ordinary grammar has `ErrorKind::Name` and `IOError::Name` too, in
    -- a function that it alone can read.
    if t.value == "::" && qualifiers.contains previous &&
        (options || !["ErrorKind", "IOError"].contains previous) then
      let choice := names.choose here.get head previous
      if choice != .indexed then return choice
    if before == "io" && previous == "." && ["file","fs"].contains t.value then return .tokens
    if t.value == "StdIO" && [":", "<"].contains previous then return .tokens
    -- In the ordinary value language, a call or a value can be a Unit
    -- statement. Keep schema strings, stream methods and loops on the
    -- indexed path and distinguish Vec<Int> from a geometric Vec<X>.
    if body == 0 && ["", "pub", ";", "{", "}"].contains previous &&
        ["indexed", "generic", "method", "resource", "abstract", "assemble", "grant",
         "delegation", "transfer", "contribution", "subtype"].contains t.value then
      return .indexed
    if body == 0 && t.value == "fn" then
      named := true
      action := false
      pending := false
    if body == 0 && previous == "->" && t.value == "StdIO" then action := true
    -- The indexed action grammar has a single pending computation,
    -- followed by named binds. Branches returning actions, nested blocks
    -- and inline continuations use the general expression grammar.
    if action && body == 1 then
      -- A scoped division in an action argument needs the indexed parser.
      -- A later binding must still be checked against the pending action.
      if t.value == "newmath" && previous == "(" && divisionArgument file next then return .indexed
      -- A leading 'if' can be an indexed statement before a final
      -- action. A final conditional (two closing braces) is an expression.
      if ["{", ";"].contains previous && ["{", "("].contains t.value then return .tokens
      if previous == "}" && t.value == "}" then return .tokens
      if previous == "," && t.value == "fn" then return .tokens
      if previous == "=" then
        if t.value == "if" || (pending && !["bind", "StdIO"].contains t.value) then return .tokens
        pending := ["pure", "bind", "StdIO"].contains t.value
    -- A signature's !{...} precedes the function body.
    if t.value == "{" && (body > 0 || (named && previous != "!")) then
      body := body + 1
      named := false
    if body > 0 then
      -- A vector literal needs no type annotation. Indexed pack and
      -- unpack also use brackets for their fields. The ordinary grammar has
      -- the vector of integers too.
      if options && t.value == "[" && !(before == "fields" && previous == ":") then return .tokens
      -- An action has no `let _` on the indexed path. A callback does.
      if action && body == 1 && previous == "let" && t.value == "_" then return .tokens
      -- The ordinary grammar has the string literal too.
      if options && t.kind == .text && !(previous == "(" && before == "!") then return .tokens
      if ["{", ";"].contains previous then
        exprStmt := t.value == "(" || (t.kind == .name && !reserved t.value &&
          !["show", "println", "break", "continue"].contains t.value)
      if ["=", ".", "!", "}", "{", "+", "-", "*"].contains t.value then exprStmt := false
      -- The ordinary grammar has no expression statement. Its parser has the
      -- error for one in a function that it alone can read.
      if options && t.value == ";" && exprStmt then return .tokens
      if t.value == "}" then body := body - 1
    if options && before == "Vec" && previous == "<" && ["Int", "I64", "U8"].contains t.value then return .tokens
    bang := custom && t.value == "!"
    custom := t.kind == .name && !reserved t.value && !["show", "println"].contains t.value
    if t.kind == .name then
      if previous == "::" && modules.contains t.value then
        let choice := names.choose here.get head t.value
        if choice != .indexed then return choice
      -- An item can begin with `macro`. Elsewhere the word is a name.
      let item := body == 0 && t.value == "macro" && ["", "pub", ";", "{", "}"].contains previous
      let value := !["::", "fn", "let", "mut", "for", "."].contains previous
      let input := value && inputs.contains t.value && !here.get.locals.contains t.value
      -- In Object<OsStr, X>, OsStr is an indexed path. Only type
      -- constructors of the IO grammar take an IO type after '<'.
      let typeArgument := previous == "<" &&
        ["Option", "Result", "StdIO", "Vec", "BufReader", "BufWriter", "IntoInnerError"].contains before
      let typePosition := [":", "->", "&"].contains previous || typeArgument ||
        (before == "&" && previous == "mut")
      -- The ordinary grammar has `match`, `Option<T>`, `Vec<Int>`,
      -- `Result<T, E>`, the integer types of a fixed width, the error types
      -- of one number, `IOError` and `String` too. `options` is false for a
      -- function that this grammar alone can read.
      let selects := options ||
        !["match", "Option", "Vec", "Result", "I64", "I32", "U8", "USize", "U64", "ErrorKind", "UTF8Error",
          "IOError", "String"].contains t.value
      if selects && (item || input || (value && t.value == "match") || (typePosition && types.contains t.value)) then
        -- A path such as match::g or Option::generic::q can name an
        -- indexed family. Its first segment alone selects no IO syntax.
        let .ok (following, _) := lexQuoted file next | return .indexed
        if following.value != "::" then
          let choice := if t.value == "macro" then
              if following.kind == .name then .tokens else .indexed
            else if t.value == "match" then if beginsMatch here.get names following then .tokens else .indexed
            else names.choose here.get t.value t.value
          if choice != .indexed then return choice
    p := next
    before := previous
    previous := t.value
  return .indexed

def choose (file : Source) (names : Names := {}) : Choice :=
  scan file names (Thunk.mk fun _ => bindings file) {} file.text.utf8ByteSize

def needed (file : Source) (names : Names := {}) : Bool := choose file names != .indexed

/-- The choice of each item of a file: `choose`, for the tokens from the
token `first` up to the byte `stop`, with the declarations and the imports of
the whole file. With `options` false, `match`, `Option<T>`, `Vec<Int>`,
`Result<T, E>`, the brackets of a vector, the integer types of a fixed width,
the error types of one number, `IOError`, `String`, a string literal and a
macro call choose nothing: the ordinary grammar has them. An expression
statement chooses nothing then either, and the ordinary parser refuses it. -/
def chooser (file : Source) (names : Names := {}) : Token → Nat → Bool → Choice :=
  let here := Thunk.mk fun _ => bindings file
  fun first stop options =>
    scan file names here ⟨first.span.start - file.offset, first.span.line, first.span.column⟩
      (stop - file.offset) options

/-- The names of a file with macros or IO that a file of the ordinary grammar
cannot name: its macros, the names that its imports bind, and its functions
but those of `sure`, which the ordinary checker reads for sure. An import
`use self::f;` or `use self::f as g;` of such a function is a name of it. -/
def exported (file : Source) (sure : Std.HashSet String := {}) : Array String := Id.run do
  let mut out := #[]
  let mut p : Position := {}
  let mut previous := ""
  let mut opened := false
  let mut path : Array String := #[]
  repeat
    let .ok (t, next) := lexQuoted file p | return out
    if t.kind == .eof then return out
    if opened then
      if t.value == ";" then
        let own := path[0]? == some "self" && path[1]? == some "::" && (path[2]?.map sure.contains).getD false &&
          (path.size == 3 || (path.size == 5 && path[3]? == some "as"))
        unless own do out := out.push previous
        opened := false
      else if path.size < 6 then path := path.push t.value
    else if t.value == "use" && ["", "pub", ";", "{", "}"].contains previous then
      opened := true
      path := #[]
    else if t.kind == .name && ["fn", "macro"].contains previous then
      unless previous == "fn" && sure.contains t.value do out := out.push t.value
    p := next
    previous := t.value
  return out

/-- The paths of a file. -/
structure Paths where
  /-- Each path of two or more names joined by `::`, as its names in order. -/
  written : Array (Array String) := #[]
  /-- By the name that a `use` item binds, the path of the item. The first
  item of a name counts. -/
  imports : Std.HashMap String (Array String) := {}
  deriving Inhabited

private def Paths.close (out : Paths) (path : Array String) : Paths :=
  if path.size > 1 then { out with written := out.written.push path } else out

/-- The paths that a file writes and the paths of its `use` items. A file
reaches a declaration of another module only through such a path, in an
import or in an expression. -/
def paths (file : Source) : Paths := Id.run do
  let mut out : Paths := {}
  let mut p : Position := {}
  let mut previous := ""
  let mut current : Array String := #[]
  -- The path of the open `use` item, empty until it is read, and the name
  -- after `as`.
  let mut opened : Option (Array String) := none
  let mut renamed : Option String := none
  repeat
    let .ok (t, next) := lexQuoted file p | return out.close current
    if t.kind == .eof then return out.close current
    if t.kind == .name && previous == "::" && !current.isEmpty then
      current := current.push t.value
    else if t.value != "::" then
      out := out.close current
      if let some path := opened then
        let path := if path.isEmpty then current else path
        if previous == "as" && t.kind == .name then renamed := some t.value
        if t.value == ";" then
          if let some bound := renamed <|> path.back? then
            out := { out with imports := out.imports.insertIfNew bound path }
          opened := none
          renamed := none
        else opened := some path
      else if t.value == "use" && ["", "pub", ";", "{", "}"].contains previous then opened := some #[]
      current := if t.kind == .name && !["use", "as"].contains t.value then #[t.value] else #[]
    p := next
    previous := t.value
  return out.close current

/-- Whether a file has an item that only a file of the ordinary grammar
holds: an inline module, or a declaration that is no function. A function
with `while`, `loop` or a type `Fn<…>` is an item of either kind of file:
the ordinary checker reads it there too. -/
def ordinaryOnly (file : Source) : Bool := Id.run do
  let mut p : Position := {}
  let mut previous := ""
  let mut before := ""
  let mut depth := 0
  repeat
    let .ok (t, next) := lexQuoted file p | return false
    if t.kind == .eof then return false
    if t.value == "{" && before == "mod" then return true
    if depth == 0 && ["", "pub", ";", "}"].contains previous &&
        ["indexed", "generic", "method", "resource", "abstract", "assemble", "grant",
         "delegation", "transfer", "contribution", "subtype"].contains t.value then
      return true
    if t.value == "{" then depth := depth + 1
    if t.value == "}" then depth := depth - 1
    p := next
    before := previous
    previous := t.value
  return false

def read (file : File) (owner : String) (path : Array String) : Except Diagnostic File := do
  let c ← Macro.capture file.toSource
  return { file with surface := some ⟨owner, path, c.entries⟩ }

/-- The module header projection has the same byte extent. Only external
module declarations are copied. The checker reconstructs this projection
after parsing every other token as a function, import or macro. -/
def headers (file : File) : Source := Id.run do
  let some part := file.surface | return file.toSource
  let t := part.tokens
  let raw := file.text.toUTF8
  let mut bytes := ByteArray.mk <| raw.data.map fun b => if b == 10 then 10 else 32
  let mut i := 0
  while i < t.size do
    let j := if t[i]!.token.value == "pub" then i+1 else i
    if j+2 < t.size && t[j]!.token.value == "mod" && t[j+2]!.token.value == ";" then
      let start := t[i]!.token.span.start - file.offset
      let stop := t[j+2]!.token.span.stop - file.offset
      bytes := raw.copySlice start bytes start (stop-start)
      i := j+3
    else i := t[i]!.next
  return { file.toSource with text := String.fromUTF8! bytes }

end Vastitas.Frontend.Surface
