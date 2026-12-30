import cli.Frontend.Inputs
import cli.Frontend.Parser

/-! Selection of the token-preserving surface. The module loader still
discovers and protects the entire package graph. It parses the module
headers, leaving the quoted syntax and the bodies to the kernel. -/
namespace Vastitas.Frontend.Surface

private def types := ["String", "I64", "U8", "USize", "U64", "I32", "Path", "PathBuf", "OsStr", "OsString", "ErrorKind", "File", "OpenOptions", "BufReader", "BufWriter", "SeekFrom", "StdIn", "Result", "IOError", "UTF8Error", "Option"]

private def markers := ["macro", "stringify", "match",
  "read_token", "next_token", "read_token_into", "next_token_into", "read_vec"]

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
skip comments once instead of searching the full file for each marker. -/
def needed (file : Source) (packages : Std.HashSet String := {}) : Bool := Id.run do
  let mut p : Position := {}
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
    let .ok (t, next) := lexQuoted file p | return false
    if t.kind == .eof then return false
    if bang && t.value == "(" then return true
    if t.value == "::" && packages.contains previous then return true
    -- These type spellings can also be variable names on the indexed path.
    if t.value == "new" && previous == "::" && before == "String" then return true
    if t.value == "[" && (previous == "&" || (previous == "mut" && before == "&")) then return true
    if t.value == "::" && ["Path", "PathBuf", "OsStr", "OsString", "ErrorKind", "IOError", "File",
        "OpenOptions", "BufReader", "BufWriter", "SeekFrom", "Vec"].contains previous then return true
    if before == "io" && previous == "." && ["file","fs"].contains t.value then return true
    if t.value == "StdIO" && [":", "<"].contains previous then return true
    -- In the ordinary value language, a call or a value can be a Unit
    -- statement. Keep schema strings, stream methods and loops on the
    -- indexed path and distinguish Vec<Int> from a geometric Vec<X>.
    if body == 0 && ["", "pub", ";", "{", "}"].contains previous &&
        ["indexed", "generic", "method", "resource", "abstract", "assemble", "grant",
         "delegation", "transfer", "contribution", "subtype"].contains t.value then
      return false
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
      if t.value == "newmath" && previous == "(" && divisionArgument file next then return false
      -- A leading 'if' can be an indexed statement before a final
      -- action. A final conditional (two closing braces) is an expression.
      if ["{", ";"].contains previous && ["{", "("].contains t.value then return true
      if previous == "}" && t.value == "}" then return true
      if previous == "," && t.value == "fn" then return true
      if previous == "=" then
        if t.value == "if" || (pending && !["bind", "StdIO"].contains t.value) then return true
        pending := ["pure", "bind", "StdIO"].contains t.value
    -- A signature's !{...} precedes the function body.
    if t.value == "{" && (body > 0 || (named && previous != "!")) then
      body := body + 1
      named := false
    if body > 0 then
      -- A vector literal needs no type annotation. Indexed pack and
      -- unpack also use brackets for their fields.
      if t.value == "[" && !(before == "fields" && previous == ":") then return true
      if previous == "let" && t.value == "_" then return true
      if t.kind == .text && !(previous == "(" && before == "!") then return true
      if ["{", ";"].contains previous then
        exprStmt := t.value == "(" || (t.kind == .name && !reserved t.value &&
          !["show", "println", "break", "continue"].contains t.value)
      if ["=", ".", "!", "}", "{", "+", "-", "*"].contains t.value then exprStmt := false
      if t.value == ";" && exprStmt then return true
      if t.value == "}" then body := body - 1
    if before == "Vec" && previous == "<" && ["Int", "I64", "U8"].contains t.value then return true
    bang := custom && t.value == "!"
    custom := t.kind == .name && !reserved t.value && !["show", "println"].contains t.value
    if t.kind == .name then
      if previous == "::" && ["io", "utf8", "error", "fs"].contains t.value then return true
      let marker := !["::", "fn", "let", "mut", "."].contains previous && markers.contains t.value
      -- In Object<OsStr, X>, OsStr is an indexed path. Only type
      -- constructors of the IO grammar take an IO type after '<'.
      let typeArgument := previous == "<" &&
        ["Option", "Result", "StdIO", "Vec", "BufReader", "BufWriter", "IntoInnerError"].contains before
      let typePosition := [":", "->", "&"].contains previous || typeArgument ||
        (before == "&" && previous == "mut")
      if marker || (typePosition && types.contains t.value) then
        -- A path such as match::g or Option::generic::q can name an
        -- indexed family. Its first segment alone selects no IO syntax.
        let .ok (following, _) := lexQuoted file next | return false
        if following.value != "::" then return true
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
