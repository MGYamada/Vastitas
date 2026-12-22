import cli.Platform
import cli.Frontend.Toml

/-! The schema of `Vastitas.toml`. Unknown keys are errors. An error shows its
line of the manifest and marks the place in it. -/
namespace Vastitas.Frontend

open Toml (Range Value)
open Host (hidden shownText)

/-- The sole admitted source edition, also of a flat unit's package. -/
def edition := "2026"

structure Manifest where
  name : String := ""
  version : String := ""
  root : String := ""
  /-- Aliases in order, each with the directory of its package. -/
  dependencies : Array (String × String) := #[]
  geometry : Option Node := none
  /-- The places of the values of `geometry`. The kernel names a role by its
  key when it rejects the declaration that the role names. -/
  roles : Array (String × Range) := #[]
  deriving Inhabited

namespace Manifest

private abbrev Decode := Except Toml.Error

private structure Item where
  value : Value
  range : Range

/-- A character of a string between two `quote`s, as Rust spells it. -/
private def escaped (quote c : Char) : String :=
  match c with
  | '\x00' => "\\0"
  | '\t' => "\\t"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\\' => "\\\\"
  | _ =>
    if c == quote then "\\" ++ c.toString
    else if hidden c.toNat then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
    else c.toString

private def typeError (item : Item) (expected : String) : Toml.Error :=
  let found := match item.value with
    | .string text => "string \"" ++ text.foldl (fun out c => out ++ escaped '"' c) "" ++ "\""
    | .integer n => s!"integer `{n}`"
    | .float text => s!"floating point `{text}`"
    | .boolean b => s!"boolean `{b}`"
    | .datetime => "datetime"
    | .array | .tables _ => "sequence"
    | .table _ => "map"
  ⟨s!"invalid type: {found}, expected {expected}", item.range⟩

private def string (item : Item) (expected := "a string") : Decode String := do
  let .string text := item.value | throw (typeError item expected)
  return text

/-- Visit the entries of a table in the order of the manifest. -/
private def entries (item : Item) (expected : String) (init : σ)
    (visit : σ → String → Range → Item → Decode σ) : Decode σ := do
  let .table t := item.value | throw (typeError item expected)
  let mut state := init
  for (key, e) in t.sorted do
    state ← visit state key e.key ⟨e.value, e.range.getD e.key⟩
  return state

private def oneOf (names : List String) : String :=
  match names.map fun name => s!"`{name}`" with
  | [a] => a
  | [a, b] => s!"{a} or {b}"
  | all => "one of " ++ ", ".intercalate all

private def record (item : Item) (name : String) (fields : List String) (init : σ)
    (visit : σ → String → Item → Decode σ) (optional : List String := []) : Decode σ := do
  let state ← entries item s!"struct {name}" init fun state key place item => do
    unless fields.contains key do
      throw ⟨s!"unknown field `{key}`, expected {oneOf fields}", place⟩
    visit state key item
  if let .table t := item.value then
    for field in fields do
      unless optional.contains field || t.entries.contains field do
        throw ⟨s!"missing field `{field}`", item.range⟩
  return state

private def roleNames : List String :=
  ["domain", "marker", "base_object", "affine", "base", "origin", "identity", "dimension"]

private def geometryFields : List String :=
  ["scheme", "smooth", "point", "morphism", "pointed", "compose", "apply"]

/-- The wire names the operation `dim` as the source does. -/
private def wireRole (key : String) : String := if key == "dimension" then "dim" else key

private partial def profile (item : Item) (name : String) (fields : List String)
    (above : String := "") : Decode (Node × Array (String × Range)) := do
  let (found, places) ← record item name fields (#[], #[]) fun (found, places) key item => do
    if above.isEmpty && (key == "scheme" || key == "smooth") then
      let (node, inner) ← profile item "GeometrySetting" roleNames (key ++ ".")
      return (found.push (key, node), places ++ inner)
    return (found.push (key, .text (← string item)), places.push (above ++ key, item.range))
  let ordered := fields.toArray.filterMap fun key =>
    (found.find? (·.1 == key)).map fun (_, node) => (wireRole key, node)
  return (.record ordered, places)

private def metadata (m : Manifest) (item : Item) : Decode (Manifest × String) :=
  record item "Metadata" ["name", "version", "root", "edition"] (m, "") fun (m, edition) key item => do
    match key with
    | "name" => return ({ m with name := ← string item }, edition)
    | "version" => return ({ m with version := ← string item }, edition)
    | "root" => return ({ m with root := ← string item "path string" }, edition)
    | _ => return (m, ← string item)

/-- The manifest and its edition. -/
private def decode (document : Toml.Document) : Decode (Manifest × String) := do
  let item := ⟨.table document.root, document.range⟩
  let (m, edition) ← record item "Manifest" ["package", "dependencies", "geometry_compat"]
    (({}, "") : Manifest × String) (optional := ["dependencies", "geometry_compat"])
    fun (m, edition) key item => do
      match key with
      | "package" => metadata m item
      | "dependencies" =>
        let dependencies ← entries item "a map" #[] fun found alias _ item => do
          return found.push (alias, ← record item "PathDependency" ["path"] "" fun _ _ item =>
            string item "path string")
        return ({ m with dependencies }, edition)
      | _ =>
        let (node, roles) ← profile item "GeometryProfile" geometryFields
        return ({ m with geometry := some node, roles }, edition)
  let ordered := m.dependencies.toList.mergeSort (·.1 ≤ ·.1)
  return ({ m with dependencies := ordered.toArray }, edition)

/-- The line and the column of an offset, both from 0, and the text of the line.
The column counts characters, and bytes ahead of a character that has several. -/
private def place (bytes : ByteArray) (offset : Nat) : Nat × Nat × String := Id.run do
  if bytes.isEmpty then return (0, offset, "")
  let index := min offset (bytes.size - 1)
  let mut line := 0
  let mut start := 0
  for i in [:index] do
    if bytes[i]! == 10 then
      line := line + 1
      start := i + 1
  let column := match String.fromUTF8? (bytes.extract start (index + 1)) with
    | some text => text.length - 1
    | none => index - start
  let mut stop := index
  while bytes[stop]?.any (· != 10) do stop := stop + 1
  return (line, column + (offset - index), (String.fromUTF8? (bytes.extract start stop)).getD "")

/-- A name such as `<U+001B>` in the quoted line is wider than its character.
The marks move and widen with it. The message may quote the manifest, where a
line feed can come only from an escape or from a string over several lines. In
a manifest with one of these, no line feed breaks the line. -/
private def rendered (source : String) (e : Toml.Error) : String :=
  let (line, column, content) := place source.toUTF8 e.range.start
  let marks := max 1 (min (e.range.stop - e.range.start) (content.utf8ByteSize - column))
  let content := if content.endsWith "\r" then (content.dropEnd 1).toString else content
  let widening := fun text : String => (shownText text).length - text.length
  let ahead := (content.take column).toString
  let marked := ((content.drop column).take marks).toString
  let number := toString (line + 1)
  let margin := "".pushn ' ' (number.length + 1)
  let message := if source.contains '\\' || source.contains "\"\"\"" || source.contains "'''" then
      shownText e.message
    else "\n".intercalate ((e.message.splitOn "\n").map shownText)
  s!"TOML parse error at line {number}, column {column + 1}\n{margin}|\n{number} | {shownText content}\n\
    {margin}|{"".pushn ' ' (column + 1 + widening ahead)}{"".pushn '^' (marks + widening marked)}\n\
    {message}\n"

/-- The end of the numeric identifier at `i`. -/
private def number (bytes : ByteArray) (i : Nat) (part : String) : Except String Nat := do
  let mut stop := i
  let mut value := 0
  while bytes[stop]?.any fun b => 48 ≤ b && b ≤ 57 do
    if value == 0 && stop > i then throw s!"invalid leading zero in {part}"
    value := value * 10 + (bytes[stop]!.toNat - 48)
    if value ≥ 2 ^ 64 then throw s!"value of {part} exceeds u64::MAX"
    stop := stop + 1
  if stop == i then
    match bytes.utf8DecodeChar? i with
    | some c => throw s!"unexpected character '{escaped '\'' c}' while parsing {part}"
    | none => throw s!"unexpected end of input while parsing {part}"
  return stop

/-- The end of the identifiers with dots between them at `i`. -/
private def identifiers (bytes : ByteArray) (i : Nat) (part : String) (release : Bool) :
    Except String Nat := do
  let mut start := i
  let mut stop := i
  repeat
    let mut numeric := true
    while bytes[stop]?.any fun b =>
        let c := Char.ofUInt8 b
        c.isAlphanum || c == '-' do
      unless (Char.ofUInt8 bytes[stop]!).isDigit do numeric := false
      stop := stop + 1
    if stop == start then throw s!"empty identifier segment in {part}"
    if release && numeric && stop > start + 1 && bytes[start]! == 48 then
      throw s!"invalid leading zero in {part}"
    if bytes[stop]? != some 46 then return stop
    stop := stop + 1
    start := stop
  return stop

/-- Whether `text` is a version of SemVer 2.0. -/
private def checkVersion (text : String) : Except String Unit := do
  let bytes := text.toUTF8
  if bytes.isEmpty then throw "empty string, expected a semver version"
  let after := fun (i : Nat) (part : String) => do
    if let some c := bytes.utf8DecodeChar? i then
      throw s!"unexpected character '{escaped '\'' c}' after {part}"
  let mut i := 0
  for part in ["major version number", "minor version number"] do
    i ← number bytes i part
    if i == bytes.size then throw s!"unexpected end of input while parsing {part}"
    unless bytes[i]? == some 46 do after i part
    i := i + 1
  let mut part := "patch version number"
  i ← number bytes i part
  if bytes[i]? == some 45 then
    part := "pre-release identifier"
    i ← identifiers bytes (i + 1) part true
  if bytes[i]? == some 43 then
    part := "build metadata"
    i ← identifiers bytes (i + 1) part false
  after i part

/-- A package's label `name@version/` starts the names of its files in the
request, so that a name holds no `@`, `/` or `:`. -/
private def packageName (name : String) : Bool :=
  name.all fun c => c.isAlphanum || c == '_' || c == '-'

def label (m : Manifest) : String := s!"{m.name}@{m.version}/"

def parse (source : String) : Except String Manifest := do
  let (m, written) ← (Toml.parse source >>= decode).mapError (rendered source)
  if written != edition then throw s!"package edition must be \"{edition}\""
  if m.name.isEmpty then throw "package name must not be empty"
  unless packageName m.name do
    throw "package name must consist of ASCII letters, digits, '_' and '-'"
  (checkVersion m.version).mapError fun e => s!"invalid SemVer: {shownText e}"
  return m

/-- The places of `roles` in the compilation unit, where the manifest starts at
`offset`. One pass over the manifest finds all of them. -/
def spans (source : String) (offset : Nat) (roles : Array (String × Range)) :
    Array (String × Span) := Id.run do
  let bytes := source.toUTF8
  let mut found := #[]
  let mut line := 1
  let mut column := 1
  let mut last := 0
  for (key, range) in roles.toList.mergeSort (·.2.start ≤ ·.2.start) do
    for i in [last:range.start] do
      if bytes[i]! == 10 then
        line := line + 1
        column := 1
      else if bytes[i]! &&& 0xc0 != 0x80 then column := column + 1
    last := range.start
    found := found.push (key, ⟨offset + range.start, offset + range.stop, line, column⟩)
  return found

end Manifest
end Vastitas.Frontend
