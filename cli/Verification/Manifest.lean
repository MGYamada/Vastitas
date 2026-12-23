import cli.Verification.Trace

/-! The proof that the metadata reader accepts a package manifest
(`manifest_source.py`). Each transition of its cursor is an equation that the
kernel checks against the physical text. -/
namespace Vastitas.Host.Verification

/-- The characters that the kernel compares for a subtree, at most. -/
def manifestAlphabetLimit := 32
/-- Cursor transitions proved in one module. -/
def stepsPerModule := 8

/-! ## The reader of the text -/

/-- A piece of a manifest: its UTF-8 width and its alphabet, in order, when
the kernel compares it. -/
private structure Part where
  width : Nat
  alphabet : Option (List Char)
  deriving Inhabited

private def part (term : String) (width : Nat) (alphabet : Option (List Char)) (proof : String)
    (index : Nat) : Part × Array String :=
  let kind := s!"Piece {width}"
  match alphabet.filter (·.length ≤ manifestAlphabetLimit) with
  | none => (⟨width, none⟩, #[s!"def piece{index} : {kind} := {term}"])
  | some chars =>
    let spelling := charsLiteral chars
    (⟨width, some chars⟩, #[s!"def piece{index}Raw : {kind} := {term}",
      s!"theorem piece{index}Alphabet : ∀ c ∈ piece{index}Raw.chars, " ++
        s!"c ∈ ({spelling} : List Char) := {proof}",
      s!"def piece{index} : {kind} := piece{index}Raw.withAlphabet {spelling} piece{index}Alphabet"])

private def distinct (chars : List Char) : List Char :=
  ((chars.toArray.qsort (· < ·)).toList).eraseReps

private def leaf (text : String) : Build Part Nat :=
  Build.leaf (part s!"Piece.literal {leanString text} {charsLiteral text.toList} rfl rfl"
    text.utf8ByteSize (some (distinct text.toList)) "by decide") text

private def join (a b : Nat) : Build Part Nat :=
  Build.join (fun index x y => part s!"piece{a}.append piece{b}" (x.width + y.width)
    (do return distinct ((← x.alphabet) ++ (← y.alphabet)))
    (s!"alphabetAppend (a := piece{a}) (b := piece{b}) piece{a}Alphabet piece{b}Alphabet " ++
      "(by decide) (by decide)") index) a b

/-- The definitions of the reader `input` of a manifest with the theorem
`reader`, and the proof of the budget of steps. The characters have the same
tree of literals as the physical binding. -/
private def manifestReader (scope text : String) : Emit (Array String × String) := do
  let size := text.utf8ByteSize
  unless longer text textCharsPerLeaf do
    let (string,proof) := if longer text bindTextChars then
        (stringLiteral text, "simp only [String.toList_append] <;> rfl")
      else (leanString text, "rfl")
    return (#[s!"def chars : List Char := {charsLiteral text.toList}",
      "theorem spelling : physical.toList = chars := by",
      s!"  change ({string}).toList = _",
      s!"  {proof}",
      s!"def input := charReader chars {size}",
      "theorem reader : Reader.ofString physical = input := " ++
        "reader_eq physical spelling (by decide)"], "by decide")
  -- The same tree as the binding makes `physicalPiece` reflexive.
  let build : Build Part Nat := do
    let root ← if longer text inlineTextChars then
        (·.getD 0) <$> sizedNodes (fun text => do let i ← leaf text; Build.flush; return i)
          (fun a b => do let i ← join a b; Build.flush; return i) text
      else literalTree leaf join text.toList.toArray
    Build.flush
    Build.flush (last := true)
    return root
  let (root,pool) := build.run {}
  for (count,body) in pool.batches do
    emit s!"{scope}Text{count}" fun previous => s!"import {previous}
import VastitasOracle.ManifestCursor
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.{scope}
open VastitasOracle.ManifestCursor
{lines body}
end VastitasProof.{scope}
"
  let name := s!"piece{root}"
  return (#[s!"theorem physicalPiece : physical = {name}.text := by with_unfolding_all rfl",
    s!"theorem extent : physical.utf8ByteSize = {size} := physicalPiece ▸ {name}.byteSize",
    s!"def input := {name}.reader",
    s!"theorem reader : Reader.ofString physical = input := " ++
      s!"{name}.reader_eq physical physicalPiece extent"], "by rw [extent]")

/-! ## The cursor -/

/-- The definitions that later cursors share. -/
structure Retained where
  values : List (String × String) := []
  tables : Option String := none
  deps : Option String := none
  geometry : Option String := none
  lines : Array String := #[]

private def metadata := #["name", "version", "edition"]

private def Retained.define (line : String) : StateT Retained Gen Unit :=
  modify fun r => { r with lines := r.lines.push line }

/-- The names of a TOML path. -/
private def tomlPath (j : Json) : Gen String := do
  let .arr names := j | throw "invalid TOML path"
  let some names := names.mapM (·.str?) | throw "invalid TOML path"
  return stringsLiteral names

/-- A value with its span in the manifest. -/
private def written (j : Json) : Gen String := do
  let .arr #[.str text, start, stop] := j | throw "invalid manifest value or span"
  let (some start, some stop) := (start.nat?, stop.nat?) | throw "invalid manifest value or span"
  require (start ≤ stop) "invalid manifest value or span"
  return s!"⟨{leanString text}, {start}, {stop}⟩"

private def fieldTerm (j : Json) : Gen String := do
  match j with
  | .str name =>
    require (#["root", "package", "name", "version", "edition", "sourceRoot", "dependencies",
      "geometry"].contains name) "unknown manifest field"
    return "." ++ name
  | .arr #[.str "dependency", value] => return s!".dependency {← written value}"
  | .arr #[.str "dependencyPath", value] => return s!".dependencyPath {← written value}"
  | .arr #[.str "setting", .str name] => return s!".setting {leanString name}"
  | .arr #[.str "role", names] => return s!".role {← tomlPath names}"
  | _ => throw "unknown manifest field"

/-- The term of the proposed cursor `index`. -/
def cursorTerm (row : Json) (index : Nat) : StateT Retained Gen String := do
  let .obj proposed := row | throw "invalid manifest cursor"
  let mut fields := #[s!"tableField := {← fieldTerm (← row.field "tableField")}"]
  let .arr inline ← row.field "inlineTables" | throw "unknown manifest field"
  fields := fields.push s!"inlineTables := [{commas (← inline.mapM (fieldTerm ·))}]"
  if let some tables := row.get? "tables" then
    let .arr tables := tables | throw "unknown manifest table form"
    let mut table := (← get).tables.getD "({} : Tables)"
    for item in tables do
      let .arr #[path, .str form] := item | throw "unknown manifest table form"
      require (#["implicitParent", "header", "dotted", "inlineTable"].contains form)
        "unknown manifest table form"
      table := s!"({table}.insert {← tomlPath path} .{form})"
    Retained.define s!"def tables{index} : Tables := {table}"
    modify fun r => { r with tables := some s!"tables{index}" }
  if let some tables := (← get).tables then fields := fields.push s!"tables := {tables}"
  if let some dependency := row.get? "dependency" then
    let .arr #[.str alias, value] := dependency | throw "invalid dependency alias"
    let value ← match value with
      | .null => pure "none"
      | .arr #[span, path] => pure s!"(some ⟨{← written span}, {← written path}⟩)"
      | _ => throw "invalid manifest value or span"
    let deps := (← get).deps.getD "({} : Std.TreeMap String (Option Dependency))"
    Retained.define s!"def deps{index} := {deps}.insert {leanString alias} {value}"
    modify fun r => { r with deps := some s!"deps{index}" }
  if let some geometry := row.get? "geometry" then
    let .arr roles := geometry | throw "invalid TOML path"
    let roles ← roles.mapM fun role => do
      let .arr #[key, value] := role | throw "invalid TOML path"
      return s!"({← tomlPath key}, {← written value})"
    Retained.define s!"def geometry{index} : List (List String × Written) := [{commas roles}]"
    modify fun r => { r with geometry := some s!"geometry{index}" }
  let mut declarations := #[]
  if let some deps := (← get).deps then declarations := declarations.push s!"deps := {deps}"
  if let some geometry := (← get).geometry then
    declarations := declarations.push s!"geometry := some {geometry}"
  unless declarations.isEmpty do
    fields := fields.push s!"decls := \{ {commas declarations} }"
  for field in metadata do
    let mut known := ((← get).values.lookup field).isSome
    if let some value := row.get? field then
      let (.str value, false) := (value, known) | throw "repeated or invalid manifest value"
      Retained.define s!"def value_{field} : String := {leanString value}"
      modify fun r => { r with values := (field,value) :: r.values }
      known := true
    if known then fields := fields.push s!"{field} := some value_{field}"
  for flag in #["hasSourceRoot", "endValue"] do
    let some (.bool set) := row.get? flag | throw "invalid manifest cursor flag"
    if set then fields := fields.push s!"{flag} := true"
  let optional := #["tableField", "inlineTables", "hasSourceRoot", "endValue", "tables",
    "dependency", "geometry"] ++ metadata
  unless proposed.all (optional.contains ·.1) do throw "unexpected manifest cursor field"
  return s!"\{ {commas fields} }"

/-- Compose the steps after `scanned{start}` up to `count`. -/
private def composed (start count initial pos budget : Nat) : Array String :=
  let scan := fun left cursor pos => s!"Cursor.scan physical {left} s{cursor} ⟨{pos}⟩"
  #[s!"theorem scanned{count} : {scan budget 0 initial} = {scan (budget - count) count pos} := by",
    s!"  refine scanned{start}.trans ?_"] ++
  ((Array.range (count - start - 1)).map fun i =>
    let step := start + 1 + i
    s!"  refine (yieldStep (n := {budget - step}) step{step}).trans ?_") ++
  #[s!"  exact yieldStep (n := {budget - count}) step{count}"]

/-- The proofs that the reader accepts the manifest of file `row`, counted
from 1. Their last module `Manifest{row}Reader` has the theorem `parsed`. Each
equation checks one proposal of the trace. -/
def manifestProofs (row : Nat) (text : String) : Emit Unit := do
  let scope := s!"Manifest{row}"
  let size := text.utf8ByteSize
  let budget := size + 2
  let (reader,budgetProof) ← manifestReader scope text
  let render := fun (body : Array String) previous => s!"import {previous}
import VastitasOracle.ManifestCursor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.{scope}
open VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor
{lines body}
end VastitasProof.{scope}
"
  let evaluated := fun name => s!"by unfold Cursor.{name}; rw [reader]; with_unfolding_all rfl"
  withTrace s!"manifest{row}" "manifest trace" fun trace => do
    let some initial ← trace.row | fail "incomplete manifest cursor trace"
    let some initial := position initial 0 size | fail "invalid initial manifest position"
    let whole := s!"Cursor.scan physical {budget} s0 ⟨{initial}⟩"
    let mut out := #[s!"abbrev file := manifestFile{row}",
        "abbrev physical : String := file.text"] ++ reader ++
      #["def s0 : Cursor := {}", s!"theorem scanned0 : {whole} = {whole} := rfl"]
    let mut retained : Retained := {}
    let mut pos := initial
    let mut start := 0
    let mut count := 0
    let mut done := Json.null
    repeat
      let some row ← trace.row | fail "incomplete manifest cursor trace"
      let .obj fields := row | fail "invalid manifest trace row"
      let some stop := position (← row.field "stop") pos size | fail "invalid manifest position"
      unless count < budget do fail "invalid manifest position"
      let some cursor := row.get? "cursor"
        | unless stop == size && (← trace.line).isNone do fail "manifest trace must finish at EOF"
          done := row
          break
      unless pos < stop do fail "yielding manifest transition must advance"
      count := count + 1
      let (term,next) ← (cursorTerm cursor count).run retained
      unless fields.size == 2 do fail "unexpected manifest trace field"
      out := out ++ next.lines ++ #[s!"def s{count} : Cursor := {term}",
        s!"theorem step{count} : Cursor.step physical s{count - 1} ⟨{pos}⟩ = " ++
          s!"some (.yield s{count}, ⟨{stop}⟩) := {evaluated "step"}"]
      retained := { next with lines := #[] }
      pos := stop
      if count % stepsPerModule == 0 then
        emit s!"{scope}Steps{count}" (render (out ++ composed start count initial pos budget))
        start := count
        out := #[]
    if start != count then out := out ++ composed start count initial pos budget
    let final := done
    unless metadata.all fun field =>
        (retained.values.lookup field).any fun value => final.get? field == some (.str value) do
      fail "inconsistent final manifest fields"
    unless final.hasFields ("stop" :: metadata.toList) do fail "unexpected manifest trace field"
    let value := "⟨value_name, value_version, value_edition⟩"
    emit s!"{scope}Reader" <| render <| out ++ #[
      s!"theorem eof : Cursor.step physical s{count} ⟨{pos}⟩ = " ++
        s!"some (.done s{count}, ⟨{size}⟩) := {evaluated "step"}",
      s!"theorem parsed : read? physical = some {value} := ",
      s!"  readMetadataFields (metadata := {value})",
      s!"    ({evaluated "start?"}) ({budgetProof})",
      s!"    (scanned{count}.trans (doneStep (n := {budget - count - 1}) eof))",
      s!"    ({evaluated "document?"})"]

end Vastitas.Host.Verification
