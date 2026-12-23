import cli.Verification.Sources
import cli.Verification.Trace

/-! The proofs that the kernel scans the source texts for exact declarations
and realizations, in the segments that a trace proposes
(`source_program.py`). -/
namespace Vastitas.Host.Verification

/-- The kernel's work for a segment grows with its bytes and with the module
path at its start, at most this much together. -/
def scanSegmentBytes := 8192
/-- The bytes of a chunk that the reader of a scanned text reads through one
numeral. -/
def scanChunkBytes := 1024

private def options := "set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000"

/-! ## Texts without a trigger -/

/-- The scan theorem of a source text. The module of the authority binds the
long texts, and the `SourceText` modules the short ones. -/
def quietName (text : String) (index : Nat) : String :=
  (if longer text inlineTextChars then "" else "SourceText.") ++ s!"sourceQuiet{index}"

private def quietPiece (ends : Ends) (term proof : String) (index : Nat) : Ends × Array String :=
  (ends, #[s!"def piece{index} : String := {term}\n" ++
    s!"theorem piece{index}Checked : Checked piece{index} {ends.literals} := {proof}"])

/-- Check the short source texts without a trigger, whose bindings in the
authority have no proofs of their pieces. -/
def quietTexts (texts : Array String) : Emit Unit := do
  let leaf := fun text => Build.leaf (α := Ends) (quietPiece (Ends.of text) (leanString text)
    s!"leaf (chars := {packedChars text}) (by with_unfolding_all rfl) (by decide)") text
  let join := fun a b => Build.join (fun index x y => quietPiece (x.append y)
    s!"piece{a} ++ piece{b}" s!"append piece{a}Checked piece{b}Checked (by decide)" index) a b
  let build : Build Ends Unit := do
    for (text,ordinal) in texts.zipIdx do
      if longer text inlineTextChars || !quiet text then continue
      let root ← if longer text bindTextChars then literalTree leaf join text.toList.toArray
        else leaf text
      Build.line (s!"theorem sourceQuiet{ordinal} : VastitasKernel.AssemblyText.mayHaveExactHeaders " ++
        s!"piece{root} = false := noExactHeaders piece{root}Checked")
  let definitions := (build.run {}).2.lines
  for ((start,stop),i) in (blocks definitions.size Build.linesPerModule).zipIdx do
    let body := lines (definitions.extract start stop)
    emit s!"SourceText{i}" fun previous => s!"import {if i == 0 then scanner else previous}
{options}
namespace VastitasProof.SourceText
open {scanner}
{if i == 0 then unpackChars ++ "\n" else ""}{body}
end VastitasProof.SourceText
"

/-! ## The reader of a scanned text -/

/-- A node of the binding of a text: its literal, its characters, the proof of
its spelling, its text, and its halves when it joins two nodes. -/
private structure Spelled where
  literal : String
  chars : String
  spelling : String
  text : String
  halves : Option (Spelled × Spelled) := none

private instance : Inhabited Spelled := ⟨⟨"", "", "", "", none⟩⟩

/-- The names of a slot tree and of its proof, for each list of characters. -/
private structure Reading where
  lines : Array String := #[]
  leaves : Std.HashMap String Spelled := {}
  trees : Std.HashMap String (String × String) := {}
  reads : Std.HashMap String (String × String) := {}

private abbrev Read := StateM Reading

private def Read.put (lines : Array String) : Read Unit :=
  modify fun r => { r with lines := r.lines ++ lines }

private def spelledLeaf (text : String) : Read Spelled := do
  if let some node := (← get).leaves[text]? then return node
  let index := (← get).leaves.size
  let node := { literal := leanString text, chars := s!"chars{index}", spelling := s!"spell{index}", text }
  Read.put #[s!"def chars{index} : List Char := {charsLiteral text.toList}",
    s!"theorem spell{index} : {node.literal} = String.ofList chars{index} := by with_unfolding_all rfl"]
  modify fun r => { r with leaves := r.leaves.insert text node }
  return node

private def spelledJoin (a b : Spelled) : Read Spelled := return {
  literal := s!"({a.literal} ++ {b.literal})", chars := s!"({a.chars} ++ {b.chars})"
  spelling := s!"(spelledAppend {a.spelling} {b.spelling})", text := a.text ++ b.text
  halves := some (a,b) }

/-- The checked slot tree of a node. A slot leaf holds the slots of its
characters from byte 0, so the kernel checks it alone, and equal nodes share
one check. -/
private partial def slotTree (node : Spelled) : Read (String × String) := do
  if let some found := (← get).trees[node.chars]? then return found
  let size := node.text.utf8ByteSize
  let halves := if longer node.text textCharsPerLeaf then node.halves else none
  let (definition,proof) ← match halves with
    | some (a,b) =>
      let (left,leftHolds) ← slotTree a
      let (right,rightHolds) ← slotTree b
      pure (s!".node {left} {a.text.utf8ByteSize} {right} {size}",
        s!".node {leftHolds} {rightHolds} rfl rfl")
    | none => pure (s!".leaf {slotNumeral node.text} {size}", ".check (by decide +kernel)")
  let index := (← get).trees.size
  let made := (s!"tree{index}", s!"holds{index}")
  Read.put #[s!"def tree{index} : SlotTree := {definition}",
    s!"theorem holds{index} : tree{index}.Spells {node.chars} := {proof}"]
  modify fun r => { r with trees := r.trees.insert node.chars made }
  return made

/-- The tree that the reader peeks through, whose slot tree is checked. A chunk
is read through its numeral, which the kernel assembles from the leaves and
which no declaration writes out. A peek then costs the same in a text of any
size. -/
private partial def readingTree (node : Spelled) : Read (String × String) := do
  if let some found := (← get).reads[node.chars]? then return found
  let size := node.text.utf8ByteSize
  let halves := if size > scanChunkBytes then node.halves else none
  let made ← match halves with
    | some (a,b) =>
      let (left,leftHolds) ← readingTree a
      let (right,rightHolds) ← readingTree b
      let index := (← get).reads.size
      Read.put #[
        s!"def read{index} : SlotTree := .node {left} {a.text.utf8ByteSize} {right} {size}",
        s!"theorem readHolds{index} : read{index}.Spells {node.chars} := " ++
          s!".node {leftHolds} {rightHolds} rfl rfl"]
      pure (s!"read{index}", s!"readHolds{index}")
    | none =>
      let (tree,holds) ← slotTree node
      pure (s!"(.leaf {tree}.numeral {size})", s!"{holds}.collapse")
  modify fun r => { r with reads := r.reads.insert node.chars made }
  return made

/-- The binding of a scanned text, and the definitions of its reader `input`
with the theorem `reader`. The binding has the shape of the text's own one.
The spellings and the slot trees join along the same tree, so no declaration
spells or encodes the whole text at once. -/
def scannedReader (text : String) : String × Array String :=
  let build : Read String := do
    let root ← if longer text inlineTextChars then
        (·.getD default) <$> sizedNodes spelledLeaf spelledJoin text
      else literalTree spelledLeaf spelledJoin text.toList.toArray
    let _ ← slotTree root
    let (read,holds) ← readingTree root
    Read.put #[s!"def chars : List Char := {root.chars}",
      s!"theorem spelling : physical = String.ofList chars := {root.spelling}",
      s!"def input := treeReader chars {read}",
      s!"theorem reader : Reader.ofString physical = input := treeReader_eq physical spelling {holds}"]
    return root.literal
  let (literal,r) := build.run {}
  (literal, r.lines)

/-! ## Segments -/

/-- The names of a module path of a trace. -/
private def pathNames (j : Json) : Gen (Array String) := do
  let .arr names := j | throw "invalid scan path"
  let some names := names.mapM (·.str?) | throw "invalid scan path"
  return names

/-- A module path as a term, and the bytes of its names, which the kernel
compares at the boundary. -/
private def scanPath (j : Json) (size : Nat) : Gen (String × Nat) := do
  let names ← pathNames j
  require (names.size ≤ size && names.all (·.utf8ByteSize ≤ size)) "invalid scan path"
  return (stringsLiteral names, names.foldl (· + ·.utf8ByteSize) 0)

private def boundSegment (bytes path : Nat) : Gen Unit :=
  require (bytes + path ≤ scanSegmentBytes) <|
    s!"public source proof scans at most {scanSegmentBytes} bytes in one segment of a " ++
    "text with the resource or indexed triggers"

/-- The places of the scan (`AssemblyText.Place`). -/
private def places := #["declaration", "afterPub", "modKeyword", "modName", "other"]

/-- The state that a row proposes after a segment. -/
private structure Boundary where
  pos : Nat := 0
  term : String := ""
  /-- The bytes of the module path. -/
  path : Nat := 0

/-- The boundary after a segment from byte `pos` of a text of `size` bytes. -/
private def Boundary.of (row : Json) (pos size : Nat) : Gen Boundary := do
  let some stop := position (row.get "pos") (pos + 1) size | throw "invalid scan position"
  let some line := position (row.get "line") 1 (size + 1) | throw "invalid scan line"
  let some column := position (row.get "column") 1 (size + 1) | throw "invalid scan line"
  let .arr #[modules, braces, parens, brackets, .str place, editDepth, events] := row.get "scope"
    | throw "invalid scan scope"
  require (places.contains place) "invalid scan scope"
  let count := fun j => do
    let some n := position j 0 size | throw "invalid scan scope"
    return toString n
  let before := commas (← #[modules, braces, parens, brackets].mapM count)
  let (path,bytes) ← scanPath (row.get "path") size
  return { pos := stop, path := bytes, term := s!"⟨⟨⟨{stop}⟩, {line}, {column}⟩, " ++
    s!"⟨{before}, .{place}, {← count editDepth}, {← count events}⟩, {path}⟩" }

/-- The steps of a segment, when `total` are already taken. The chain then
needs no more steps than the fuel of the public scan. -/
private def segmentSteps (j : Json) (size total : Nat) : Gen Nat := do
  let some steps := position j 1 (size + 1 - total) | throw "invalid scan segment steps"
  return steps

/-- The segments of the scan of a text of `size` bytes without a request. The
kernel checks each segment with one evaluation from the boundary before it. -/
private def scanSegments (trace : Trace) (size : Nat) : Emit (Array String) := do
  let mut out := #["abbrev boundary0 : Boundary := .initial"]
  let mut counts := #[]
  let mut total := 0
  let mut boundary : Boundary := {}
  repeat
    let some row ← trace.row | fail "incomplete scan trace"
    let .obj _ := row | fail "invalid scan trace row"
    let index := counts.size
    let steps ← segmentSteps (row.get "steps") size total
    total := total + steps
    counts := counts.push steps
    if row.hasFields ["done", "steps"] then
      unless row.get "done" == .bool true && (← trace.line).isNone do
        fail "scan trace must end with its last segment"
      boundSegment (size - boundary.pos) boundary.path
      out := out ++ #[
        s!"theorem last : finishes file {steps} boundary{index}.state = true := by decide +kernel",
        s!"theorem ends{index} : Ends file {steps} boundary{index} := Ends.finish last"]
      break
    unless row.hasFields ["column", "line", "path", "pos", "scope", "steps"] do
      fail "unexpected scan trace field"
    let next ← Boundary.of row boundary.pos size
    boundSegment (next.pos - boundary.pos) boundary.path
    out := out ++ #[s!"def boundary{index + 1} : Boundary := {next.term}",
      s!"theorem segment{index} : reaches file {steps} boundary{index}.state boundary{index + 1} " ++
        "= true := by decide +kernel"]
    boundary := next
  let mut rest := counts.back!
  for index in (Array.range (counts.size - 1)).reverse do
    rest := rest + counts[index]!
    out := out.push (s!"theorem ends{index} : Ends file {rest} boundary{index} := " ++
      s!"Ends.step segment{index} ends{index + 1}")
  return out

/-- Scan the text of file `row`, counted from 1, which has a trigger. `skip`
in the module `Scan{row}` holds for every file at `offset` with this text, so
no module looks a row up by its index. -/
def scannedFile (row : Nat) (file : PhysicalFile) : Emit Unit := do
  let (binding,reader) := scannedReader file.text
  let segments ← withTrace s!"scan{row}" "scan trace" (scanSegments · file.text.utf8ByteSize)
  emit s!"Scan{row}" fun previous => s!"import {previous}
import VastitasOracle.CertificatePublicSource
import VastitasOracle.ManifestCursor
{options}
namespace VastitasProof.Scan{row}
open VastitasKernel VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor VastitasOracle.CertificatePublicSource
open VastitasOracle.ScanSegments
abbrev physical : String := {binding}
{lines reader}
abbrev file : SourceText.File := ⟨input, {file.offset}⟩
{lines segments}
theorem skip \{p : ResourceSource.Program} \{path : ByteArray} \{text : String} (same : text = physical) :
    CanSkip p ⟨path, {file.offset}, text⟩ := by
  subst same
  exact segmentedCanSkip reader ends0 (by decide +kernel)
end VastitasProof.Scan{row}
"

/-! ## Scans with a request -/

/-- The keys of a request that a table no longer holds: increasing offsets
within the layout. -/
private def requestKeys (j : Json) (table : String) (extent : Nat) : Gen String := do
  let .arr keys := j | throw "invalid request keys"
  let mut least := 0
  let mut out := #[]
  for key in keys do
    let some key := position key least extent | throw "invalid request keys"
    out := out.push (toString key)
    least := key + 1
  return s!"eraseAll {table} [{commas out}]"

/-- Both tables of a field. -/
private def requestTables (j : Json) (extent : Nat) : Gen String := do
  require (j.hasFields ["calls", "headers"]) "invalid request tables"
  return s!"{← requestKeys (j.get "headers") "headers" extent}, " ++
    s!"{← requestKeys (j.get "calls") "calls" extent}"

/-- The external modules of a field. The kernel pushes the module path
`inherited` of the scanned file, which the row bounds, followed by the inline
modules around the declaration and the declared module, whose names are in the
text of `size` bytes. -/
private def pushedModules (j : Json) (inherited : Array Json) (size : Nat) :
    Gen (Array String) := do
  let .arr paths := j | throw "invalid external modules"
  require (paths.size ≤ size) "invalid external modules"
  paths.mapM fun path => do
    let .arr names := path | throw "invalid external modules"
    let own := names.extract inherited.size names.size
    require (!own.isEmpty && names.extract 0 inherited.size == inherited) "invalid external modules"
    require ((← scanPath (.arr own) size).2 ≤ size) "invalid external modules"
    -- Both parts are bounded, so the whole path needs no further bound.
    stringsLiteral <$> pathNames path

/-- The module `Scan{row}` of source file `row`, counted from 1. The kernel
scans the text with the tables of the package walk, in the segments that
`fields` proposes. `holds` proves the scan of the walk's file `row - 1` for
every file at its offset with this text. -/
private def requestModule (row : Nat) (file : PhysicalFile) (fields : Json) (extent : Nat) :
    Gen (String → String) := do
  let size := file.text.utf8ByteSize
  let .str pkg := fields.get "pkg" | throw "invalid request package"
  require (pkg.utf8ByteSize ≤ size + extent) "invalid request package"
  let (path,pathBytes) ← scanPath (fields.get "path") (size + extent)
  let inherited := match fields.get "path" with | .arr names => names | _ => #[]
  let .bool entry := fields.get "entry" | throw "invalid request entry"
  let external ← pushedModules (fields.get "external") inherited size
  let before ← requestTables (fields.get "before") extent
  let after ← requestTables (fields.get "after") extent
  let scan := fields.get "scan"
  let last := scan.get "last"
  let .arr segments := scan.get "segments" | throw "invalid request scan"
  require (scan.hasFields ["last", "segments"] && last.hasFields ["pushed", "steps"])
    "invalid request scan"
  let (binding,reader) := scannedReader file.text
  let mut out := reader ++ #[s!"abbrev file : SourceText.File := ⟨input, {file.offset}⟩",
    "abbrev headers : AssemblyText.OffsetTable AssemblyText.ExactHeader := " ++
      "Source.request.val.headers",
    "abbrev calls : AssemblyText.OffsetTable AssemblyText.RealizationCall := " ++
      "Source.request.val.calls",
    s!"def row : FileScan := ⟨{leanString pkg}, {path}, {entry}, {before}, " ++
      s!"#[{commas external}], {after}⟩",
    s!"abbrev base : AssemblyText.SourceChecks := row.input {row - 1}",
    "abbrev mark0 : Mark := row.start"]
  -- The steps and the pushed modules of each segment.
  let mut counts : Array (Nat × Array String) := #[]
  let mut total := 0
  let mut boundary : Boundary := { path := pathBytes }
  for (segment,index) in segments.zipIdx do
    let .obj _ := segment | throw "invalid request segment"
    require (segment.hasFields
      ["calls", "column", "headers", "line", "path", "pos", "pushed", "scope", "steps"])
      "unexpected request segment field"
    let steps ← segmentSteps (segment.get "steps") size total
    total := total + steps
    let next ← Boundary.of segment boundary.pos size
    boundSegment (next.pos - boundary.pos) boundary.path
    let headers ← requestKeys (segment.get "headers") "headers" extent
    let calls ← requestKeys (segment.get "calls") "calls" extent
    let pushed ← pushedModules (segment.get "pushed") inherited size
    out := out ++ #[s!"def mark{index + 1} : Mark := ⟨{next.term}, {headers}, {calls}⟩",
      s!"theorem segment{index} : reaches file row.pkg {steps} (mark{index}.state base) " ++
        s!"mark{index + 1} [{commas pushed}] = true := by decide +kernel"]
    counts := counts.push (steps,pushed)
    boundary := next
  let steps ← segmentSteps (last.get "steps") size total
  let mut tail ← pushedModules (last.get "pushed") inherited size
  boundSegment (size - boundary.pos) boundary.path
  let final := counts.size
  out := out ++ #[
    s!"theorem last : finishes file row.pkg row.headersAfter row.callsAfter {steps} " ++
      s!"(mark{final}.state base) [{commas tail}] = true := by decide +kernel",
    s!"theorem ends{final} : Scans file row.pkg base {steps} mark{final} [{commas tail}] " ++
      "row.headersAfter row.callsAfter := Scans.finish rfl last"]
  -- The modules pushed from each segment to the end of the scan.
  let mut rest := steps
  for ((steps,pushed),mark) in counts.zipIdx.reverse do
    rest := rest + steps
    tail := pushed ++ tail
    out := out.push (s!"theorem ends{mark} : Scans file row.pkg base {rest} mark{mark} " ++
      s!"[{commas tail}] row.headersAfter row.callsAfter := " ++
      s!"Scans.step rfl segment{mark} ends{mark + 1} rfl")
  let body := lines out
  return fun previous => s!"import {previous}
import VastitasOracle.CertificatePublicSource
import VastitasOracle.ScanRequests
import VastitasOracle.ManifestCursor
{options}
namespace VastitasProof.Scan{row}
open VastitasKernel VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor VastitasOracle.ScanRequests
abbrev physical : String := {binding}
{body}
theorem holds \{path : ByteArray} \{text : String} (same : text = physical) :
    row.Holds ⟨path, {file.offset}, text⟩ {row - 1} := by
  subst same
  exact FileScan.holds reader ends0 (by decide +kernel) rfl
end VastitasProof.Scan{row}
"

/-- Emit `SourceRequest`, whose request the kernel decodes from the program,
and `Scan{row}` for each source file. Returns the proof of the whole package
walk in the order of the files. -/
def requestScans (s : Sources) : Emit String := do
  emit "SourceRequest" fun previous => s!"import {previous}
import VastitasOracle.KernelDecode
import VastitasOracle.ScanRequests
{options}
namespace VastitasProof.Source
open VastitasKernel
def request : \{r : ExactModelSource.Request // ExactModelSource.request raw = .ok r} :=
  kernel_decode% (ExactModelSource.request raw)
end VastitasProof.Source
"
  -- The keys of a request are byte offsets of the layout.
  let extent := s.files.foldl (fun n f => max n (f.offset + f.text.utf8ByteSize)) 0
  withTrace "requests" "request trace" fun trace => do
    for (file,i) in s.files.zipIdx do
      let some fields ← trace.row | fail "invalid request trace row"
      let .obj _ := fields | fail "invalid request trace row"
      if s.manifests[i]!.isSome then
        unless fields == .obj #[("manifest", .bool true)] do
          fail "request trace differs from the package manifests"
        continue
      unless fields.hasFields ["after", "before", "entry", "external", "path", "pkg", "scan"] do
        fail "unexpected request trace field"
      emit s!"Scan{i + 1}" (← requestModule (i + 1) file fields extent)
    unless (← trace.line).isNone do fail "request trace must end with the last physical file"
  return s.manifests.zipIdx.foldr (init := "(.nil _)") fun (manifest,i) rest =>
    if manifest.isSome then s!"(.manifest {rest})"
    else s!"(.source (Scan{i + 1}.holds (by with_unfolding_all rfl)) {rest})"

end Vastitas.Host.Verification
