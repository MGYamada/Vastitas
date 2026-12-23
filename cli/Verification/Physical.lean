import cli.Verification.Sources
import cli.Verification.Texts

/-! The proof that the physical files are the layout of the request, one exact
transition for each file, composed in bounded runs. -/
namespace Vastitas.Host.Verification

/-- The rows and proofs of files that one module holds. -/
def rowsPerModule := 128
/-- The same for the packages and files of a program with many packages. -/
def packageRowsPerModule := 16

private def packages (name : String) := "VastitasOracle.CertificatePackages." ++ name
private def manifests (name : String) := "VastitasOracle.CertificateManifests." ++ name
private def unfolded := "(by with_unfolding_all rfl)"

private abbrev Labels := Std.HashMap String Nat

/-- Bind the UTF-8 bytes of each path to one numeral, and follow each insertion
into the set of manifests. Returns the definitions and the number of each
path. -/
def manifestKeys (inputs : PhysicalInputs) (rows : Array Json) : Quote (Array String × Labels) := do
  let owners := inputs.packages.map (·.path)
  let mut paths := owners
  for row in rows do
    if let .str path ← row.field "path" then paths := paths.push path
  let mut labels : Labels := {}
  let mut pool : Pool Unit := {}
  let part := fun index term =>
    ((), #[s!"def pathPart{index} : {manifests "PathPart"} := {term}"])
  for path in paths do
    if labels.contains path then continue
    let i := labels.size
    let label ← quoted path
    let bytes := path.toUTF8.toList.foldr (fun b out => out ++ hex b.toNat 2) "0x01"
    let define : Build Unit Unit := do
      let root ← literalTree
        (fun text => Build.leaf (part · s!"⟨{leanString text}, by with_unfolding_all rfl⟩") text)
        (fun a b => Build.join
          (fun index _ _ => part index s!"{manifests "appendPath"} pathPart{a} pathPart{b}") a b)
        path.toList.toArray
      Build.line <| s!"def label{i} : Nat := {bytes}\n" ++
        s!"theorem pathKey{i} : {manifests "key"} {label} = label{i} := by rfl\n" ++
        s!"theorem pathValid{i} : ({label}.isEmpty || {label}.toUTF8.data.contains 0) = false := " ++
        s!"pathPart{root}.property"
    pool := (define.run pool).2
    labels := labels.insert path i
  let mut out := pool.lines.push <| "def names0 : PhysicalSources.ManifestSet := {}\n" ++
    "def keys0 : Std.TreeSet Nat := {}\n" ++
    s!"theorem tracked0 : {manifests "Tracks"} names0 keys0 := {manifests "empty"}"
  let some entry := inputs.files[inputs.entry]? | throw "missing physical entry"
  let read := s!"{packages "manifestOwnerStep"} {← quoted inputs.root} {entry.offset} " ++
    s!"{entry.text.utf8ByteSize}"
  for (start,stop) in blocks owners.size packageRowsPerModule do
    for i in [start:stop] do
      let owner := owners[i]!
      let label := labels[owner]!
      let next := i + 1
      out := out.push <| s!"def names{next} := names{i}.insert {← quoted owner}\n" ++
        s!"def keys{next} := keys{i}.insert label{label}\n" ++
        s!"theorem tracked{next} : {manifests "Tracks"} names{next} keys{next} := " ++
        s!"{manifests "insert"} tracked{i} pathKey{label}\n" ++
        s!"theorem manifestInsert{i} : {read} names{i} capturedPackage{i} = .ok names{next} := " ++
        "by with_unfolding_all rfl"
    let own := (Array.range (stop - start)).map (· + start)
    let captured := String.join (own.map (s!"capturedPackage{·} :: ")).toList
    let steps := applied (own.map (s!"{packages "manifestCons"} manifestInsert{·}")) "rest"
    out := out.push <| s!"def manifestRows{start} (tail : List Json) := {captured}tail\n" ++
      s!"theorem manifestScan{start} \{tail : List Json} \{last : PhysicalSources.ManifestSet} " ++
      s!"(rest : tail.foldlM ({read}) names{stop} = .ok last) :\n    " ++
      s!"(manifestRows{start} tail).foldlM ({read}) names{start} = .ok last :=\n  {steps}"
  return (out,labels)

/-- What the proof of the layout reads. -/
structure Layout where
  wire : Json
  inputs : PhysicalInputs
  /-- The terms of the files. -/
  terms : Array String
  sized : Bindings
  /-- The numbers of the paths of a program with many packages. -/
  labels : Labels

namespace Layout

private def flat (l : Layout) : Bool := l.inputs.root == flatOwner
private def keyed (l : Layout) : Bool := !l.labels.isEmpty

private def label (l : Layout) (path : String) : Gen Nat := do
  let some label := l.labels[path]? | throw "missing manifest path key"
  return label

/-- The proof of the size of a text. -/
private def extent (l : Layout) (text : String) : String :=
  match l.sized.names[text]? with
  | some binding => binding ++ ".property"
  | none => unfolded

/-- The state of the transitions before a file: the names of the set of
manifests that are still missing, of its keys and of the theorem that relates
them, and the theorems of the sizes of texts. -/
private structure Progress where
  total : Nat := 0
  entry : String := "none"
  missing : String := "table.manifests"
  keys : String
  tracked : String
  extents : Std.HashMap String String := {}

/-- The row of a file in the request, and the proof of its transition. The
canonical shapes of a row share the proofs of the oracle. Another shape is
evaluated. `before` is the theorem on the missing manifests before the row of
the manifest `manifest`. -/
private def step (l : Layout) (p : Progress) (i : Nat) (row : Json) (file : PhysicalFile)
    (manifest : Bool) (before : String) : Quote (String × String) := do
  let isEntry := i == l.inputs.entry
  let path := (← row.field "path").str?
  let size := file.text.utf8ByteSize
  let extent := l.extent file.text
  let bound := l.sized.names.contains file.text
  let tracked := s!"tracked{l.inputs.packages.size}"
  let contained := fun (theorem_ : String) (label : Nat) =>
    s!"({manifests "contains"} {theorem_} pathKey{label}).trans (by decide)"
  let evaluated : Quote (String × String) :=
    return (← jsonTerm row, "by with_unfolding_all rfl")
  if isEntry then
    unless row.hasFields ["offset", "path"] do return ← evaluated
    let some path := path | return ← evaluated
    if l.flat then
      unless i == 0 && bound && (← row.field "offset").nat? == some 0 do return ← evaluated
      return (s!"{packages "flatEntryRow"} {← quoted path}",
        s!"{packages "flatEntryStep"} table.filename table.entryText table.count {size} {extent} " ++
          s!"rfl {unfolded} (by decide)")
    unless bound || l.keyed do return ← evaluated
    let quotedPath ← quoted path
    let row := s!"{packages "entryRow"} {← natural (← row.field "offset")} {quotedPath}"
    let step := fun ordinary first valid =>
      s!"{packages "packageEntryStep"} table.root {quotedPath} table.entryText table.count " ++
      s!"table.base {p.total} {size} expectedFiles{i} cursor{i}.entry table.manifests " ++
      s!"cursor{i}.missing {extent} rfl {ordinary} (by decide) {first} {valid} (by decide)"
    if !l.keyed then return (row, step unfolded "rfl" unfolded)
    let label ← l.label path
    let first := if i > 0 then s!"(by simp only [expectedFiles{i}, Array.isEmpty_push])" else "rfl"
    return (row, s!"by\n  have step := {step s!"({contained tracked label})" first s!"pathValid{label}"}\n  " ++
      s!"rw [fileCount{i}] at step\n  with_unfolding_all exact step")
  unless row.hasFields ["offset", "path", "text"] do return ← evaluated
  let offset ← natural (← row.field "offset")
  let wireText ← quoted (← row.strField "text")
  let text ← quoted file.text
  match path with
  | some path =>
    let quotedPath ← quoted path
    if l.flat then
      return (s!"{packages "flatLibraryRow"} {offset} {quotedPath} {wireText}",
        s!"{packages "flatLibraryStep"} table.filename table.entryText {quotedPath} {text} " ++
          s!"table.count table.base {file.offset} {p.total} {size} expectedFiles{i} cursor{i}.entry " ++
          s!"{p.extents.getD file.text ""} rfl rfl {unfolded} rfl")
    if l.keyed then
      let label ← l.label path
      let (role,fresh) := if manifest then ("true", s!"(fun _ => {contained before label})")
        else ("false", "(by decide)")
      let first := if i == 0 then unfolded else
        s!"(by simp only [cursor{i}, expectedFiles{i}, Array.isEmpty_push, Bool.false_and])"
      return (s!"{packages "fileRow"} {offset} (.str {quotedPath}) {wireText}",
        s!"{packages "namedPackageFileStep"} table cursor{i} {quotedPath} {wireText} {text} {size} " ++
          s!"{role} (by with_reducible rfl) rfl {extent} (by decide) pathValid{label} " ++
          s!"({contained tracked label}) {fresh} (by decide) {first}")
  | none => pure ()
  let raw ← jsonTerm (← row.field "path")
  return (s!"{packages "fileRow"} {offset} ({raw}) {wireText}",
    s!"{packages "nonEntryFileStep"} table cursor{i} ({raw}) ({l.terms[i]!} : PhysicalSources.File).path " ++
      s!"{wireText} {text} {p.missing} {size} (by with_reducible rfl) rfl {extent} (by decide) {unfolded}")

/-- The transitions of the files from `start` to `stop`. -/
private def run (l : Layout) (rows : Array Json) (owners : Std.HashSet String) (start stop : Nat)
    (p : Progress) : Quote (Array String × Progress) := do
  let mut p := p
  let mut out := #[]
  for i in [start:stop] do
    let row := rows[i]!
    let file := l.inputs.files[i]!
    let term := l.terms[i]!
    let next := i + 1
    out := out.push s!"def expectedFiles{next} := expectedFiles{i}.push {term}"
    if l.keyed && i < l.inputs.entry then
      out := out.push (s!"theorem fileCount{next} : expectedFiles{next}.size = {next} := by " ++
        s!"simp only [expectedFiles{next}, Array.size_push, fileCount{i}]")
    let manifest := file.label.filter owners.contains
    let before := p.tracked
    if let some name := manifest then
      -- The module of the manifest names its file by this record. The checkers
      -- then compare records and never two arrays of different sizes when
      -- they check the row of the manifest (#1039).
      out := out.push s!"abbrev manifestFile{next} : PhysicalSources.File := {term}"
      out := out.push s!"def missing{next} := {p.missing}.erase {← quoted name}"
      p := { p with missing := s!"missing{next}" }
      if l.keyed then
        let label ← l.label name
        out := out.push s!"def missingKeys{next} := {p.keys}.erase label{label}"
        p := { p with keys := s!"missingKeys{next}", tracked := s!"trackedMissing{next}" }
        out := out.push (s!"theorem {p.tracked} : {manifests "Tracks"} {p.missing} {p.keys} := " ++
          s!"{manifests "erase"} {before} pathKey{label}")
    if l.flat && i != l.inputs.entry && !p.extents.contains file.text &&
        row.hasFields ["offset", "path", "text"] && (row.get "path").str?.isSome then
      let name := s!"fileExtent{i}"
      let extent := match l.sized.names[file.text]? with
        | some binding => binding ++ ".property"
        | none => "by with_unfolding_all rfl"
      out := out.push (s!"theorem {name} : {← quoted file.text}.utf8ByteSize = " ++
        s!"{file.text.utf8ByteSize} := {extent}")
      p := { p with extents := p.extents.insert file.text name }
    let (value,proof) ← l.step p i row file manifest.isSome before
    out := out.push s!"def row{i} : Json := {value}"
    p := { p with
      total := p.total + file.text.utf8ByteSize
      entry := if i == l.inputs.entry then s!"some {i}" else p.entry }
    out := out.push (s!"def cursor{next} : PhysicalSources.Cursor := ⟨expectedFiles{next}, " ++
      s!"{file.offset + file.text.utf8ByteSize + 1}, {p.total}, {p.entry}, {p.missing}⟩")
    out := out.push s!"theorem rowStep{i} : table.step cursor{i} row{i} = .ok cursor{next} := {proof}"
  let own := (Array.range (stop - start)).map (· + start)
  let steps := applied (own.map (s!"{packages "prepend_row"} rowStep{·}")) "h"
  return (out ++ #[
    s!"def rowsFrom{start} (tail : List Json) := {String.join (own.map (s!"row{·} :: ")).toList}tail",
    s!"theorem scanFrom{start} \{tail : List Json} \{last : PhysicalSources.Cursor}",
    s!"    (h : tail.foldlM table.step cursor{stop} = .ok last) :",
    s!"    (rowsFrom{start} tail).foldlM table.step cursor{start} = .ok last :=",
    s!"  {steps}"], p)

/-- The proof that the header of the request prepares the table and the rows. -/
private def prepared (l : Layout) (text : String) : String :=
  let extent := l.extent text
  let bound := l.sized.names.contains text
  let size := text.utf8ByteSize
  if l.flat && bound then
    s!"{packages "flatTableHeader"} wire table.filename table.entryText rows table.count {size} " ++
      s!"rfl rfl rfl {extent} (by decide) rfl (by decide) (by decide)"
  else if bound || l.keyed then
    let starts := (blocks l.inputs.packages.size packageRowsPerModule).map (·.1)
    let checked := if !l.keyed then unfolded else
      s!"(by rw [{packages "manifestFold"} (rows := {applied (starts.map (s!"manifestRows{·}")) "[]"}) " ++
      s!"_ _ _ {unfolded}]; exact {applied (starts.map (s!"manifestScan{·}")) "by rfl"})"
    s!"{packages "packageTableHeader"} wire table.root table.entryText table.base {size} rows " ++
      s!"table.manifests rfl rfl rfl rfl {extent} (by decide) (by decide) (by decide) (by decide) {checked}"
  else "by with_unfolding_all rfl"

/-- The proof of the layout: the runs of transitions, the definition of the
rows, the term of the files and the theorem. -/
structure Proof where
  batches : Array String := #[]
  rows : String := ""
  files : String
  evidence : String

private def statement :=
  "theorem physicalInputs : PhysicalSources.layout wire = .ok sources := by"

def prove (l : Layout) : Quote Proof := do
  let some entry := l.inputs.files[l.inputs.entry]? | throw "missing physical entry"
  let text ← quoted entry.text
  let file ← quoted l.inputs.file
  let rows ← match (← l.wire.field "root_source").get? "files" with
    | none =>
      require (l.inputs.files.size == 1) "expected one flat physical input"
      let proof := if !l.sized.names.contains entry.text then "with_unfolding_all rfl" else
        s!"exact {packages "flatSingleLayout"} wire {file} {text} {entry.text.utf8ByteSize} " ++
          s!"rfl rfl rfl {unfolded} {l.extent entry.text} (by decide)"
      return { files := s!"#[{commas l.terms}]", evidence := s!"{statement}\n  {proof}" }
    | some (.arr rows) => pure rows
    | some _ => throw "invalid physical input rows"
  require (rows.size == l.inputs.files.size) "physical rows differ from files"
  let owners := if l.flat then #[] else l.inputs.packages.map (·.path)
  let names ← if l.keyed then pure s!"names{owners.size}" else
    pure s!"([{commas (← owners.mapM quoted)}] : List String).foldl (fun s n => s.insert n) \{}"
  let table := s!"⟨{file}, {← quoted l.inputs.root}, {entry.offset}, {text}, {rows.size}, manifestNames⟩"
  let mut head := #["def expectedFiles0 : Array PhysicalSources.File := #[]",
    s!"def manifestNames : PhysicalSources.ManifestSet := {names}",
    s!"def table : PhysicalSources.Table := {table}",
    "def cursor0 : PhysicalSources.Cursor := {missing := table.manifests}"]
  if l.keyed then head := head.push "theorem fileCount0 : expectedFiles0.size = 0 := rfl"
  let mut progress : Progress :=
    { keys := s!"keys{owners.size}", tracked := s!"tracked{owners.size}" }
  let bounds := blocks rows.size (if l.keyed then packageRowsPerModule else rowsPerModule)
  let set := owners.foldl (·.insert ·) ({} : Std.HashSet String)
  let mut batches := #[]
  for (start,stop) in bounds do
    let (out,next) ← l.run rows set start stop progress
    batches := batches.push (lines (head ++ out))
    head := #[]
    progress := next
  let data := applied (bounds.map (s!"rowsFrom{·.1}")) "[]"
  let scan := applied (bounds.map (s!"scanFrom{·.1}")) "by rfl"
  let finish := if l.keyed then
      s!"exact {packages "finishWithEmptyManifests"} ({manifests "isEmpty"} {progress.tracked} (by decide))"
    else if l.flat then "rfl"
    -- Labels `name@version/Vastitas.toml` often have one length. The set of
    -- manifests then compares their bytes, which `rfl` does not unfold
    -- (#1046).
    else "with_unfolding_all rfl"
  return {
    batches, rows := s!"def rows : Array Json := ({data}).toArray", files := s!"expectedFiles{rows.size}"
    evidence := lines #[
      "theorem prepared : PhysicalSources.prepare wire = .ok (.inr (table, rows)) := " ++
        l.prepared entry.text,
      statement,
      s!"  apply {packages "table_layout"} prepared (last := cursor{rows.size})",
      s!"  · exact {scan}",
      s!"  · {finish}"] }

end Layout

/-- The request with its checked rows of files and packages. Each package is
the row that the modules of the declarations define, so this term spells no
second copy of the functions (#1061). -/
def requestTerm (wire : Json) (packageRows : Array String) : Quote String := do
  let source ← wire.field "root_source"
  let rows := [("packages", s!".arr #[{commas packageRows}]")]
  if (source.get? "files").isNone then return ← jsonTerm wire rows
  jsonTerm wire (("root_source", ← jsonTerm source [("files", ".arr rows")]) :: rows)

end Vastitas.Host.Verification
