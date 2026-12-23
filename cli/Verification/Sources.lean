import cli.Verification.Declarations
import Std.Data.HashSet.Basic

/-! The physical files of a request, and the part of them that the proof of
the public source program reads. -/
namespace Vastitas.Host.Verification

/-- Whether a text has no trigger of the scan for exact declarations, which
are `resource` and `indexed`. Its pieces then prove the scan unnecessary. -/
def quiet (text : String) : Bool := Id.run do
  let b := text.toUTF8
  let resource := "resource".toUTF8
  let indexed := "indexed".toUTF8
  for h : i in [:b.size] do
    if b[i] == 114 && b.extract i (i + resource.size) == resource then return false
    if b[i] == 105 && b.extract i (i + indexed.size) == indexed then return false
  return true

/-- A physical input: its path in the request, its offset and its text. -/
structure PhysicalFile where
  name : ByteArray
  offset : Nat
  text : String
  quiet : Bool := Verification.quiet text
  deriving BEq, Inhabited

/-- The name of a file as text. Another name has no string literal. -/
def PhysicalFile.label (f : PhysicalFile) : Option String := String.fromUTF8? f.name

/-- A package: the path of its manifest, its name and version, and its
dependencies as pairs of an alias and a manifest. -/
structure PackageOwner where
  path : String
  name : String
  version : String
  dependencies : Array (String × String)
  deriving BEq

/-- The physical layout of a request. The packages are in the order of their
dependencies. -/
structure PhysicalInputs where
  files : Array PhysicalFile
  /-- The file that holds the text of the entry. -/
  entry : Nat
  file : String
  root : String
  legacyGeometry : Bool
  packages : Array PackageOwner
  deriving BEq

private def fileName : Json → Option ByteArray
  | .str path => some path.toUTF8
  | .arr bytes => (bytes.mapM fun (b : Json) => do
      let n ← b.nat?
      if n < 256 then some n.toUInt8 else none).map ByteArray.mk
  | _ => none

/-- The files and packages that a request records. The driver compares the
request with the files on the disk. -/
def PhysicalInputs.of (wire : Json) : Gen PhysicalInputs := do
  let string := fun (j : Json) => do
    let .str text := j | throw "expected a string"
    return text
  let source ← wire.field "root_source"
  let offsetOf := fun (row : Json) => do
    let some n := (← row.field "offset").nat? | throw "invalid physical source offset"
    require (n < 2 ^ 64) "invalid physical source offset"
    return n
  let rows ← match source.get? "files" with
    -- A single file with a UTF-8 name is the `file` of the request.
    | none => pure #[.obj #[("path", ← wire.field "file"), ("offset", .nat 0)]]
    | some (.arr rows) => pure rows
    | _ => throw "invalid physical inputs"
  let start ← offsetOf source
  let mut files : Array PhysicalFile := #[]
  let mut last := none
  for row in rows do
    let some name := fileName (← row.field "path") | throw "invalid physical input path"
    let offset ← offsetOf row
    -- The row of the entry has no text of its own.
    let holder := if offset == start then source else row
    if offset == start then last := some files.size
    files := files.push { name, offset, text := ← string (← holder.field "text") }
  let some entry := last | throw "missing physical entry"
  let packages ← (← wire.arrField "packages").mapM fun package => do
    let dependencies ← (← package.arrField "dependencies").mapM fun edge =>
      return (← string (← edge.field "alias"), ← string (← edge.field "target"))
    return {
      path := ← string (← package.field "source"), name := ← string (← package.field "name")
      version := ← string (← package.field "version"), dependencies : PackageOwner }
  let .bool legacyGeometry := (wire.get? "legacy_geometry").getD (.bool false)
    | throw "invalid compatibility profile"
  return {
    files, entry, legacyGeometry, packages
    file := ← string (← wire.field "file"), root := ← string (← wire.field "root") }

/-- Whether the program holds an exact declaration or a realization. The
request of `ExactModelSource.check` is then not empty, and the package walk
scans every source text with it. -/
partial def hasRequest : Json → Bool
  | .obj fields => fields.any fun (key,value) =>
    (key == "kind" && [.str "exact_geometry", .str "realization", .str "affine_realization"].contains value) ||
      hasRequest value
  | .arr items => items.any hasRequest
  | _ => false

/-- The work of the kernel and the memory of the replay grow with the scanned
bytes of the whole program, so all scanned texts share one limit (#1038). -/
def scannedBytes := 24576

/-- What the proof of the public source program covers: every file, and as a
source text each one but the package manifests. -/
structure Sources extends PhysicalInputs where
  /-- For each file, the package whose manifest it is. -/
  manifests : Array (Option Nat)
  /-- Whether the program is a package with manifests. -/
  package : Bool
  request : Bool
  /-- Each source text once, in the order of the files. -/
  texts : Array String

private def outside := "the program is outside the certified source fragment: "

/-- The certified source fragment: the kernel scans each text with a trigger,
and with a request every source text of a package. -/
def Sources.of (inputs : PhysicalInputs) (package request : Bool) : Gen Sources := do
  require (!request || package) <| outside ++
    "public source proof scans exact declarations and realizations only in package programs"
  let mut owners : Std.HashMap ByteArray Nat := {}
  if package then
    for (owner,i) in inputs.packages.zipIdx do
      let name := owner.path.toUTF8
      require (!owners.contains name) "repeated package manifest"
      owners := owners.insert name i
  let manifests := inputs.files.map fun file => owners[file.name]?
  let mut rows := Array.replicate inputs.packages.size 0
  let mut seen : Std.HashSet String := {}
  let mut texts := #[]
  let mut scanned := 0
  for (file,manifest) in inputs.files.zip manifests do
    if let some owner := manifest then
      rows := rows.modify owner (· + 1)
      continue
    if request || !file.quiet then scanned := scanned + file.text.utf8ByteSize
    unless seen.contains file.text do
      seen := seen.insert file.text
      texts := texts.push file.text
  require (scanned ≤ scannedBytes) <| outside ++
    s!"public source proof scans at most {scannedBytes} bytes of texts with the resource " ++
    "or indexed triggers, or of all texts of a program with exact declarations or realizations"
  require (!package || rows.all (· == 1)) "a package manifest must be exactly one physical input"
  require (inputs.files.size > 1 || !texts.isEmpty) "a single physical input must be a source text"
  return { inputs with manifests, package, request, texts }

/-- The files whose scans have a proof of their own: each source text with a
trigger, unless the package walk scans it. -/
def Sources.scanned (s : Sources) (i : Nat) : Bool :=
  !s.request && s.manifests[i]!.isNone && !(s.files[i]?.all (·.quiet))

end Vastitas.Host.Verification
