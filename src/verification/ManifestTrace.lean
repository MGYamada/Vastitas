import Lean
import VastitasKernel.ManifestMetadata

/-! Produce untrusted cursor proposals for a package manifest. The certificate
checks every transition against the physical input with the public reader. -/
open VastitasKernel.ManifestMetadata

private def tableName : TableForm → String
  | .implicitParent => "implicitParent"
  | .header => "header"
  | .dotted => "dotted"
  | .inlineTable => "inlineTable"

private def written (v : Written) : Lean.Json :=
  .arr #[Lean.toJson v.text, Lean.toJson v.start, Lean.toJson v.stop]

private def fieldJson : Field → Lean.Json
  | .root => "root" | .package => "package" | .name => "name" | .version => "version"
  | .edition => "edition" | .sourceRoot => "sourceRoot" | .dependencies => "dependencies"
  | .geometry => "geometry"
  | .dependency alias => .arr #["dependency", written alias]
  | .dependencyPath alias => .arr #["dependencyPath", written alias]
  | .setting name => .arr #["setting", Lean.toJson name]
  | .role key => .arr #["role", Lean.toJson key]

-- A single path can introduce parent tables followed by its own table.
private def tableKeys : Field → List (List String)
  | .package | .name | .version | .edition | .sourceRoot => [["package"]]
  | .dependencies => [["dependencies"]]
  | .dependency alias | .dependencyPath alias => [["dependencies"], ["dependencies", alias.text]]
  | .geometry => [["geometry_compat"]]
  | .setting name | .role (name :: _) => [["geometry_compat"], ["geometry_compat", name]]
  | .root | .role [] => []

private def dependency (v : Option Dependency) : Lean.Json :=
  Lean.toJson (v.map fun d => Lean.Json.arr #[written d.alias, written d.path])

private def cursorRow (before s : Cursor) (field : Option Field) : Lean.Json := Id.run do
  let mut fields := [("tableField", fieldJson s.tableField), ("inlineTables", Lean.toJson (s.inlineTables.map fieldJson)),
    ("hasSourceRoot", Lean.toJson s.hasSourceRoot), ("endValue", Lean.toJson s.endValue)]
  if let some key := field then
    let mut changes := #[]
    for path in tableKeys key do
      if let some form := s.tables.get? path then
        if (before.tables.get? path).map tableName != some (tableName form) then
          changes := changes.push (Lean.Json.arr #[Lean.toJson path, Lean.toJson (tableName form)])
    if !changes.isEmpty then fields := ("tables", .arr changes) :: fields
    match key with
    | .dependency alias | .dependencyPath alias =>
      if let some value := s.decls.deps.get? alias.text then
        if (before.decls.deps.get? alias.text).map dependency != some (dependency value) then
          fields := ("dependency", .arr #[Lean.toJson alias.text, dependency value]) :: fields
    | _ => pure ()
    let geom := fun (rows : List (List String × Written)) =>
      Lean.toJson (rows.map fun (path, value) => Lean.Json.arr #[Lean.toJson path, written value])
    if let some rows := s.decls.geometry then
      if before.decls.geometry.map geom != some (geom rows) then fields := ("geometry", geom rows) :: fields
  for (key, old, updated) in [("name", before.name, s.name), ("version", before.version, s.version),
      ("edition", before.edition, s.edition)] do
    if old.isNone then
      if let some value := updated then fields := (key, Lean.toJson value) :: fields
  return Lean.Json.mkObj fields

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one manifest")
  let text ← IO.FS.readFile file
  let some initial := Cursor.start? text | throw (IO.userError "invalid initial byte position")
  let out ← IO.getStdout
  out.putStrLn (Lean.toJson initial.byteIdx).compress
  let mut state : Cursor := {}
  let mut pos := initial
  for _ in [:text.utf8ByteSize + 2] do
    let some ((result, field), stop) := Cursor.stepWithField text state pos | throw (IO.userError "invalid manifest transition")
    match result with
    | .done final =>
      let some doc := Cursor.document? text final stop | throw (IO.userError "incomplete manifest")
      out.putStrLn (Lean.Json.mkObj [("stop", Lean.toJson stop.byteIdx), ("name", Lean.toJson doc.metadata.name),
        ("version", Lean.toJson doc.metadata.version), ("edition", Lean.toJson doc.metadata.edition)]).compress
      return
    | .yield updated =>
      let row := cursorRow state updated field
      out.putStrLn (Lean.Json.mkObj [("stop", Lean.toJson stop.byteIdx), ("cursor", row)]).compress
      pos := stop
      state := updated
  throw (IO.userError "manifest cursor budget exhausted")
