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

private def cursorRow (before s : Cursor) : Except String Lean.Json := do
  unless s.decls.deps.isEmpty && s.decls.geometry.isNone do
    throw "manifest proof requires a package without dependency or geometry declarations"
  let table ← match s.tables.toList with
    | [] => pure none
    | [(["package"], form)] => pure (some (tableName form))
    | _ => throw "manifest proof requires package fields only"
  let inPackage ← match s.tableField with
    | .root => pure false
    | .package => pure true
    | _ => throw "manifest proof requires a root or package table"
  let inlinePackage ← match s.inlineTables with
    | [] => pure false
    | [.package] => pure true
    | _ => throw "manifest proof requires package fields only"
  let mut fields := [("table", Lean.toJson table), ("inPackage", Lean.toJson inPackage),
    ("inlinePackage", Lean.toJson inlinePackage), ("hasSourceRoot", Lean.toJson s.hasSourceRoot),
    ("endValue", Lean.toJson s.endValue)]
  -- The reader assigns each metadata field once. Later transitions refer to that value.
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
    let some (result, stop) := Cursor.step text state pos | throw (IO.userError "invalid manifest transition")
    match result with
    | .done final =>
      let some doc := Cursor.document? text final stop | throw (IO.userError "incomplete manifest")
      out.putStrLn (Lean.Json.mkObj [("stop", Lean.toJson stop.byteIdx), ("name", Lean.toJson doc.metadata.name),
        ("version", Lean.toJson doc.metadata.version), ("edition", Lean.toJson doc.metadata.edition)]).compress
      return
    | .yield updated =>
      let row ← IO.ofExcept (cursorRow state updated)
      out.putStrLn (Lean.Json.mkObj [("stop", Lean.toJson stop.byteIdx), ("cursor", row)]).compress
      pos := stop
      state := updated
  throw (IO.userError "manifest cursor budget exhausted")
