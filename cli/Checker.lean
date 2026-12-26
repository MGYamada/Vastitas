import cli.Embedded
import cli.Frontend
import cli.Kernel
import cli.Toolchain

/-! One call of the kernel, and what its answer means to the user. The kernel
returns places as offsets of the compilation unit with the line and the column
in the file. It never supplies a path. -/
namespace Vastitas.Host.Checker

open Frontend (Inputs Span)

/-- The kernel of this compiler, and the program that it checks. -/
structure Checker where
  executable : Path
  /-- The directory of the kernel's sources, empty for a selected executable. -/
  root : Path
  identity : Embedded.Identity
  request : ByteArray
  inputs : Inputs
  /-- A flat unit, which is sent as one package (#533). -/
  flat : Bool
  /-- A function of the program has output statements. -/
  observed : Bool

/-- An answer. The revision of the function keeps its spelling. -/
structure Response where
  fields : Json
  revision : Option Json.Raw

private def decode (answer : ByteArray) : Except String Response := do
  let fields ← Json.Raw.document answer
  let (revision,fields) := fields.partition (·.1 == "function_revision")
  let fields ← fields.mapM fun (name,value) => return (name, ← value.value)
  return ⟨.obj fields, revision[0]?.map (·.2)⟩

private def number (j : Json) (default : Nat) : Nat :=
  match j with
  | .nat n => n
  | _ => default

private def span (item : Json) : Span :=
  let place := item.get "span"
  { start := number (place.get "start") 0, line := number (place.get "line") 1
    column := number (place.get "column") 1 }

/-- The place of a geometry role in a manifest. The kernel can only name a role
that the frontend read. -/
private def geometrySpan (inputs : Inputs) (item : Json) : Option Span := do
  let entry := item.get "geometry_entry"
  let source ← (entry.get "source").str?
  let key ← (entry.get "key").str?
  let file ← inputs.files.find? (lossy ·.path == source)
  return (← file.roles.find? (·.1 == key)).2

/-- The kernel's message for legacy geometry without a compatibility export,
and the note on it for a package that uses output (#836). A flat unit always
has the legacy geometry (#533). -/
private def legacyGeometry :=
  "legacy geometry syntax requires exactly one explicit library compatibility export"
private def legacyGeometryWithOutput := "help: a package that uses `show!` or `println!` has the " ++
  "legacy geometry only with a `[geometry_compat]` export; use `std::geometry`, declare the " ++
  "export, or omit the output statements"

/-- The lines of one diagnostic with its notes. -/
private def Checker.render (c : Checker) (item : Json) : String := Id.run do
  let line := fun (code message : String) (span : Span) => c.inputs.diagnostic ⟨code,message,span⟩
  -- The kernel names the declarations of a flat unit without its package (#836).
  let shown := fun (message : String) =>
    if c.flat then message.replace "legacy_flat::" "" else message
  let code := (item.get "code").str?.getD "E_BACKEND"
  let message := (item.get "message").str?.getD "backend rejected input"
  let mut out := line code (shown message) ((geometrySpan c.inputs item).getD (span item))
  if c.observed && code == "E_TYPE" && message == legacyGeometry then
    out := out ++ "\n" ++ line "note" legacyGeometryWithOutput (span item)
  if let .arr notes := item.get "notes" then
    for note in notes do
      if let some message := (note.get "message").str? then
        out := out ++ "\n" ++ line "note" (shown message) (span note)
  return out

/-- Run the kernel and accept its answer only with a complete envelope: the
version, the identity, the success flag and the exit status. -/
def Checker.run (c : Checker) (mode : String) (target : Array String := #[]) : IO Response := do
  let output ← Kernel.invoke c.executable mode.toUTF8 (target.map String.toUTF8) c.request
  let response ← match decode output.stdout with
    | .ok response => pure response
    | .error e => fail s!"E_PROTOCOL: invalid backend response: {e}\n{lossy output.stderr}"
  let fields := response.fields
  let kernel := fields.get "kernel"
  let reported := do
    return Kernel.Identity.mk (← (kernel.get "sources").str?).toUTF8 (← (kernel.get "lean").str?).toUTF8
  let expected := ⟨c.identity.kernelSources.toUTF8, Toolchain.release.toUTF8⟩
  let ok := match fields.get "ok" with
    | .bool ok => some ok
    | _ => none
  match Kernel.verdict c.executable c.root expected reported Frontend.Wire.protocol
      (number (fields.get "version") 0) ok output.status output.stderr with
  | .accepted => return response
  | .rejected reason => fail reason
  | .diagnostics note =>
    let .arr items := fields.get "diagnostics" | fail "E_PROTOCOL: backend failure has no diagnostics"
    if items.isEmpty then fail "E_PROTOCOL: backend failure has no diagnostics"
    fail ("\n".intercalate (items.toList.map c.render) ++ note)

end Vastitas.Host.Checker
