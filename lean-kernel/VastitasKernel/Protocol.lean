import Lean.Data.Json
import VastitasKernel.Program

namespace VastitasKernel
open Lean

/-- The wire schema epoch: the one protocol version that this kernel accepts
and answers with (#533). The driver and `--version` take the number from this
definition (`build.rs` reads it), and the build fails unless the frontend writes
the same number, so a compiler and a kernel of the same build agree on it. -/
def currentProtocol : Nat := 10

/-- The sole admitted source edition. Every wire package, including the
protected synthetic package of a flat unit, must explicitly name it. Edition
admission leaves the existing package identity (source/name/version) intact. -/
def currentEdition : String := "2026"

/-- The message of a request at any other version: the retired protocols 2 to
9 and every other number. A request is never read under another schema. -/
def unsupportedProtocolVersion (version : Nat) : String :=
  s!"IR protocol version {version} is not protocol {currentProtocol} of this kernel; " ++
    "the compiler and the kernel must come from the same Vastitas build: rebuild them together"

def spanJson (s : Span) : Json := Json.mkObj [
  ("start", toJson s.start), ("end", toJson s.end),
  ("line", toJson s.line), ("column", toJson s.column)]

def diagnosticJson (d : Diagnostic) : Json := Json.mkObj <| [
  ("code", toJson d.code), ("message", toJson d.message), ("span", spanJson d.span),
  ("notes", toJson (d.notes.map fun note => Json.mkObj [
    ("message", toJson note.message), ("span", spanJson note.span)]))] ++
  match d.geometryEntry with
  | none => []
  | some (source, key) => [("geometry_entry", Json.mkObj [
      ("source", toJson source), ("key", toJson key)])]

def failureJson (d : Diagnostic) (version : Nat := currentProtocol) : Json := Json.mkObj [
  ("version", toJson version), ("ok", toJson false),
  ("diagnostics", toJson [diagnosticJson d])]

def successJson : Json :=
  Json.mkObj [("version", toJson currentProtocol), ("ok", toJson true)]

end VastitasKernel
