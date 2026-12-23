import cli.Verification.Toolchain

/-! The versioned Fast coverage ledger (#282): the pinned checker and policy,
the export forms that the audit admits, and the Oracle certificate of each
LLVM publication kind. A stale, ambiguous or unsupported ledger fails closed. -/
namespace Vastitas.Host.Verification

open Toolchain (release commit checker)

/-- The record forms that the audit of an export admits and the checker
supports, by group. Any other form is unsupported. -/
def exportForms : List (String × List String) := [
  ("names", ["str", "num"]),
  ("levels", ["param", "succ", "max", "imax"]),
  ("expressions", ["bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal",
    "strVal"]),
  ("declarations", ["axiom", "def", "thm", "opaque", "quot", "inductive"])]

namespace Coverage

def version := 1

def ledger := include_str "../../config/fast-coverage.json"

/-- `VastitasOracle.<Name>Certificate` with an ASCII name that starts with a
capital letter. -/
private def certificateName (name : String) : Bool :=
  match (name.dropPrefix? "VastitasOracle.").bind (·.dropSuffix? "Certificate") with
  | some stem =>
    let stem := stem.toString.toList
    stem.head?.any Char.isUpper && stem.all Char.isAlpha
  | none => false

/-- Validate a ledger and return the certificate of each publication kind. -/
def read (text : String) : Except String (Array (String × String)) := do
  let need := fun (ok : Bool) (message : String) =>
    if ok then pure () else throw message
  let j ← (Json.parse text).mapError ("Fast coverage ledger: " ++ ·)
  need (j.hasFields ["ledger", "version", "lean", "lean_commit", "checker", "policy_sha256",
      "standard_axioms_sha256", "export_forms", "publications"])
    "the Fast coverage ledger has other fields"
  need (j.get "ledger" == .str "vastitas-fast-coverage" && j.get "version" == .nat version)
    s!"the Fast coverage ledger is not version {version}"
  need (j.get "lean" == .str release && j.get "lean_commit" == .str commit &&
      j.get "checker" == .str checker)
    "the Fast coverage ledger names another Lean or nanoda"
  need (j.get "policy_sha256" == .str (Sha256.digest Toolchain.policyFile.toUTF8) &&
      j.get "standard_axioms_sha256" == .str (Sha256.digest standard))
    "the Fast coverage ledger is stale: the nanoda policy or standard axioms changed"
  let forms := j.get "export_forms"
  need (forms.hasFields (exportForms.map (·.1)) && exportForms.all fun (group,names) =>
      forms.get group == .arr (names.toArray.map .str))
    "the Fast coverage ledger names other export forms"
  let invalid := "the Fast coverage ledger names an invalid publication"
  let .obj publications := j.get "publications" | throw invalid
  need (!publications.isEmpty) invalid
  publications.mapM fun (kind,name) => do
    let some name := name.str?.filter certificateName | throw invalid
    return (kind,name)

/-- The receipt entry of the ledger, if it proves `kind` with `certificate`. -/
def entry (text kind certificate : String) : Except String Json := do
  let publications ← read text
  let some (_,name) := publications.find? (·.1 == kind)
    | throw s!"the program is outside the certified fragment: the Fast coverage ledger version {version} does not cover the LLVM publication {kind}"
  if name != certificate then throw s!"the Fast coverage ledger names another certificate for {kind}"
  return .obj #[("version", .nat version), ("sha256", .str (Sha256.digest text.toUTF8))]

end Coverage
end Vastitas.Host.Verification
