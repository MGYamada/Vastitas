import cli.Json
import cli.Platform

/-! The pinned Lean toolchain, its independent checker and the reviewed policy
of that checker. The verification modes and `audit-lean` use the same pins. -/
namespace Vastitas.Host.Toolchain

def release := "4.35.0"
def toolchain := "leanprover/lean4:v" ++ release
def commit := "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
def checker := "nanoda_bin 0.4.19"

#guard (include_str "../lean-toolchain").trimAscii.toString == toolchain
#guard (include_str "../lean-kernel/lean-toolchain").trimAscii.toString == toolchain

/-- The directory of the toolchain in an elan home. -/
def directory (home : Path) : Path :=
  join (join home "toolchains") ((toolchain.replace "/" "--").replace ":" "---")

/-- The standard axioms, in the order in which the standard export names them. -/
def axioms := ["propext", "Classical.choice", "Quot.sound"]

/-- The file of the reviewed policy. The coverage ledger pins its digest. -/
def policyFile := include_str "../config/nanoda-internal-audit.json"

-- Pin the reviewed file at elaboration. Even a misspelled/extra key that
-- nanoda would silently ignore must stop the build, before running a tool.
private def policy := policyFile.trimAscii.toString
#guard policy == r#"{
  "use_stdin": false,
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 1,
  "print_axioms": false,
  "print_success_message": true
}"#

/-- The configuration of the checker for one export. JSON can hold only a
UTF-8 path. -/
def configuration (export_ : Path) : Option ByteArray := do
  let name ← String.fromUTF8? export_
  return ((policy.dropEnd 1).toString ++ ",\"export_file_path\":" ++ Json.quote name ++ "}").toUTF8

end Vastitas.Host.Toolchain
