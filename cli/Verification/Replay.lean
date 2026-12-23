import cli.Verification.Certificate
import cli.Verification.Modules

/-! The last stages of `--mode=fast` and `--mode=official` (#282): export the
proof, seal it, audit it and replay it with the checker of the mode. -/
namespace Vastitas.Host.Verification

/-- White space of Unicode, and the separators U+001C to U+001F. -/
private def blank (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || (0x2000 ≤ n && n ≤ 0x200a) ||
    [0x85, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000].contains n

/-- Whether the checker confirmed exactly `count` declarations and gave no
diagnostic. -/
def confirms (output diagnostics : ByteArray) (count : Nat) : Bool :=
  count > 0 && output == s!"Checked {count} declarations with no errors\n".toUTF8 &&
    (String.fromUTF8? diagnostics).any (·.all blank)

/-- White space beyond this size does not count as an empty log. -/
private def logLimit := 1024 * 1024

private def nanoda (s : Session) (sealed : Path) (count : Nat) : IO (Phase × String × Json) := do
  let some config := Toolchain.configuration sealed
    | fail "the export path must be UTF-8 to be passed to nanoda"
  let policy := join s.work "nanoda.json"
  context (Files.writeNew policy config) fun _ => "cannot write the nanoda policy"
  -- The checks run in succession. On macOS the cache of large allocations
  -- would keep the space of many earlier declarations (#1069).
  let updates := if System.Platform.isOSX then #["MallocLargeCache=0".toUTF8] else #[]
  let (phase,out) ← s.phase "nanoda" (#["/bin/sh", "-c",
      "ulimit -S -s 49152 || exit 2; exec \"$@\"", "nanoda-stack"].map String.toUTF8 ++
    #[join s.toolchain "bin/nanoda_bin", policy]) (updates := updates)
  let log ← context (Files.readHead (join s.work "nanoda.stderr") (logLimit + 1)) fun _ =>
    "cannot read nanoda diagnostics"
  unless log.size ≤ logLimit && confirms out log count do
    fail "nanoda did not confirm the complete declaration count"
  return (phase, "checked_declarations", .nat count)

private def leanchecker (s : Session) (sealed : Path) : IO (Phase × String × Json) := do
  -- `--from-export` replays into an empty environment of the official kernel
  -- and checks the quotient primitives that it reconstructs.
  let (phase,out) ← s.phase "official_export"
    #[join s.toolchain "bin/leanchecker", "--from-export".toUTF8, sealed] (limitMs := officialLimit)
  let log ← context (stat (join s.work "official_export.stderr")) fun _ =>
    "cannot read the leanchecker diagnostics"
  unless out == "Lean default kernel accepts the solution\n".toUTF8 && log.size == 0 do
    fail "missing official replay of the complete export"
  return (phase, "official_replay", .bool true)

/-- Fields of a receipt, and the records of the workers in their order. -/
structure Report where
  fields : Array (String × Json) := #[]
  phases : Array Json := #[]

/-- Export the authority `module` from `roots` with the definition `goal`, and
then the proof `theorem_` of the module `Certificate`. Seal the proof as an
extension of the authority, audit the whole and replay it. -/
def audit (mode : Mode) (s : Session) (module : String) (roots : Array String)
    (goal theorem_ : String) : IO Report := do
  let environment ← standardEnvironment s.work s.toolchain
  let authority := join s.work "authority.ndjson"
  let (closure,record,roots) ← exportRoots s authority module roots ⟨dotted goal,"def",none⟩
  let generated := join s.work "generated.ndjson"
  let (proof,_) ← s.phase "export_proof" (leanexport s "Certificate" (roots.push theorem_))
    (output := some generated)
  let sealed := join s.work "sealed.ndjson"
  let certificate ← sealCertificate generated authority sealed
  let bytes ← privateFileBytes s.work
  -- The later stages read only the sealed file.
  context (unlink authority) fun _ => "cannot remove the authority export"
  context (unlink generated) fun _ => "cannot remove the proof export"
  let (whole,_) ← inspectFile sealed
    ⟨dotted theorem_, "thm", some (closure.records, dotted goal)⟩
  let (replay,field,value) ← match mode with
    | .fast => nanoda s sealed whole.declarations
    | .official => leanchecker s sealed
  return {
    fields := #[
      ("standard_environment", environment),
      ("authority_closure", record),
      ("certificate", certificate),
      ("private_file_bytes_at_seal", .nat bytes),
      ("exported_declarations", .nat whole.declarations),
      (field, value)]
    phases := #[proof.record, replay.record] }

end Vastitas.Host.Verification
