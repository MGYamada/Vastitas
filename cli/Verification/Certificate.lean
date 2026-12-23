import cli.Verification.Closure

/-! The sealed certificate: the export of the authority and the proof as its
extension. -/
namespace Vastitas.Host.Verification

/-- The size limit of an export and of a certificate. -/
def maxExport := 1024 * 1024 * 1024
/-- Export passes that may add the missing members of mutual blocks. -/
def exportPasses := 8

/-- The command that exports `module` from `roots`. -/
def leanexport (s : Session) (module : String) (roots : Array String) : Array ByteArray :=
  #[join s.toolchain "bin/leanexport", module.toUTF8, "--".toUTF8] ++ roots.map String.toUTF8

/-- Export `module` from `roots` to `image`. Each pass replaces the image,
which must stay within its limit and pass the audit. Declarations that a pass
misses are further roots of the next one. Returns the record of the closure
and all of its roots. -/
def exportRoots (s : Session) (image : Path) (module : String) (roots : Array String)
    (subject : Subject) : IO (Closure × Json × Array String) := do
  let mut requested : Std.HashSet String := {}
  let mut additional := #[]
  let mut phases := #[]
  for pass in [:exportPasses] do
    let phase ← s.measure s!"export_boxed_{pass}" (leanexport s module (roots ++ additional))
      (output := some image)
    phases := phases.push phase.record
    let size ← if phase.passed then
        (·.size.toNat) <$> context (stat image) fun _ => "cannot inspect the authority export"
      else pure 0
    unless phase.passed && size ≤ maxExport do
      fail "failed or oversized authority export for boxed"
    let (closure,missing) ← inspectFile image subject (partial_ := true)
    if missing.isEmpty then
      return (closure, .obj (closure.fields ++ #[
        ("additional_roots", .nat additional.size),
        ("export_passes", .nat (pass + 1)),
        ("bytes", .nat size),
        ("export_measurements", .arr phases)]), roots ++ additional)
    for name in missing do
      if requested.contains name then
        fail "pinned exporter did not emit a requested declaration"
      requested := requested.insert name
      additional := additional.push name
    unless additional.size ≤ maxRoots &&
        additional.foldl (fun n name => n + name.utf8ByteSize + 1) 0 < maxRootBytes do
      fail unsupportedSize
  fail "mutual closure exceeds qualification bound"

private def blockSize := 65536

private def withFile (fd : UInt32) (use : IO α) : IO α := do
  try use finally Process.close fd

private def readBlock (fd : UInt32) (count : Nat) (what : String) : IO ByteArray :=
  context (Files.readUpTo fd count) fun _ => s!"cannot read the {what}"

/-- Append the rest of `source` to the image, up to `size` bytes in all. -/
private def appendProof (source image : UInt32) (base size : Nat) (digest : Sha256.State) :
    IO Sha256.State := do
  let mut digest := digest
  let mut total := base
  repeat
    checkInterrupt
    let block ← readBlock source blockSize "candidate certificate"
    if block.isEmpty then break
    total := total + block.size
    if total > size then fail "certificate grew during snapshot"
    digest := digest.update block
    context (Files.writeAll image block) fun _ => "cannot write the private certificate"
  if total != size then fail "truncated certificate"
  return digest

/-- Seal a candidate: a regular file within its limit that starts with every
byte of the private image `authority` and continues with a proof. Append the
proof to the image, which then gets the name `destination` in the same private
directory. After the comparison every failure, also a signal, restores the
image. Returns the size and the digest of the whole. -/
def sealCertificate (candidate authority destination : Path) : IO Json := do
  let source ← context (Files.openInput candidate) fun _ => "cannot open the candidate certificate"
  withFile source do
  let image ← context (Files.openInPlace authority) fun _ => "cannot open the authority image"
  withFile image do
  let info ← context (fstat source) fun _ => "cannot inspect the candidate certificate"
  let base := (← context (fstat image) fun _ => "cannot inspect the authority image").size
  let size := info.size
  unless info.regular && size.toNat ≤ maxExport do
    fail "expected bounded regular certificate with a proof suffix"
  let differs := "declaration environment differs from current input"
  if size < base then fail s!"{differs}: incomplete prefix"
  let mut digest : Sha256.State := {}
  repeat
    checkInterrupt
    let expected ← readBlock image blockSize "authority image"
    if expected.isEmpty then break
    if (← readBlock source expected.size "candidate certificate") != expected then fail differs
    digest := digest.update expected
  if size == base then fail "expected a certificate with a proof suffix"
  try
    digest ← appendProof source image base.toNat size.toNat digest
    -- Both names are private. The first one goes before the replay.
    context (Files.link authority destination) fun _ => "cannot link the sealed certificate"
  catch e =>
    if let .error restore ← (Files.truncate image base).toBaseIO then
      fail s!"{e}; restoring the authority image failed: {restore}"
    throw e
  return .obj #[("bytes", .nat size.toNat), ("sha256", .str digest.finish)]

/-- Bytes of the regular files directly in a directory. No link is followed,
and a file with two names counts once. -/
def privateFileBytes (work : Path) : IO Nat := do
  let mut seen : Std.HashSet (UInt64 × UInt64) := {}
  let mut total := 0
  for name in ← context (entries work) fun _ => "cannot list the private directory" do
    let info ← context (stat (join work "" ++ name) (follow := false)) fun _ =>
      "cannot inspect a private file"
    let id := (info.id.device, info.id.inode)
    if info.regular && !seen.contains id then
      seen := seen.insert id
      total := total + info.size.toNat
  return total

end Vastitas.Host.Verification
