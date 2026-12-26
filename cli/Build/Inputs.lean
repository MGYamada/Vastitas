import cli.Files
import cli.Json
import cli.Sha256

/-! The files of one link. Each lies in the private directory of the build, and
the record of the build has the SHA-256 of its bytes. -/
namespace Vastitas.Host.Build

structure Stage where
  directory : Path
  /-- The digests by logical name. No name depends on a location, so that two
  records can be compared. -/
  digests : Array (String × String) := #[]
  /-- The files outside the directory that the output must not replace. -/
  sources : Array Files.Protected := #[]

/-- Read a file in parts of 64 KiB. -/
private def digestOf (fd : UInt32) (limit : Nat) (each : ByteArray → IO Unit) : IO (Nat × String) := do
  let mut state : Sha256.State := {}
  while state.size < limit do
    checkInterrupt
    let some part ← Process.read fd (min 65536 (limit - state.size)).toUSize | continue
    if part.isEmpty then break
    each part
    state := state.update part
  return (state.size, state.finish)

def Stage.path (s : Stage) (name : String) : Path := join s.directory name

/-- Write the bytes of a file that the compiler brings. -/
def Stage.write (s : Stage) (name : String) (bytes : ByteArray) : IO Stage := do
  Files.writeNew (s.path name) bytes
  return { s with digests := s.digests.push (name, Sha256.digest bytes) }

/-- Name the digest of a file that already lies in the directory. -/
def Stage.identify (s : Stage) (name : String) : IO Stage := do
  let fd ← Files.openInput (s.path name)
  let (_,digest) ← try digestOf fd (2 ^ 63) fun _ => pure () finally Process.close fd
  return { s with digests := s.digests.push (name,digest) }

/-- Copy a file of the system once, so that its digest is that of the bytes that
the linker reads. `name` is its name in the record, and in the directory below
`place`. -/
def Stage.copy (s : Stage) (source : Path) (name kind : String) (place := "") :
    IO (Stage × String) := do
  let canonical ← realpath source
  checkInterrupt
  let input ← Files.openInput canonical
  try
    let info ← fstat input
    unless info.regular do fail "expected a regular file"
    let output ← Files.openNew (s.path (place ++ name))
    let (size,digest) ← try
        digestOf input (info.size.toNat + 1) (Files.writeAll output)
      finally Process.close output
    unless size == info.size.toNat do fail "link input changed size while staging"
    return ({ s with
      digests := s.digests.push (name,digest)
      sources := s.sources.push { canonical, id := info.id, path := canonical, kind } }, digest)
  finally Process.close input

end Vastitas.Host.Build
