import cli.Process

/-! File policy shared by the compiler, linker and audit. The parser owns
source text and labels. Only the original Unix paths and the identities of
the descriptors actually read are used to protect those inputs. -/
namespace Vastitas.Host.Files

structure Staging where
  path : Path
  fd : UInt32

@[export vhost_staging] def staging (path : Path) (fd : UInt32) : Staging := ⟨path,fd⟩

@[extern "vhost_open_read"] private opaque openRead (p : @& Path) : IO UInt32
@[extern "vhost_create_new"] private opaque createNew (p : @& Path) : IO UInt32
@[extern "vhost_create"] private opaque createImpl (p : @& Path) : IO UInt32
@[extern "vhost_open_update"] private opaque openUpdate (p : @& Path) : IO UInt32
@[extern "vhost_truncate"] opaque truncate (fd : UInt32) (size : UInt64) : IO Unit
@[extern "vhost_link"] private opaque linkImpl (src dst : @& Path) : IO Unit
@[extern "vhost_mkdir"] private opaque mkdir (p : @& Path) : IO Unit
@[extern "vhost_account_home"] opaque accountHome : IO Path
@[extern "vhost_open_lock_dir"] private opaque openLockDir (p : @& Path) : IO UInt32
@[extern "vhost_open_lock"] private opaque openLock (dir : UInt32) (p : @& Path) : IO UInt32
@[extern "vhost_getuid"] private opaque uid : BaseIO UInt32
@[extern "vhost_try_lock"] private opaque tryLock (fd : UInt32) : IO Bool
@[extern "vhost_write"] private opaque write (fd : UInt32) (b : @& ByteArray) (i : USize) : IO USize
@[extern "vhost_write_memory"] private opaque writeRaw (fd : UInt32) (data size start : USize) : IO USize
@[extern "vhost_stage"] private opaque createStage (p : @& Path) : IO Staging
@[extern "vhost_chmod"] private opaque chmod (fd mode : UInt32) : IO Unit
@[extern "vhost_sync"] private opaque sync (fd : UInt32) : IO Unit
@[extern "vhost_rename"] private opaque rename (src dst : @& Path) : IO Unit

/-- Write all bytes. A signal stops the write unless `cancel` is false. -/
def writeAll (fd : UInt32) (data : ByteArray) (cancel := true) : IO Unit := do
  let mut i := 0
  while i < data.size.toUSize do
    if cancel then checkInterrupt
    i ← write fd data i

/-- Write the bytes at an address that the caller keeps valid. -/
def writeMemory (fd : UInt32) (data size : USize) : IO Unit := do
  let mut i := 0
  while i < size do
    checkInterrupt
    i ← writeRaw fd data size i

/-- Create a file for writing. An existing path is an error. -/
def openNew (p : Path) : IO UInt32 := createNew (p.push 0)

def writeNew (p : Path) (data : ByteArray) : IO Unit := do
  let fd ← openNew p
  try writeAll fd data finally Process.close fd

/-- Open for reading without waiting for the writer of a pipe. -/
def openInput (p : Path) : IO UInt32 := openRead (p.push 0)

/-- Open for writing, and empty an existing file. -/
def create (p : Path) : IO UInt32 := createImpl (p.push 0)

/-- Open an existing file for reading and for writing in place. -/
def openInPlace (p : Path) : IO UInt32 := openUpdate (p.push 0)

/-- Create a directory that only this user can enter. -/
def makeDirectory (p : Path) : IO Unit := mkdir (p.push 0)

/-- Give a file a second, new name. -/
def link (p new : Path) : IO Unit := linkImpl (p.push 0) (new.push 0)

/-- Read `count` bytes, or fewer only at the end of the file. The result has
room for `capacity` bytes, if the caller knows the size. -/
def readUpTo (fd : UInt32) (count : Nat) (capacity := 0) : IO ByteArray := do
  let mut data := ByteArray.emptyWithCapacity capacity
  while data.size < count do
    checkInterrupt
    let some chunk ← Process.read fd (min 65536 (count - data.size)).toUSize | continue
    if chunk.isEmpty then break
    if capacity == 0 && data.isEmpty then data := chunk
    else data := chunk.copySlice 0 data data.size chunk.size false
  return data

/-- The first `count` bytes of a file. -/
def readHead (p : Path) (count : Nat) (capacity := 0) : IO ByteArray := do
  let fd ← openInput p
  try readUpTo fd count capacity finally Process.close fd

/-- Write the parts of a text to a new file. Never reopen an existing path in
the compiler's private directory. -/
def handoff (p : Path) (parts : Array ByteArray) : IO Unit := do
  let fd ← openNew p
  try
    for part in parts do writeAll fd part
    unless (← fstat fd).size.toNat == parts.foldl (· + ·.size) 0 do fail "incomplete handoff"
  finally Process.close fd

def maxFiles := 8192
def maxFileBytes := 16 * 1024 * 1024
def maxInputBytes := 64 * 1024 * 1024

def remaining (used : Nat) := min maxFileBytes (maxInputBytes - used)

/-- Sources and revision receipts have distinct budgets and diagnostics.
Both check the opened descriptor before reading, including when given a FIFO. -/
inductive Input where
  | source (count used : Nat)
  | revision (requestSpace : Nat)

def readBounded (path canonical : Path) (kind : Input) : IO (ByteArray × FileId) := do
  checkInterrupt
  let limit ← match kind with
    | .source count used => do
      if count ≥ maxFiles then fail s!"E_LIMIT: compilation inputs exceed {maxFiles} files"
      pure (remaining used)
    | .revision space => pure (min maxFileBytes space)
  let reading := fun _ : Unit => match kind with
    | .source .. => s!"E_INPUT: cannot read {shown path}"
    | .revision .. => "E_INPUT: cannot read function revision"
  let fd ← context (openRead (canonical.push 0)) fun _ => match kind with
    | .source .. => reading ()
    | .revision .. => s!"E_INPUT: cannot open function revision {shown path}"
  try
    let itemInfo ← context (fstat fd) fun _ => match kind with
      | .source .. => s!"E_INPUT: cannot inspect {shown path}"
      | .revision .. => "E_INPUT: cannot inspect function revision"
    unless itemInfo.regular do
      match kind with
      | .source .. => fail s!"E_INPUT: input must be a regular file: {shown path}"
      | .revision .. => fail "E_INPUT: function revision must be a regular file"
    let tooLarge := fun _ : Unit => match kind with
      | .source .. => s!"E_LIMIT: input {shown path} exceeds the 16 MiB file or 64 MiB compilation input budget"
      | .revision .. => "E_LIMIT: function revision exceeds receipt or request limit"
    if itemInfo.size.toNat > limit then fail (tooLarge ())
    let mut data := ByteArray.emptyWithCapacity itemInfo.size.toNat
    repeat
      checkInterrupt
      -- fstat is only a preflight. Refuse growth, reading at most one
      -- byte beyond the available budget, including when it is zero.
      let n := min 65536 (limit + 1 - data.size)
      let some chunk ← context (Process.read fd n.toUSize) reading | continue
      if chunk.isEmpty then break
      if data.size + chunk.size > limit then fail (tooLarge ())
      data := chunk.copySlice 0 data data.size chunk.size false
    return (data, itemInfo.id)
  finally Process.close fd

structure Identity where
  canonical : Path
  id : FileId

structure Protected extends Identity where
  path : Path
  kind : String

def aliases (a b : Identity) : Bool := a.id == b.id || a.canonical == b.canonical

def inspect (output : Path) : IO (Option Identity) := do
  context (do
    let some itemInfo ← stat? output | return none
    return some ⟨← realpath output,itemInfo.id⟩)
    fun _ => s!"E_OUTPUT: cannot inspect {shown output}"

def protect (output : Identity) (inputs : Array Protected) : IO Unit := do
  for input in inputs do
    if aliases output input.toIdentity then
      fail s!"E_OUTPUT: output would overwrite {input.kind} {shown input.path}"

def checkOutput (output : Path) (inputs : Array Protected) : IO Unit := do
  if let some id ← inspect output then protect id inputs

def namesFile (path : Path) : Bool :=
  let name := leaf path
  !name.isEmpty && name != ".".toUTF8 && name != "..".toUTF8

/-- A symlink must point at a regular file. Install beside its final target
and replace that target, preserving the link. Do not normalize a trailing /. -/
private def target (p : Path) : IO Path := do
  unless namesFile p do fail "E_OUTPUT: output must name a file"
  let dir := parent p
  let itemInfo ← context (stat dir) fun _ => s!"E_OUTPUT: cannot inspect parent {shown dir}"
  unless itemInfo.directory do fail s!"E_OUTPUT: parent is not a directory: {shown dir}"
  let some item ← context (stat? p false) (fun _ => s!"E_OUTPUT: cannot inspect {shown p}")
    | return p
  if item.regular then return p
  if item.symlink then
    if let .ok dest ← (stat p).toBaseIO then
      if dest.regular then
        return ← context (realpath p) fun _ => s!"E_OUTPUT: cannot resolve symlink {shown p}"
  fail s!"E_OUTPUT: output must name a regular file: {shown p}"

private def stage (dir : Path) : IO Staging := do
  createStage ((join dir s!".vastitas-{← IO.Process.getPID}-XXXXXX.tmp").push 0)

/-- Check the actual destination directory before starting the backend. -/
def probe (output : Path) : IO Unit := do
  let dir := parent (← target output)
  let tmp ← context (stage dir) fun _ => s!"E_OUTPUT: cannot write to output directory {shown dir}"
  Process.close tmp.fd
  context (unlink tmp.path) fun _ => s!"E_OUTPUT: cannot remove probe {shown tmp.path}"

private def copy (binary : Path) (dest : UInt32) : IO FileId := do
  let src ← openRead (binary.push 0)
  try
    let itemInfo ← fstat src
    unless itemInfo.regular do fail "linker output must be a regular file"
    repeat
      checkInterrupt
      let some bytes ← Process.read src 65536 | continue
      if bytes.isEmpty then break
      writeAll dest bytes
    chmod dest (itemInfo.mode &&& 0o7777)
    sync dest
    return (← fstat dest).id
  finally Process.close src

def install (binary output : Path) (inputs : Array Protected) : IO Unit := do
  let dest ← target output
  checkOutput output inputs
  let tmp ← context (stage (parent dest)) fun _ => s!"E_OUTPUT: cannot stage {shown output}"
  try
    -- Linux exec can observe ETXTBSY if any writable fd survives rename.
    let staged ← try copy binary tmp.fd finally Process.close tmp.fd
    checkInterrupt
    if (← target output) != dest then fail "the output symlink changed during the build"
    checkOutput dest inputs
    let final ← stat tmp.path false
    unless final.regular && final.id == staged && final.links == 1 do
      fail "the staging file changed during the build"
    checkInterrupt
    rename (tmp.path.push 0) (dest.push 0)
  catch e =>
    discard <| (unlink tmp.path).toBaseIO
    checkInterrupt
    fail s!"E_OUTPUT: cannot install {shown output}: {e}"

/-- What the lock needs, for a home that is read-only or shared. There is no
other location: a second one would allow two proof workers at a time. -/
def slotAdvice := "proof workers need a private writable .vastitas directory in the account home; " ++
  "HOME and TMPDIR do not move it"

-- Keep this location in sync with scripts/proof_worker.py. Open relative
-- to the checked directory descriptor, even if its name changes.
private def slotFile (directory : Path) : IO UInt32 := do
  let dir ← openLockDir (directory.push 0)
  try
    let info ← fstat dir
    unless info.directory && info.uid == (← uid) && info.mode &&& 0o777 == 0o700 do
      fail "invalid compiler-proof worker directory"
    openLock dir ("proof-slot.lock".toUTF8.push 0)
  finally Process.close dir

def invalidLock := "invalid compiler-proof worker lock"

/-- Hold the descriptor, never issue LOCK_UN. A proof worker inherits a
duplicate so an interrupted parent cannot release a live worker's slot. -/
def lock : IO UInt32 := do
  let home ← try accountHome catch e =>
    checkInterrupt
    fail s!"cannot find the account home of the compiler-proof worker lock: {e}; {slotAdvice}"
  let directory := join home ".vastitas"
  let fd ← try slotFile directory catch e =>
    checkInterrupt
    fail s!"cannot open the compiler-proof worker lock {shown (join directory "proof-slot.lock")}: {e}; {slotAdvice}"
  try
    let itemInfo ← context (fstat fd) fun _ => "cannot inspect the compiler-proof worker lock"
    unless itemInfo.regular && itemInfo.uid == (← uid) && itemInfo.links == 1 &&
        itemInfo.mode &&& 0o077 == 0 do
      fail invalidLock
    repeat
      checkInterrupt
      if ← context (tryLock fd) (fun _ => "cannot lock the compiler-proof worker lock") then break
      IO.sleep 20
    return fd
  catch e =>
    Process.close fd
    throw e

end Vastitas.Host.Files
