/-! Unix values shared by the public CLI, the compiler driver and the independent
audit. Paths are bytes until a specific format (for example JSON) requires text. -/
namespace Vastitas.Host

abbrev Path := ByteArray

def join (parent : Path) (leaf : String) : Path :=
  if parent.isEmpty then leaf.toUTF8
  else if parent[parent.size-1]? == some 47 then parent ++ leaf.toUTF8
  else parent.push 47 ++ leaf.toUTF8

def parent (path : Path) : Path := Id.run do
  let mut i := path.size
  while i > 0 && path[i-1]? != some 47 do i := i - 1
  if i == 0 then return ".".toUTF8
  while i > 1 && path[i-1]? == some 47 do i := i - 1
  return path.extract 0 i

/-- Match the diagnostic spelling of source paths, including default-ignorable
characters. Only the display copy undergoes UTF-8 replacement. -/
private def hidden (n : Nat) : Bool :=
  n < 32 || (127 ≤ n && n ≤ 160) ||
  [0xad, 0x034f, 0x061c, 0x1680, 0x205f, 0x3000, 0x3164, 0xfeff, 0xffa0].contains n ||
  [(0x115f,0x1160), (0x17b4,0x17b5), (0x180b,0x180f), (0x2000,0x200f),
   (0x2028,0x202f), (0x2060,0x206f), (0xfe00,0xfe0f), (0xfff0,0xfff8),
   (0x1bca0,0x1bca3), (0x1d173,0x1d17a), (0xe0000,0xe0fff)].any
     fun (a,b) => a ≤ n && n ≤ b

@[extern "vhost_lossy"] opaque lossy (b : @& ByteArray) : String

def shown (path : Path) : String := Id.run do
  let mut out := ""
  for c in (lossy path).toList do
    if hidden c.toNat then
      let hex := (String.ofList (Nat.toDigits 16 c.toNat)).toUpper
      out := out ++ "<U+" ++ String.ofList (List.replicate (4 - hex.length) '0') ++ hex ++ ">"
    else out := out.push c
  return out

structure FileId where
  device : UInt64
  inode : UInt64
  deriving BEq, Repr

structure Info where
  id : FileId
  size : UInt64
  mode : UInt32
  uid : UInt32
  links : UInt64
  deriving Repr

def Info.regular (i : Info) : Bool := i.mode &&& 0o170000 == 0o100000
def Info.directory (i : Info) : Bool := i.mode &&& 0o170000 == 0o040000
def Info.symlink (i : Info) : Bool := i.mode &&& 0o170000 == 0o120000

-- Let Lean generate the constructor ABI. The shim reads the native stat
-- fields on the build platform without guessing either structure's layout.
@[export vhost_info]
def info (device inode size : UInt64) (mode uid : UInt32) (links : UInt64) : Info :=
  ⟨⟨device, inode⟩, size, mode, uid, links⟩

@[extern "vhost_stat"] private opaque statImpl
    (path : @& ByteArray) (follow optional : Bool) : IO (Option Info)
@[extern "vhost_fstat"] opaque fstat (fd : UInt32) : IO Info
@[extern "vhost_realpath"] private opaque realpathImpl (p : @& ByteArray) : IO Path
@[extern "vhost_getenv"] opaque env (name : @& String) : BaseIO (Option Path)
@[extern "vhost_getcwd"] opaque cwd : IO Path
@[extern "vhost_user_temp"] private opaque userTemp : BaseIO (Option Path)
@[extern "vhost_mkdtemp"] private opaque mkdtemp (path : ByteArray) : IO Path
@[extern "vhost_unlink"] private opaque unlinkImpl (path : @& ByteArray) : IO Unit
@[extern "vhost_remove_tree"] private opaque removeTreeImpl (path : @& ByteArray) : IO Unit
@[extern "vhost_signal"] opaque interrupted : BaseIO UInt32
@[extern "vhost_install"] opaque installHandlers : IO Unit

def stat? (p : Path) (follow := true) : IO (Option Info) :=
  statImpl (p.push 0) follow true

def stat (p : Path) (follow := true) : IO Info := do
  let some v ← statImpl (p.push 0) follow false | throw (IO.userError "missing metadata")
  return v

def realpath (p : Path) : IO Path := realpathImpl (p.push 0)
def unlink (p : Path) : IO Unit := unlinkImpl (p.push 0)
def removeTree (p : Path) : IO Unit := removeTreeImpl (p.push 0)

def absolute (p : Path) : IO Path := do
  if p[0]? == some 47 then return p
  let here ← cwd
  return (if here == "/".toUTF8 then here else here.push 47) ++ p

def temporary : IO Path := do
  let tmp := (← env "TMPDIR").filter (fun path => !path.isEmpty)
  let base ← match tmp with
    | some path => absolute path
    | none => pure ((← userTemp).getD "/tmp".toUTF8)
  let name := s!"vastitas-{← IO.Process.getPID}-XXXXXX"
  mkdtemp ((join base name).push 0)

def interruptMessage := "E_INTERRUPTED: compilation interrupted"

def checkInterrupt : IO Unit := do
  if (← interrupted) != 0 then throw (IO.userError interruptMessage)

def fail {α : Type} (message : String) : IO α := throw (IO.userError message)

def context {α : Type} (op : IO α) (what : Unit → String) : IO α := do
  try op catch e =>
    -- A cancelled write already carries the command's leading diagnostic.
    if let .userError message := e then
      if message == interruptMessage then throw e
    fail s!"{what ()}: {e}"

end Vastitas.Host
