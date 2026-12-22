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

/-- The bytes after the last separator, none for a path that ends in one. -/
def leaf (path : Path) : Path := Id.run do
  let mut i := path.size
  while i > 0 && path[i-1]? != some 47 do i := i - 1
  return path.extract i path.size

/-- The last name of a path. Separators and `.` after it name the same file. -/
def fileName (path : Path) : Path := Id.run do
  let mut stop := path.size
  while path[stop-1]? == some 47 ||
      (path[stop-1]? == some 46 && (stop == 1 || path[stop-2]? == some 47)) do
    if stop == 0 then break
    stop := stop - 1
  return leaf (path.extract 0 stop)

/-- Match the diagnostic spelling of source paths, including default-ignorable
characters. Only the display copy undergoes UTF-8 replacement. -/
def hidden (n : Nat) : Bool :=
  n < 32 || (127 ≤ n && n ≤ 160) ||
  [0xad, 0x034f, 0x061c, 0x1680, 0x205f, 0x3000, 0x3164, 0xfeff, 0xffa0].contains n ||
  [(0x115f,0x1160), (0x17b4,0x17b5), (0x180b,0x180f), (0x2000,0x200f),
   (0x2028,0x202f), (0x2060,0x206f), (0xfe00,0xfe0f), (0xfff0,0xfff8),
   (0x1bca0,0x1bca3), (0x1d173,0x1d17a), (0xe0000,0xe0fff)].any
     fun (a,b) => a ≤ n && n ≤ b

def codePoint (c : Char) : String :=
  let hex := (String.ofList (Nat.toDigits 16 c.toNat)).toUpper
  "U+" ++ String.ofList (List.replicate (4 - hex.length) '0') ++ hex

-- After a failed decode, consume one maximal subpart of ill-formed
-- UTF-8. A truncated valid prefix gets one replacement. An overlong
-- encoding, surrogate or out-of-range scalar cannot share that prefix.
private def invalidWidth (b : ByteArray) (i : Nat) : Nat := Id.run do
  let lead := b[i]!
  if lead < 0xe0 || lead > 0xf4 then return 1
  let some second := b[i+1]? | return 1
  if second < 0x80 || second > 0xbf ||
      (lead == 0xe0 && second < 0xa0) || (lead == 0xed && second ≥ 0xa0) ||
      (lead == 0xf0 && second < 0x90) || (lead == 0xf4 && second ≥ 0x90) then return 1
  if lead ≥ 0xf0 && b[i+2]?.any (fun c => 0x80 ≤ c && c ≤ 0xbf) then return 3
  return 2

def lossy (b : ByteArray) : String := Id.run do
  if let some text := String.fromUTF8? b then return text
  let mut i := 0
  let mut out := ""
  while i < b.size do
    match b.utf8DecodeChar? i with
    | some c => out := out.push c; i := i + c.utf8Size
    | none => out := out.push '�'; i := i + invalidWidth b i
  return out

/-- The text of a file, or why it is not UTF-8. -/
def decode (b : ByteArray) : Except String String := do
  if let some text := String.fromUTF8? b then return text
  let mut i := 0
  while (b.utf8DecodeChar? i).isSome do i := i + (b.utf8DecodeChar? i).get!.utf8Size
  let width := invalidWidth b i
  let lead := b[i]!
  let expected := if lead < 0xc2 || lead > 0xf4 then 1
    else if lead < 0xe0 then 2 else if lead < 0xf0 then 3 else 4
  if i + width == b.size && width < expected then
    throw s!"incomplete utf-8 byte sequence from index {i}"
  throw s!"invalid utf-8 sequence of {width} bytes from index {i}"

def shownText (text : String) : String := Id.run do
  let mut out := ""
  for c in text do
    if hidden c.toNat then
      out := out ++ "<" ++ codePoint c ++ ">"
    else out := out.push c
  return out

def shown (path : Path) : String := shownText (lossy path)

structure FileId where
  device : UInt64
  inode : UInt64
  deriving BEq, Repr, Inhabited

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
@[extern "vhost_find"] private opaque findImpl (path : @& ByteArray) : IO (Option Info)
@[extern "vhost_entries"] private opaque entriesImpl (path : @& ByteArray) : IO (Array Path)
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

/-- What a path resolves to. A path through a regular file resolves to
nothing. -/
def find? (p : Path) : IO (Option Info) := findImpl (p.push 0)

/-- The names in a directory as the disk spells them. -/
def entries (p : Path) : IO (Array Path) := entriesImpl (p.push 0)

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
