import cli.Platform
import tests.Harness

/-! Scratch directories and the programs that tests run in them. -/
namespace Vastitas.Test

open System (FilePath)
export Harness (errorOf)

initialize serial : IO.Ref Nat ← IO.mkRef 0

private def discardTree (directory : FilePath) : IO Unit := do
  if let .error _ ← (IO.FS.removeDirAll directory).toBaseIO then
    -- A test can take its own rights to a directory away. Lean cannot remove a
    -- file whose name is not UTF-8.
    for (cmd, options) in [("chmod", #["-R", "u+rwx"]), ("rm", #["-rf"])] do
      discard <| IO.Process.output { cmd, args := options.push directory.toString }
    if ← directory.pathExists then throw <| IO.userError s!"cannot remove {directory}"

/-- A directory of a test, which is removed when the test has ended. Its name
has a space. -/
structure Scratch where
  path : FilePath

def Scratch.empty (name : String) : IO Scratch := do
  let n ← serial.modifyGet fun n => (n, n + 1)
  -- macOS ends TMPDIR with a slash. A program prints the path with one slash.
  let base := (((← IO.getEnv "TMPDIR").getD "/tmp").dropEndWhile '/').toString
  let path := (base : FilePath) / s!"vastitas {name} {← IO.Process.getPID} {n}"
  IO.FS.createDir path
  Harness.atEnd do if ← path.pathExists then discardTree path
  return ⟨path⟩

/-- Run `use` in a new directory, which is then removed. -/
def scratch (name : String) (use : FilePath → IO α) : IO α := do
  let n ← serial.modifyGet fun n => (n, n + 1)
  let base ← IO.FS.realPath ((← IO.getEnv "TMPDIR").getD "/tmp")
  let directory := base / s!"vastitas {name} {← IO.Process.getPID} {n}"
  IO.FS.createDir directory
  try use directory finally discardTree directory

/-- The directory of the sources, where Lake runs the tests. -/
def root : IO FilePath := IO.currentDir

def copyFile (source target : FilePath) : IO Unit := do
  IO.FS.writeBinFile target (← IO.FS.readBinFile source)

/-- Write a file, and the directories above it. -/
def write (path : FilePath) (text : String) : IO Unit := do
  if let some directory := path.parent then IO.FS.createDirAll directory
  IO.FS.writeFile path text

/-- Whether the path leads to a regular file. -/
def _root_.System.FilePath.isFile (path : FilePath) : IO Bool := do
  match ← path.metadata.toBaseIO with
  | .ok found => return found.type == .file
  | .error _ => return false

/-- Write a file below the directory, and return its path. -/
def Scratch.write (s : Scratch) (name text : String) : IO FilePath := do
  Test.write (s.path / name) text
  return s.path / name

/-- The text of a file, whose name is relative to the sources. -/
def read (path : FilePath) : IO String := IO.FS.readFile path

/-- Run a command that must succeed, and return its standard output. -/
def succeed (cmd : String) (args : Array String) : IO String := do
  let output ← IO.Process.output { cmd, args }
  unless output.exitCode == 0 do throw <| IO.userError s!"{cmd} {args}: {output.stderr}"
  return output.stdout

def chmod (path : FilePath) (mode : String) : IO Unit := discard <| succeed "chmod" #[mode, path.toString]
def symlink (target link : FilePath) : IO Unit :=
  discard <| succeed "ln" #["-s", target.toString, link.toString]

def readLink (path : FilePath) : IO String :=
  return (← succeed "readlink" #[path.toString]).trimAscii.toString
def fifo (path : FilePath) : IO Unit := discard <| succeed "mkfifo" #[path.toString]

/-- Make a file of `size` zero bytes, which takes no space. -/
def emptyFile (path : FilePath) (size : Nat) : IO Unit :=
  discard <| succeed "dd" #["if=/dev/null", s!"of={path}", "bs=1", s!"seek={size}"]

/-- The identity and the mode of a file, or of a symbolic link itself. -/
def fileInfo (path : FilePath) (follow := true) : IO Host.Info := Host.stat path.toString.toUTF8 follow
def mode (path : FilePath) : IO UInt32 := return (← fileInfo path).mode

/-- Install an executable script. A copying child writes it, so that this
process never holds a writable descriptor of the file. A child that starts
meanwhile could keep the descriptor open while the file runs (`ETXTBSY`). -/
def executable (path : FilePath) (script : String) : IO Unit := do
  let source := path.withExtension "source"
  write source script
  if ← path.pathExists then IO.FS.removeFile path
  discard <| succeed "cp" #[source.toString, path.toString]
  chmod path "755"
  IO.FS.removeFile source

/-- The result of an action and the milliseconds that it took. -/
def timed (action : IO α) : IO (α × Nat) := do
  let start ← IO.monoMsNow
  let result ← action
  return (result, (← IO.monoMsNow) - start)

end Vastitas.Test
