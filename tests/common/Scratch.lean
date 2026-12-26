import tests.Harness

/-! Scratch directories and the programs that tests run in them. -/
namespace Vastitas.Test

open System (FilePath)
export Harness (errorOf)

initialize serial : IO.Ref Nat ← IO.mkRef 0

/-- Run `use` in a new directory, which is then removed. Its name has a space. -/
def scratch (name : String) (use : FilePath → IO α) : IO α := do
  let n ← serial.modifyGet fun n => (n, n + 1)
  let base ← IO.FS.realPath ((← IO.getEnv "TMPDIR").getD "/tmp")
  let directory := base / s!"vastitas {name} {← IO.Process.getPID} {n}"
  IO.FS.createDir directory
  try use directory finally
    -- A test can take its own rights to a directory away.
    discard <| IO.Process.output { cmd := "chmod", args := #["-R", "u+rwx", directory.toString] }
    IO.FS.removeDirAll directory

/-- The directory of the sources, where Lake runs the tests. -/
def root : IO FilePath := IO.currentDir

/-- Write a file, and the directories above it. -/
def write (path : FilePath) (text : String) : IO Unit := do
  if let some directory := path.parent then IO.FS.createDirAll directory
  IO.FS.writeFile path text

/-- Run a command that must succeed, and return its standard output. -/
def succeed (cmd : String) (args : Array String) : IO String := do
  let output ← IO.Process.output { cmd, args }
  unless output.exitCode == 0 do throw <| IO.userError s!"{cmd} {args}: {output.stderr}"
  return output.stdout

def chmod (path : FilePath) (mode : String) : IO Unit := discard <| succeed "chmod" #[mode, path.toString]
def symlink (target link : FilePath) : IO Unit :=
  discard <| succeed "ln" #["-s", target.toString, link.toString]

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
