import tests.common.Command

/-! A program that runs beside its test. Python starts it and writes its number,
its wait status and both of its streams to files. No module of the compiler
takes part, so a program that the tested compiler leaves behind stays visible. -/
namespace Vastitas.Test

open System (FilePath)

private def launcher := "import os, subprocess, sys
directory = sys.argv[1]
def note(name, value):
    with open(os.path.join(directory, name + '.part'), 'w') as file:
        file.write(str(value))
    os.rename(os.path.join(directory, name + '.part'), os.path.join(directory, name))
with open(os.path.join(directory, 'out'), 'wb') as out, open(os.path.join(directory, 'err'), 'wb') as err:
    child = subprocess.Popen(sys.argv[2:], stdin=subprocess.DEVNULL, stdout=out, stderr=err)
note('pid', child.pid)
status = child.wait()
note('status', -status if status < 0 else status << 8)
"

/-- A started program whose number is not known yet. -/
private structure Pending where
  program : String
  directory : FilePath
  launcher : IO.Process.Child { stdin := .null }

structure Child where
  pid : Nat
  directory : FilePath
  launcher : IO.Process.Child { stdin := .null }

/-- Wait at most `limit` milliseconds for the condition. -/
def eventually (limit : Nat) (condition : IO Bool) : IO Bool := do
  let deadline := (← IO.monoMsNow) + limit
  while (← IO.monoMsNow) < deadline do
    if ← condition then return true
    IO.sleep 10
  condition

private def Command.launch (c : Command) : IO Pending := do
  let directory := (← Scratch.empty "child").path
  let arguments ← c.arguments.mapM fun argument => utf8 argument
  let launcher ← IO.Process.spawn {
    cmd := "python3", args := #["-c", launcher, directory.toString, c.program] ++ arguments
    stdin := .null, cwd := c.directory
    env := c.updates.map fun update => match update.splitOnce? "=" with
      | some (name, value) => (name, some value)
      | none => (update, none) }
  return ⟨toString c.program, directory, launcher⟩

private def Pending.child (p : Pending) : IO Child := do
  unless ← eventually 30000 (p.directory / "pid").pathExists do
    throw <| IO.userError s!"{p.program} did not start"
  return ⟨← (← IO.FS.readFile (p.directory / "pid")).toNat?.must, p.directory, p.launcher⟩

/-- Start the programs together: none waits for the start of another. Their
arguments must be UTF-8. -/
def startAll (commands : Array Command) : IO (Array Child) := do
  (← commands.mapM (·.launch)).mapM (·.child)

/-- Start the program. Its arguments must be UTF-8. -/
def Command.start (c : Command) : IO Child := do (← c.launch).child

/-- Send a signal, by its name without `SIG`. -/
def sendSignal (pid : Nat) (name : String) : IO Unit :=
  discard <| succeed "kill" #["-s", name, toString pid]

namespace Child

def ended (c : Child) : IO Bool := (c.directory / "status").pathExists

/-- What the program did. It must have ended. -/
def output (c : Child) : IO Output := do
  let status ← (← IO.FS.readFile (c.directory / "status")).toNat?.must
  discard c.launcher.wait
  return ⟨status.toUInt32, ← IO.FS.readBinFile (c.directory / "out"), ← IO.FS.readBinFile (c.directory / "err")⟩

/-- What the program did, which must end within `limit` milliseconds. -/
def finish (c : Child) (limit : Nat) (message : String) : IO Output := do
  unless ← eventually limit c.ended do
    sendSignal c.pid "KILL"
    discard c.launcher.wait
    throw <| IO.userError message
  c.output

end Child

/-- The state of a process as `ps` shows it: empty for none, `Z` for one that
only waits for its parent. -/
def processState (pid : Nat) : IO String := do
  let output ← ((Command.new "ps").args #["-o", "stat=", "-p", toString pid]).output
  return output.out.trimmed

end Vastitas.Test
