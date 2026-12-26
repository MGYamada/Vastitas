import cli.Process
import tests.common.Scratch

/-! What a test changes in the host modules for its own thread. Only the test
program contains the C code of these functions (`VASTITAS_TEST_PROBES`). -/
namespace Vastitas.Test

open Vastitas.Host
open System (FilePath)

@[extern "vhost_test_home"] private opaque setHome (path : @& Option Path) : BaseIO Unit
@[extern "vhost_test_variable"] private opaque setVariable (name : @& String) (value : @& Option Path) :
  BaseIO Unit
@[extern "vhost_test_interrupt"] private opaque setInterrupt (set : Bool) (delayMs : UInt32) : BaseIO Unit
@[extern "vhost_test_deny_listing"] private opaque denyListing (deny : Bool) : BaseIO Unit
@[extern "vhost_test_observations"] private opaque counts : BaseIO UInt64

def bytes (path : FilePath) : Path := path.toString.toUTF8

/-- Run with another account home, and then with the one `after`. The empty path
stands for a user without an account entry. -/
def withHome (home : FilePath) (use : IO α) (after : Option FilePath := none) : IO α := do
  setHome (some (bytes home))
  try use finally setHome (after.map bytes)

/-- Run with other values of environment variables. -/
def withVariables (values : List (String × FilePath)) (use : IO α) : IO α := do
  for (name,value) in values do setVariable name (some (bytes value))
  try use finally for (name,_) in values do setVariable name none

/-- Run with a signal that reaches the compiler after `delayMs`. -/
def interruptedIn (delayMs : UInt32) (use : IO α) : IO α := do
  setInterrupt true delayMs
  try use finally setInterrupt false 0

/-- Run on a system that refuses to list a process group. -/
def withoutListing (use : IO α) : IO α := do
  denyListing true
  try use finally denyListing false

/-- The group listings and the signals that this thread asked for. -/
def observations : IO (Nat × Nat) := do
  let both := (← counts).toNat
  return (both >>> 32, both % 2 ^ 32)

/-- A private directory that is also the account home, so that no test waits for
a real proof worker. -/
def workspace (use : FilePath → IO α) : IO α :=
  scratch "test" fun directory => withHome directory (use directory)

/-- Whether the process is gone or a zombie, within a few seconds. -/
def ended (pid : Nat) : IO Bool := do
  for _ in [0:250] do
    let state ← IO.Process.output { cmd := "ps", args := #["-o", "stat=", "-p", toString pid] }
    let state := state.stdout.trimAscii.toString
    if state.isEmpty || state.startsWith "Z" then return true
    IO.sleep 20
  return false

/-- The process number that a worker writes to a file. -/
def pidIn (path : FilePath) : IO Nat := do
  for _ in [0:250] do
    if let .ok text ← (IO.FS.readFile path).toBaseIO then
      if let some pid := text.trimAscii.toString.toNat? then return pid
    IO.sleep 20
  throw <| IO.userError s!"no process number in {path}"

end Vastitas.Test
