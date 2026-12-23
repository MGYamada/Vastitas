import cli.Files
import cli.Json

/-! Measured proof workers of the verification modes. One worker of an
account runs at a time, under the slot that `scripts/proof_worker.py` shares.
Each leads its own session, writes to files and has a wall-time limit. No
member of its process group outlives it. -/
namespace Vastitas.Host.Verification

/-- What the workers of one verification share: the private directory in
which they run, the pinned toolchain and the directories of Lean modules. -/
structure Session where
  work : Path
  toolchain : Path
  modules : Array Path

/-- Wall milliseconds of each worker but the Official replay. -/
def workerLimit := 120000
/-- `leanchecker` replays the whole export in the reference kernel. On the
Linux runners of CI it took more than 120 seconds for the closure Monad
(#1073). -/
def officialLimit := 240000

/-- The changes to the inherited environment. The list of modules replaces
any inherited one, and one thread runs each worker. -/
def Session.environment (s : Session) : Except String (Array ByteArray) := do
  if s.modules.any (·.data.contains 58) then
    throw "a Lean module path contains the path-list separator"
  let list := s.modules.foldl (init := (none : Option Path)) fun
    | none, p => some p
    | some list, p => some (list.push 58 ++ p)
  return #["LEAN_SYSROOT=".toUTF8 ++ s.toolchain, "LEAN_NUM_THREADS=1".toUTF8,
    "LEAN_PATH=".toUTF8 ++ list.getD .empty]

/-- The record of one worker. Its logs stay in the private directory. -/
structure Phase where
  name : String
  /-- The exit status, or the negated number of the signal that ended it. -/
  exitCode : Int
  timedOut : Bool
  wallNanos : Nat
  userMicros : Nat
  systemMicros : Nat
  peakRss : Nat

def Phase.passed (p : Phase) : Bool := p.exitCode == 0

/-- `n` units of 10^-places seconds as a decimal number. -/
def seconds (n places : Nat) : Json :=
  let fraction := toString (n % 10 ^ places)
  .number (s!"{n / 10 ^ places}." ++ String.ofList (List.replicate (places - fraction.length) '0') ++
    fraction)

def integer (n : Int) : Json := if n < 0 then .number (toString n) else .nat n.toNat

def Phase.record (p : Phase) : Json := .obj #[
  ("phase", .str p.name),
  ("exit_code", integer p.exitCode),
  ("timed_out", .bool p.timedOut),
  ("wall_seconds", seconds p.wallNanos 9),
  ("user_seconds", seconds p.userMicros 6),
  ("system_seconds", seconds p.systemMicros 6),
  ("peak_rss_bytes", .nat p.peakRss),
  ("peak_rss_scope", .str "wait4 maximum resident set; not summed concurrent process memory"),
  ("status", .str (if p.passed then "passed" else "failed"))]

/-- The exit status or negated signal of a finished process. -/
def exitCode (status : UInt32) : Int :=
  if status &&& 127 == 0 then ((status >>> 8) &&& 255).toNat else -((status &&& 127).toNat : Int)

/-- Whether the limit passed before the leader ended. It stays unreaped. -/
private def await (pid : UInt32) (deadline : Nat) : IO Bool := do
  repeat
    if ← context (Process.exited pid) fun _ => "cannot wait for a proof worker" then return false
    checkInterrupt
    if (← IO.monoMsNow) ≥ deadline then return true
    IO.sleep 20
  return true

/-- Kill and reap the worker after its end, its limit or a signal. The
unreaped leader reserves the number of the group, so the signal reaches only
this worker, or the processes that a finished leader left in its group. -/
private def finish (pid : UInt32) (deadline : Nat) : IO (Process.Usage × Bool) := do
  let ended ← (await pid deadline).toBaseIO
  Process.signal pid 9
  let used ← (context (Process.waitUsage pid) fun _ => "cannot reap a proof worker").toBaseIO
  let timedOut ← match ended with
    | .ok b => pure b
    | .error e => throw e
  match used with
  | .ok used => return (used,timedOut)
  | .error e => throw e

private def proofSlot : IO UInt32 := do
  try Files.lock catch e =>
    if toString e == interruptMessage || toString e == Files.invalidLock then throw e
    fail s!"cannot start a proof worker: {e}"

/-- Run one worker to its end. Its standard output goes to `output`, or else
to `NAME.stdout` in the private directory, and its diagnostics to
`NAME.stderr`. Closing the slot here leaves it to a worker that still runs. -/
def Session.measure (s : Session) (name : String) (argv : Array ByteArray)
    (limitMs := workerLimit) (output : Option Path := none) (updates : Array ByteArray := #[]) :
    IO Phase := do
  let env ← IO.ofExcept s.environment
  let create := fun (p : Path) (what : String) =>
    context (Files.create p) fun _ => s!"cannot create the {name} {what}"
  checkInterrupt
  let slot ← proofSlot
  try
    let out ← create (output.getD (join s.work s!"{name}.stdout")) "output"
    let (started,pid) ← try
        let err ← create (join s.work s!"{name}.stderr") "diagnostics"
        try
          -- No worker starts after a signal, including one while waiting.
          checkInterrupt
          let started ← IO.monoNanosNow
          let pid ← context (Process.worker (argv.map (·.push 0)) ((env ++ updates).map (·.push 0))
            (s.work.push 0) out err slot) fun _ => s!"cannot start {name}"
          pure (started,pid)
        finally Process.close err
      finally Process.close out
    let (used,timedOut) ← finish pid (started / 1000000 + limitMs)
    return {
      name, timedOut, exitCode := exitCode used.status, wallNanos := (← IO.monoNanosNow) - started
      userMicros := used.userMicros.toNat, systemMicros := used.systemMicros.toNat
      peakRss := used.peakRss.toNat }
  finally Process.close slot

def reasonChars := 1200

private def head (p : Path) : IO String := do
  return lossy (← context (Files.readHead p (4 * reasonChars)) fun _ =>
    "cannot read worker diagnostics")

/-- Run one worker that must succeed, and return its standard output unless
that goes to a file. A failure names the phase and quotes its logs. -/
def Session.phase (s : Session) (name : String) (argv : Array ByteArray)
    (limitMs := workerLimit) (output : Option Path := none) (updates : Array ByteArray := #[]) :
    IO (Phase × ByteArray) := do
  let result ← s.measure name argv limitMs output updates
  let stdout := join s.work s!"{name}.stdout"
  if !result.passed then
    let mut logs ← head (join s.work s!"{name}.stderr")
    if output.isNone then logs := logs ++ (← head stdout)
    logs := (logs.take reasonChars).toString.trimAscii.toString
    let reason := if result.timedOut then "wall-time limit exceeded"
      else if logs.isEmpty then s!"exit {result.exitCode}" else logs
    fail s!"{name} failed: {reason}"
  if output.isSome then return (result,.empty)
  let text ← context (do
    let size := (← stat stdout).size.toNat
    Files.readHead stdout size) fun _ => s!"cannot read the {name} output"
  unless text.validateUTF8 do fail s!"{name} output is not UTF-8"
  return (result,text)

end Vastitas.Host.Verification
