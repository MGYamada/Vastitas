import cli.Platform

/-! All ordinary tool invocations, including kernel requests, the linker and
the optional audit. The proof workers also use the group ownership check.
Only shutdown and an identity probe have a deadline. A slow live compiler is
not an error. -/
namespace Vastitas.Host.Process

def tailLimit := 1024 * 1024
def kernelLimit := 256 * 1024 * 1024
def toolLimit := 64 * 1024

private def smallReply := 512 * 1024
private def mediumReply := 8 * 1024 * 1024

inductive Retention where
  | complete (limit : Nat)
  | tail (limit : Nat)

structure Sink where
  data : ByteArray := .empty
  received : Nat := 0
  deriving Inhabited

def Sink.add (s : Sink) (how : Retention) (b : ByteArray) : Option Sink := Id.run do
  let n := s.received + b.size
  if let .complete limit := how then
    if n > limit then return none
  -- Grow small responses on demand. At each threshold reserve the next
  -- capacity once. Only initialize the bytes received, and never double
  -- a full-size kernel response just to accommodate the last block.
  let start := s.data.size
  let data := match how with
    | .complete limit =>
      if start ≤ mediumReply && n > mediumReply then
        s.data.copySlice 0 (.emptyWithCapacity limit) 0 start
      else if start ≤ smallReply && n > smallReply then
        s.data.copySlice 0 (.emptyWithCapacity (min limit mediumReply)) 0 start
      else s.data
    | .tail _ => s.data
  let data := b.copySlice 0 data start b.size false
  if let .tail limit := how then
    if data.size > 2 * limit then return some ⟨data.extract (data.size - limit) data.size, n⟩
  return some ⟨data,n⟩

def Sink.finish (s : Sink) (how : Retention) : ByteArray := Id.run do
  let .tail limit := how | return s.data
  if s.received ≤ limit then return s.data
  let trailer := s.data.extract (s.data.size - limit) s.data.size
  return s!"[{s.received - limit} earlier bytes omitted]\n".toUTF8 ++ trailer

structure Child where
  pid : UInt32
  stdin : UInt32
  stdout : UInt32
  stderr : UInt32

@[export vhost_child] def child (pid input out err : UInt32) : Child :=
  ⟨pid,input,out,err⟩

-- The borrowed request lives throughout a synchronous invocation. A file
-- descriptor of zero denotes a closed pipe. The CLI reserves fds 0..2.
structure Input where
  address : USize
  size : USize

@[extern "vhost_holds"] private opaque holds (address size : USize) (b : @& ByteArray) : Bool
/-- Whether the input has the bytes `b`. -/
def Input.holds (input : Input) (b : ByteArray) : Bool := Process.holds input.address input.size b

/-- What a reaped child used: its wait status, CPU microseconds and the bytes
of its largest resident set. -/
structure Usage where
  status : UInt32
  userMicros : UInt64
  systemMicros : UInt64
  peakRss : UInt64

@[export vhost_usage] def usage (status : UInt32) (user system rss : UInt64) : Usage :=
  ⟨status,user,system,rss⟩

/-- Start a proof worker that reads nothing and writes to two files. It leads
its own session and inherits the open slot. The strings end in NUL. -/
@[extern "vhost_worker"] opaque worker (argv updates : @& Array ByteArray)
    (dir : @& ByteArray) (out err slot : UInt32) : IO UInt32
@[extern "vhost_reap"] opaque waitUsage (pid : UInt32) : IO Usage
@[extern "vhost_spawn"] private opaque spawnImpl
    (argv updates : @& Array ByteArray) (cwd : @& ByteArray) (pipe : Bool) : IO Child
@[extern "vhost_ready"] private opaque ready (input out err timeoutMs : UInt32) : IO Unit
@[extern "vhost_read"] opaque read (fd : UInt32) (count : USize) : IO (Option ByteArray)
@[extern "vhost_write_request"] private opaque writeRequest
    (fd : UInt32) (ptr size start : USize) : IO USize
@[extern "vhost_close"] opaque close (fd : UInt32) : BaseIO Unit
@[extern "vhost_poll"] opaque exited (pid : UInt32) : IO Bool
@[extern "vhost_others"] private opaque others (pid : UInt32) : IO Bool
@[extern "vhost_kill"] private opaque send (pid signal : UInt32) : BaseIO Unit
@[extern "vhost_wait"] private opaque wait (pid : UInt32) : IO (Option UInt32)

/-- Stream a borrowed input to a newly opened regular file. -/
def writeFile (fd : UInt32) (b : Input) : IO Unit := do
  let mut offset := 0
  while offset < b.size do
    checkInterrupt
    offset ← writeRequest fd b.address b.size offset

-- WNOWAIT keeps the group number reserved even after the leader exits.
-- ECHILD means a signal could hit a different process, so never send one.
def maySignal (poll members : IO Bool) : BaseIO Bool := do
  let .ok done ← poll.toBaseIO | return false
  if !done then return true
  let .ok found ← members.toBaseIO | return true
  return found

def signal (pid sig : UInt32) : BaseIO Unit := do
  if ← maySignal (exited pid) (others pid) then send pid sig

def status (code : UInt32) : String :=
  if code &&& 127 == 0 then s!"exit status: {code >>> 8}" else s!"signal: {code &&& 127}"

structure Output where
  status : UInt32
  stdout : ByteArray
  stderr : ByteArray

inductive Failure where
  | interrupted
  | spawn (msg : String)
  | wait (msg : String)
  | io (msg : String)
  | limit (bytes : Nat)
  | timeout
  deriving Repr

private abbrev Run := EIO Failure

private def op (action : IO α) (err : String → Failure := .io) : Run α :=
  action.adapt (fun e => err (toString e))

private structure Pipe where
  open_ : Bool := true
  sink : Sink := {}

private def drain (fd : UInt32) (p : Pipe) (how : Retention) : Run Pipe := do
  if !p.open_ then return p
  let mut sink := p.sink
  -- A writer that never pauses must not starve cancellation or stdin.
  for _ in [:8] do
    let some bytes ← op (read fd 8192) | break
    if bytes.isEmpty then return ⟨false,sink⟩
    let some next := sink.add how bytes | throw (.limit (match how with
      | .complete n | .tail n => n))
    sink := next
  return ⟨true,sink⟩

private def expired (since : Option Nat) (now grace : Nat) : Bool :=
  since.any fun t => t + grace ≤ now

private def forced : Failure := .io
  "subprocess exited with surviving descendants or open pipes; forced cleanup was required"

-- The last pipe can reach EOF just before the leader exits. With no
-- descriptors left, poll sleeps for the full timeout. Wait briefly once,
-- then resume the normal interval if the child keeps running.
def idleTimeoutMs (wasReading exited : Bool) (input out err : UInt32) : UInt32 :=
  if wasReading && !exited && input == 0 && out == 0 && err == 0 then 1 else 10

private def pump (c : Child) (input : Input) (how : Retention) (timeoutMs : Option Nat)
    (stdin : IO.Ref UInt32) : Run (ByteArray × ByteArray) := do
  let started ← IO.monoMsNow
  let mut out : Pipe := {}
  let mut err : Pipe := {}
  let mut pos : USize := 0
  let mut done := none
  let mut term := none
  let mut kill := none
  let mut forcedCleanup := false
  repeat
    let progress := (pos,out.sink.received,err.sink.received)
    let now ← IO.monoMsNow
    let interrupt ← interrupted
    if term.isNone && interrupt != 0 then
      signal c.pid interrupt
      term := some now
    if done.isNone && (← op (exited c.pid) .wait) then done := some now
    if timeoutMs.any (started + · ≤ now) then throw .timeout
    let wasReading := out.open_ || err.open_
    out ← drain c.stdout out how
    err ← drain c.stderr err (.tail tailLimit)
    let fd ← stdin.get
    if fd != 0 then
      if pos < input.size then pos ← op (writeRequest fd input.address input.size pos)
      if pos == input.size then
        close fd
        stdin.set 0
    let mut unknown := false
    if done.isSome && !out.open_ && !err.open_ && (← stdin.get) == 0 then
      if kill.isSome then break
      match ← (others c.pid).toBaseIO with
      | .ok false => break
      | .ok true => if term.isSome then forcedCleanup := true
      | .error e =>
        -- Linux can lack procfs. Keep the leader reserved through the
        -- usual TERM/KILL sequence. Missing evidence alone cannot turn
        -- a completed capture into an I/O failure.
        unless System.Platform.isLinux do throw (.io (toString e))
        unknown := true
    if term.isNone && expired done now 250 then
      forcedCleanup := !unknown
      signal c.pid 15
      term := some now
    if kill.isNone && expired term now 1000 then
      signal c.pid 9
      kill := some now
    if expired kill now 1000 then break
    if progress == (pos,out.sink.received,err.sink.received) then
      let output := if out.open_ then c.stdout else 0
      let errors := if err.open_ then c.stderr else 0
      let inputFd ← stdin.get
      op (ready inputFd output errors (idleTimeoutMs wasReading done.isSome inputFd output errors))
  if (← interrupted) != 0 then throw .interrupted
  if forcedCleanup then throw forced
  return (out.sink.finish how,err.sink.finish (.tail tailLimit))

private def reap (pid : UInt32) : BaseIO Unit := do
  let deadline := (← IO.monoMsNow) + 1000
  repeat
    let .ok none ← (wait pid).toBaseIO | break
    if (← IO.monoMsNow) ≥ deadline then break
    IO.sleep 10

def capture (argv : Array ByteArray) (how : Retention)
    (updates : Array ByteArray := #[]) (dir : Path := .empty)
    (input : Input := ⟨0,0⟩) (timeoutMs : Option Nat := none) : Run Output := do
  if (← interrupted) != 0 then throw .interrupted
  let c ← op (spawnImpl (argv.map (·.push 0)) (updates.map (·.push 0))
    (dir.push 0) (input.size > 0)) .spawn
  let stdin ← IO.mkRef c.stdin
  let (out,err) ← try
      try pump c input how timeoutMs stdin
      finally
        close (← stdin.get)
        close c.stdout
        close c.stderr
    catch e =>
      signal c.pid 9
      reap c.pid
      throw e
  -- The last operation is a single terminal wait. No signal follows it.
  let some status ← op (wait c.pid) .wait | throw (.wait "child is still running")
  return ⟨status,out,err⟩

end Vastitas.Host.Process
