import cli.Files
import cli.Kernel
import cli.Flat

/-! The temporary interface to the parser and LLVM driver. Generate.lean
checks these types and exports at build time and derives both sides of the
call interface. All paths here are raw bytes. No host input is executable
Lean code and no error switches to a second compiler. -/
namespace Vastitas.Host.ABI

structure Reply where
  data : ByteArray := .empty
  extra : ByteArray := .empty
  first : UInt64 := 0
  second : UInt64 := 0

@[export vhost_error] def error (e : IO.Error) : Reply := { data := (toString e).toUTF8 }

@[extern "vhost_borrow"] private opaque borrow
    (target : USize) (data extra : @& ByteArray) (first second : UInt64) : BaseIO Unit

-- Only the generated bridge constructs the pointer. The caller retains
-- this reply while looking at either byte slice.
@[export vhost_unpack] def unpack (r : Reply) (target : USize) : BaseIO Unit :=
  borrow target r.data r.extra r.first r.second

@[export vhost_protected]
def protectedFile (canonical path kind : Path) (device inode : UInt64) : Files.Protected :=
  ⟨⟨canonical,device,inode⟩,path,lossy kind⟩

@[export vhost_request] def request (ptr len : USize) : Process.Input := ⟨ptr,len⟩

/-- Synchronous capability for the existing llvm-sys adapter. The generated
wrapper supplies the only implementation. Its lifetime encloses just one call. -/
structure Emitter where
  handle : USize

@[export vhost_emitter] def emitter (handle : USize) : Emitter := ⟨handle⟩
@[extern "vhost_object"] private opaque object (handle ptr len : USize)
    (handoff dest : @& Path) : IO Unit

@[export vcli_emit] def emit (input : Process.Input) (handoff dest : Path) (backend : Emitter) :
    IO Reply := do
  context (Files.handoff handoff input) fun _ => "E_BUILD: cannot write LLVM handoff"
  checkInterrupt
  -- The adapter compares the file against the very same borrowed bytes
  -- before parsing, verifying and emitting the module in this process.
  context (object backend.handle input.address input.size handoff dest)
    fun _ => "E_BUILD: LLVM object generation failed"
  checkInterrupt
  return {}

@[export vcli_temporary] def createTemp : IO Reply := do return { data := ← temporary }

@[export vcli_source] def source (path canonical : Path) (count used : UInt64) : IO Reply := do
  let (bytes,id) ← Files.readBounded path canonical (.source count.toNat used.toNat)
  return { data := bytes, first := id.device, second := id.inode }

/-- Only source bytes enter. Return the final request or structured diagnostics. -/
@[export vcli_flat] def flat (paths : Array ByteArray) (texts : Array String)
    (protocol nesting depth bound : UInt64) :
    IO Reply := do
  checkInterrupt
  let limits : Flat.Limits := ⟨nesting.toNat, depth.toNat, bound.toNat⟩
  let reply : Reply := match Flat.compile protocol.toNat limits paths texts with
    | .ok (data, observed) => { data, first := if observed then 1 else 0 }
    | .error errors => { extra := Flat.Wire.diagnostics errors }
  checkInterrupt
  return reply

@[export vcli_revision] def revision (path canonical : Path) (space : UInt64) : IO Reply := do
  let (bytes,id) ← Files.readBounded path canonical (.revision space.toNat)
  return { data := bytes, first := id.device, second := id.inode }

@[export vcli_link_input] def linkInput (canonical : Path) : IO Reply := do
  let (fd,size) ← Files.linkInput canonical
  return { first := fd.toUInt64, second := size }

@[export vcli_probe] def probe (output : Path) : IO Reply := do
  Files.probe output
  return {}

@[export vcli_inspect] def inspect (output : Path) : IO Reply := do
  let some id ← Files.inspect output | return {}
  return { data := id.canonical, first := id.id.device, second := id.id.inode }

@[export vcli_protect] def protect (canonical : Path) (dev ino : UInt64)
    (inputs : Array Files.Protected) : IO Reply := do
  Files.protect ⟨canonical,dev,ino⟩ inputs
  return {}

@[export vcli_install] def install (binary output : Path) (inputs : Array Files.Protected) :
    IO Reply := do
  Files.install binary output inputs
  return {}

@[export vcli_lock] def lock (testHome : Path) : IO Reply := do
  return { first := (← Files.lock testHome).toUInt64 }

@[export vcli_poll] def poll (pid : UInt64) : IO Reply := do
  return { first := if ← Process.exited pid.toUInt32 then 1 else 0 }

@[export vcli_signal] def signal (pid sig : UInt64) : IO Reply := do
  Process.signal pid.toUInt32 sig.toUInt32
  return {}

@[export vcli_interrupted] def received : IO Reply := do
  return { first := (← interrupted).toUInt64 }

private def result (r : Process.Output) : Reply :=
  { data := r.stdout, extra := r.stderr, first := r.status.toUInt64 }

@[export vcli_tool] def tool (program : ByteArray) (argv updates : Array ByteArray)
    (dir : Path) (input : Process.Input) (limit tail : UInt64) : IO Reply := do
  let how := if tail == 0 then Process.Retention.complete limit.toNat else .tail limit.toNat
  match ← (Process.capture argv how updates dir input).toBaseIO with
  | .ok r => return result r
  | .error e => fail (Kernel.subprocessError (lossy program) false e)

@[export vcli_root] def root (fallback : Path) : IO Reply := do
  return { data := ← Kernel.root fallback }

@[export vcli_locate] def locate (fallback : Path) : IO Reply := do
  let (exe,dir) ← Kernel.locate fallback
  return { data := exe, extra := dir }

@[export vcli_invoke] def invoke (exe mode : Path) (target : Array ByteArray)
    (input : Process.Input) : IO Reply := do
  return result (← Kernel.invoke exe mode target input)

@[export vcli_validate] def validate (exe dir : Path) (digest release : ByteArray)
    (reported : Array ByteArray) (protocol version : UInt64) (ok : ByteArray) (status : UInt64) (stderr : ByteArray) :
    IO Reply := do
  let id := match reported.toList with
    | [sources,lean] => some (Kernel.Identity.mk sources lean)
    | _ => none
  let success := if ok == "true".toUTF8 then some true
    else if ok == "false".toUTF8 then some false else none
  match Kernel.verdict exe dir ⟨digest,release⟩ id protocol version success status stderr with
  | .accepted => return {}
  | .diagnostics note => return { first := 1, data := note.toUTF8 }
  | .rejected reason => fail reason

end Vastitas.Host.ABI
