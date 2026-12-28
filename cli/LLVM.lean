import cli.Files
import cli.Artifact
import cli.LLVM.API

/-! The use of the pinned LLVM. Only the caller establishes that `verified`
came from the checked compilation of the current input. -/
namespace Vastitas.Host.LLVM

def version := "23.1.4"
def cpu := "generic"
def features := ""
def optimization := LLVMCodeGenOptLevel.LLVMCodeGenLevelDefault
def relocation := LLVMRelocMode.LLVMRelocPIC
def codeModel := LLVMCodeModel.LLVMCodeModelDefault

private def text (value : String) : IO Text := do
  let some text := Text.of value.toUTF8 | fail "NUL in an LLVM option"
  return text

/-- Use what `acquire` returns, and then release it. -/
private def owning {α ρ : Type} (acquire : IO ρ) (release : ρ → BaseIO Unit) (use : ρ → IO α) :
    IO α := do
  let owned ← acquire
  try use owned finally release owned

private def take (message : Message) : BaseIO String := do
  if message.address == 0 then return "LLVM returned no diagnostic"
  let bytes ← string message.address
  LLVMDisposeMessage message
  return lossy bytes

/-- The digest and the number of the linked static archives. -/
def archives : IO Json := do
  let text ← archivesFile
  IO.ofExcept (Json.parseRange text 0 text.size)

/-- Check the linked library and select the target of this machine. -/
private def nativeTriple : IO Text := do
  let ⟨(), major, minor, patch⟩ ← LLVMGetVersion
  let linked := s!"{major}.{minor}.{patch}"
  unless linked == version do fail s!"expected LLVM {version}, linked {linked}"
  initializeNative
  let triple ← LLVMGetDefaultTargetTriple
  if triple.address == 0 then fail "missing LLVM native target triple"
  let bytes ← string triple.address
  LLVMDisposeMessage triple
  let some triple := Text.of bytes | fail "NUL in LLVM native target triple"
  return triple

private def createMachine (triple : Text) : IO LLVMTargetMachineRef := do
  let ⟨failed, target, error⟩ ← LLVMGetTargetFromTriple triple
  if failed then fail (← take error)
  let machine ← LLVMCreateTargetMachine target triple (← text cpu) (← text features)
    optimization relocation codeModel
  if machine.address == 0 then fail "cannot create LLVM target machine"
  return machine

private def layout (machine : LLVMTargetMachineRef) : IO String :=
  owning (LLVMCreateTargetDataLayout machine) LLVMDisposeTargetData fun data => do
    take (← LLVMCopyStringRepOfTargetData data)

/-- The triple and the data layout that the caller sends to the independent
checker. -/
def hostTarget : IO Target := do
  let triple ← nativeTriple
  let some name := String.fromUTF8? (triple.bytes.extract 0 (triple.bytes.size - 1))
    | fail "non-UTF-8 LLVM target triple"
  return ⟨name, ← owning (createMachine triple) LLVMDisposeTargetMachine layout⟩

/-- Read the bytes that LLVM gets, and compare all of them. One byte more than
`verified` is enough to reject a longer file. The NUL that LLVM's reader needs
stands outside the compared bytes. -/
private def readback (verified : ByteArray) (handoff : Path) : IO Text := do
  let bytes ← context (Files.readHead handoff (verified.size + 1) (verified.size + 2)) fun _ =>
    "cannot read LLVM handoff"
  let some input := Text.of bytes | fail "NUL in LLVM handoff"
  unless input.holds verified do fail "complete LLVM byte comparison failed"
  return input

/-- The code of the runtime has local stack slots and separate helper
functions. Optimize it independently. The program's verified module
retains its original pipeline. -/
def runtimePipeline := "default<O2>"

private def verify (module : LLVMModuleRef) : IO Unit := do
  let ⟨invalid, error⟩ ← LLVMVerifyModule module .LLVMReturnStatusAction
  if invalid then fail (← take error)
  if error.address != 0 then LLVMDisposeMessage error

private def optimizeRuntime (machine : LLVMTargetMachineRef) (module : LLVMModuleRef) : IO Unit := do
  owning LLVMCreatePassBuilderOptions LLVMDisposePassBuilderOptions fun options => do
    let pipeline ← text runtimePipeline
    let result ← LLVMRunPasses module pipeline machine options
    pipeline.keep
    if result.address != 0 then
      owning (LLVMGetErrorMessage result) LLVMDisposeErrorMessage fun message => do
        if message.address == 0 then fail "runtime optimization failed"
        fail (lossy (← string message.address))
    verify module

private def compile (runtime : Bool) (input : Text) (size : USize) (triple : Text) (machine : LLVMTargetMachineRef)
    (llvm : LLVMContextRef) : IO LLVMMemoryBufferRef := do
  let name ← text "checked.ll"
  owning (LLVMCreateMemoryBufferWithMemoryRange input size name true) LLVMDisposeMemoryBuffer
    fun buffer => do
  let parse : IO LLVMModuleRef := do
    let ⟨failed, module, error⟩ ← LLVMParseIRInContext2 llvm buffer
    if failed then fail (← take error)
    return module
  owning parse LLVMDisposeModule fun module => do
    unless triple.holds (← string (← LLVMGetTarget module).address) do
      fail "module target does not equal selected target"
    unless (← string (← LLVMGetDataLayoutStr module).address) == (← layout machine).toUTF8 do
      fail "module layout does not equal selected layout"
    verify module
    if runtime then optimizeRuntime machine module
    let ⟨failed, error, object⟩ ← LLVMTargetMachineEmitToMemoryBuffer machine module .LLVMObjectFile
    if failed then fail (← take error)
    return object

/-- Compile the file `handoff`, whose bytes must be `verified`, to the new
object `output` in the private directory of the caller. LLVM reads the bytes
that were compared, neither the file again nor a copy. -/
def emitObject (verified : ByteArray) (handoff output : Path) (runtime := false) : IO Unit := do
  let input ← readback verified handoff
  let triple ← nativeTriple
  let object := owning (createMachine triple) LLVMDisposeTargetMachine fun machine =>
    owning LLVMContextCreate LLVMContextDispose <|
      compile runtime input verified.size.toUSize triple machine
  let object := try object finally input.keep
  owning object LLVMDisposeMemoryBuffer fun object => do
    let (data,size) := ((← LLVMGetBufferStart object).address, ← LLVMGetBufferSize object)
    let fd ← context (Files.openNew output) fun _ => "cannot create LLVM object"
    try
      try context (Files.writeMemory fd data size) fun _ => "cannot write LLVM object"
      finally Process.close fd
    catch e =>
      try unlink output catch _ => pure ()
      throw e

end Vastitas.Host.LLVM
