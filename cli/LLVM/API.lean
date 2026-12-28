/-! The functions of the LLVM C API that the compiler calls. Each declaration
has the name of its function in `llvm-sys`. `cli/LLVM/Generate.lean` derives
both sides of the call from the declaration:

- the parameters are the first parameters of the C function. The components of
  `Result.written` are the pointers that follow them, through which the
  function returns values;
- a structure `LLVM…Ref` is the pointer type of that name;
- an enumeration `LLVM…` has the first values of the C enumeration in their
  order. One constructor alone would have no value at run time;
- `Bool` is `LLVMBool`, `Text` a string that the caller keeps, `Borrowed` a
  string that LLVM keeps and `Message` one that LLVM gives to the caller.

The generated Rust only names the functions of `llvm-sys`. A type or a value
that differs from `llvm-sys` fails the build. `cli/LLVM.lean` makes every
decision. -/
namespace Vastitas.Host.LLVM

structure LLVMContextRef where address : USize deriving Inhabited
structure LLVMMemoryBufferRef where address : USize deriving Inhabited
structure LLVMModuleRef where address : USize deriving Inhabited
structure LLVMPassBuilderOptionsRef where address : USize deriving Inhabited
structure LLVMErrorRef where address : USize deriving Inhabited
structure LLVMTargetDataRef where address : USize deriving Inhabited
structure LLVMTargetMachineRef where address : USize deriving Inhabited
structure LLVMTargetRef where address : USize deriving Inhabited

/-- A `const char *` that LLVM keeps. -/
structure Borrowed where address : USize deriving Inhabited

/-- A `char *` that the caller gives to `LLVMDisposeMessage`. -/
structure Message where address : USize deriving Inhabited

/-- The bytes of a C string and the NUL that ends it. Only `Text.of` makes one. -/
structure Text where
  private mk ::
  bytes : ByteArray

@[extern "vllvm_has_nul"] private def hasNul (b : @& ByteArray) : Bool := b.data.contains 0

/-- The C string with these bytes. A NUL among them would end it early. -/
def Text.of (b : ByteArray) : Option Text :=
  if hasNul b then none else some ⟨b.push 0⟩

/-- Whether the string has the bytes `b`. -/
@[extern "vllvm_holds"] def Text.holds (t : @& Text) (b : @& ByteArray) : Bool :=
  t.bytes == b.push 0

/-- A copy of the C string at this address, without its NUL. -/
@[extern "vllvm_string"] opaque string (address : USize) : BaseIO ByteArray

/-- A use of the string that keeps its bytes at their address until here. -/
@[extern "vllvm_keep"] opaque Text.keep (t : @& Text) : BaseIO Unit

/-- What a function returns, and what it writes through its last pointers. -/
structure Result (ρ ω : Type) where
  value : ρ
  written : ω
  deriving Inhabited

inductive LLVMCodeGenOptLevel where
  | LLVMCodeGenLevelNone | LLVMCodeGenLevelLess | LLVMCodeGenLevelDefault | LLVMCodeGenLevelAggressive
  deriving Repr

inductive LLVMRelocMode where
  | LLVMRelocDefault | LLVMRelocStatic | LLVMRelocPIC
  deriving Repr

inductive LLVMCodeModel where
  | LLVMCodeModelDefault | LLVMCodeModelJITDefault
  deriving Repr

inductive LLVMCodeGenFileType where
  | LLVMAssemblyFile | LLVMObjectFile

inductive LLVMVerifierFailureAction where
  | LLVMAbortProcessAction | LLVMPrintMessageAction | LLVMReturnStatusAction

/-- Whether the executable contains LLVM. `lake build vastitas-check` makes one
without it, in which no other function here may be called. -/
@[extern "vllvm_available"] opaque available : BaseIO Bool

/-- The digest and the number of the static LLVM archives in the executable. -/
@[extern "vllvm_archives"] opaque archivesFile : BaseIO ByteArray

@[extern "vllvm_LLVMGetVersion"] opaque LLVMGetVersion :
  BaseIO (Result Unit (UInt32 × UInt32 × UInt32))
@[extern "vllvm_LLVMDisposeMessage"] opaque LLVMDisposeMessage (message : Message) : BaseIO Unit

open Lean in
/-- Declare the functions that initialize the LLVM target of this platform, and
`initializeNative`, which calls them. LLVM names them after the processor. The
names without one are C functions of `llvm-sys`, whose build script cannot
compile them if the path of the SDK contains a space. -/
local macro "native_target" : command => do
  let processor ← match (System.Platform.target.splitOn "-").head? with
    | some "arm64" | some "aarch64" => pure "AArch64"
    | some "x86_64" => pure "X86"
    | _ => Macro.throwError s!"no LLVM target for {System.Platform.target}"
  let names := #["TargetInfo", "Target", "TargetMC", "AsmPrinter"].map (s!"LLVMInitialize{processor}" ++ ·)
  let functions := names.map (mkIdent <| .mkSimple ·)
  let declarations ← (names.zip functions).mapM fun (name, function) =>
    `(@[extern $(Syntax.mkStrLit s!"vllvm_{name}"):str] opaque $function : BaseIO Unit)
  let all ← `(def $(mkIdent `initializeNative) : BaseIO Unit := do $[$functions:term]*)
  return ⟨mkNullNode (declarations.push all)⟩

native_target

@[extern "vllvm_LLVMGetDefaultTargetTriple"] opaque LLVMGetDefaultTargetTriple : BaseIO Message
@[extern "vllvm_LLVMGetTargetFromTriple"] opaque LLVMGetTargetFromTriple (triple : @& Text) :
  BaseIO (Result Bool (LLVMTargetRef × Message))
@[extern "vllvm_LLVMCreateTargetMachine"] opaque LLVMCreateTargetMachine (target : LLVMTargetRef)
  (triple cpu features : @& Text) (level : LLVMCodeGenOptLevel) (reloc : LLVMRelocMode)
  (model : LLVMCodeModel) : BaseIO LLVMTargetMachineRef
@[extern "vllvm_LLVMDisposeTargetMachine"] opaque LLVMDisposeTargetMachine
  (machine : LLVMTargetMachineRef) : BaseIO Unit
@[extern "vllvm_LLVMCreateTargetDataLayout"] opaque LLVMCreateTargetDataLayout
  (machine : LLVMTargetMachineRef) : BaseIO LLVMTargetDataRef
@[extern "vllvm_LLVMCopyStringRepOfTargetData"] opaque LLVMCopyStringRepOfTargetData
  (data : LLVMTargetDataRef) : BaseIO Message
@[extern "vllvm_LLVMDisposeTargetData"] opaque LLVMDisposeTargetData
  (data : LLVMTargetDataRef) : BaseIO Unit

@[extern "vllvm_LLVMContextCreate"] opaque LLVMContextCreate : BaseIO LLVMContextRef
@[extern "vllvm_LLVMContextDispose"] opaque LLVMContextDispose (context : LLVMContextRef) : BaseIO Unit
/-- The buffer points into `data`. Call `data.keep` after its last use. -/
@[extern "vllvm_LLVMCreateMemoryBufferWithMemoryRange"] opaque LLVMCreateMemoryBufferWithMemoryRange
  (data : @& Text) (size : USize) (name : @& Text) (terminated : Bool) : BaseIO LLVMMemoryBufferRef
@[extern "vllvm_LLVMGetBufferStart"] opaque LLVMGetBufferStart (buffer : LLVMMemoryBufferRef) :
  BaseIO Borrowed
@[extern "vllvm_LLVMGetBufferSize"] opaque LLVMGetBufferSize (buffer : LLVMMemoryBufferRef) :
  BaseIO USize
@[extern "vllvm_LLVMDisposeMemoryBuffer"] opaque LLVMDisposeMemoryBuffer
  (buffer : LLVMMemoryBufferRef) : BaseIO Unit

@[extern "vllvm_LLVMParseIRInContext2"] opaque LLVMParseIRInContext2 (context : LLVMContextRef)
  (buffer : LLVMMemoryBufferRef) : BaseIO (Result Bool (LLVMModuleRef × Message))
@[extern "vllvm_LLVMDisposeModule"] opaque LLVMDisposeModule (module : LLVMModuleRef) : BaseIO Unit
@[extern "vllvm_LLVMGetTarget"] opaque LLVMGetTarget (module : LLVMModuleRef) : BaseIO Borrowed
@[extern "vllvm_LLVMGetDataLayoutStr"] opaque LLVMGetDataLayoutStr (module : LLVMModuleRef) :
  BaseIO Borrowed
@[extern "vllvm_LLVMVerifyModule"] opaque LLVMVerifyModule (module : LLVMModuleRef)
  (action : LLVMVerifierFailureAction) : BaseIO (Result Bool Message)
@[extern "vllvm_LLVMCreatePassBuilderOptions"] opaque LLVMCreatePassBuilderOptions :
  BaseIO LLVMPassBuilderOptionsRef
@[extern "vllvm_LLVMDisposePassBuilderOptions"] opaque LLVMDisposePassBuilderOptions
  (options : LLVMPassBuilderOptionsRef) : BaseIO Unit
@[extern "vllvm_LLVMRunPasses"] opaque LLVMRunPasses (module : LLVMModuleRef)
  (passes : @& Text) (machine : LLVMTargetMachineRef) (options : LLVMPassBuilderOptionsRef) :
  BaseIO LLVMErrorRef
@[extern "vllvm_LLVMGetErrorMessage"] opaque LLVMGetErrorMessage (error : LLVMErrorRef) : BaseIO Message
@[extern "vllvm_LLVMDisposeErrorMessage"] opaque LLVMDisposeErrorMessage (msg : Message) : BaseIO Unit
@[extern "vllvm_LLVMTargetMachineEmitToMemoryBuffer"] opaque LLVMTargetMachineEmitToMemoryBuffer
  (machine : LLVMTargetMachineRef) (module : LLVMModuleRef) (type : LLVMCodeGenFileType) :
  BaseIO (Result Bool (Message × LLVMMemoryBufferRef))

end Vastitas.Host.LLVM
