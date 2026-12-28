import cli.Build.OpenBLAS
import cli.Build.Record
import cli.Embedded
import cli.Kernel
import cli.Toolchain

/-! `vastitas build`: make the object of a checked module in this process, link
it with the runtime parts that it calls, and install the program. -/
namespace Vastitas.Host.Build

/-- The compiler and linker of a build, with its arguments and its changes of
the environment. An entry without `=` removes the variable. -/
private structure Linker where
  program : Path
  arguments : Array ByteArray := #[]
  updates : Array ByteArray := #[]
  directory : Path := .empty

private def Linker.add (l : Linker) (options : Array String) : Linker :=
  { l with arguments := l.arguments ++ options.map String.toUTF8 }

private def Linker.addFile (l : Linker) (file : Path) : Linker :=
  { l with arguments := l.arguments.push file }

/-- Resolve a relative compiler where the command runs, before the working
directory changes. A name without a separator keeps the search in `PATH`. -/
def invocationCompiler (compiler : Path) : IO Path := do
  if !compiler.toList.contains '/'.toUInt8 then return compiler
  context (absolute compiler) fun _ =>
    s!"E_BUILD: cannot resolve --native-cc {shown compiler} against the invocation directory"

private def query (directory : Path) (label : String) (argument : String)
    (updates : Array ByteArray := #[]) : IO (Bool × String) := do
  let command := #["lean", argument].map String.toUTF8
  match ← (Process.capture command (.complete Process.toolLimit) updates directory).toBaseIO with
  | .ok output => return (output.status == 0, lossy output.stdout)
  | .error e => fail (Kernel.subprocessError label false e)

/-- The programs with boxed integers link the runtime of the pinned Lean. -/
private def checkVersion (directory : Path) : IO Unit := do
  let (ok,text) ← query directory "Lean version query" "--version"
  let reported := (text.splitOn "version ")[1]?.map fun rest =>
    (rest.takeWhile fun c => c != ',' && c != ' ' && c != ')').toString
  if ok && reported == some Toolchain.release then return
  let reported := reported.getD text.trimAscii.toString.quote
  fail <| s!"E_BUILD: Lean toolchain mismatch: `lean --version` reports {reported}, but the kernel " ++
    s!"pins {Toolchain.toolchain}\n" ++
    "help: use elan's lean and lake (first on PATH) without ELAN_TOOLCHAIN, so the pinned toolchain is selected"

private def leanPrefix (directory : Path) : IO Path := do
  let (ok,text) ← query directory "Lean prefix query" "--print-prefix" #["LEAN_SYSROOT".toUTF8]
  unless ok do fail "E_BUILD: cannot query the pinned Lean installation"
  if text.contains '\uFFFD' then fail "E_BUILD: invalid Lean installation path"
  let path := text.trimAscii.toString.toUTF8
  unless path[0]? == some '/'.toUInt8 do fail "E_BUILD: expected an absolute Lean installation path"
  return path

private abbrev Staging := StateT Stage IO

private def write (what name : String) (bytes : ByteArray) : Staging Unit := do
  set (← context ((← get).write name bytes) fun _ => s!"E_BUILD: cannot {what}")

private def primitives := "libvastitas_llvm_primitive.a"
private def gemm := "libvastitas_llvm_gemm.a"

/-- The files that the fixed GEMM adapter is compiled from. -/
private def adapter := #[
  ("gemm.c", include_str "../lean-kernel/numerical/gemm.c"),
  ("gemm.h", include_str "../lean-kernel/numerical/gemm.h"),
  ("gemm_kernels.inc", include_str "../lean-kernel/numerical/gemm_kernels.inc"),
  ("storage.h", include_str "../lean-kernel/native/storage.h"),
  ("diagonal.h", include_str "../lean-kernel/native/diagonal.h")]

/-- The separate runtime module is checked and printed by Lean. Compare
the complete handoff before passing that same buffer to the pinned LLVM.
Record both its source and the object supplied to the linker. -/
private def runtimeObject (a : Artifact) (l : Linker) : Staging Linker := do
  let parts := a.runtime.parts
  if parts.names.isEmpty then return l
  let ir ← IO.ofExcept (parts.compile a.target.triple a.target.layout)
  let path := (← get).path
  write "write runtime module" "runtime.ll" ir
  checkInterrupt
  context (LLVM.emitObject ir (path "runtime.ll") (path "runtime.o") (runtime := true))
    fun _ => "E_BUILD: runtime object generation failed"
  checkInterrupt
  set (← context ((← get).identify "runtime.o") fun _ => "E_BUILD: cannot identify runtime object")
  return l.addFile (path "runtime.o")

/-- Link the program with the pinned Lean runtime. Only a program with
indexed primitive calls also needs the primitive archive and Init.
The host of the fallible stream API uses its own stream adapter. -/
private def boxedLinker (cc : Option Path) (r : Runtime) : Staging Linker := do
  let directory := (← get).directory
  context (Files.writeNew (join directory "lean-toolchain") Toolchain.toolchain.toUTF8) fun _ =>
    "E_BUILD: cannot select boxed runtime toolchain"
  checkVersion directory
  let lean ← leanPrefix directory
  for archive in if r.primitive then #["libleanrt.a", "libInit.a"] else #["libleanrt.a"] do
    let copied ← context ((← get).copy (join (join lean "lib/lean") archive) archive "Lean runtime archive")
      fun _ => "E_BUILD: cannot stage Lean runtime archive"
    set copied.1
  let mut linker : Linker :=
    { program := join lean "bin/leanc", directory, updates := #["LEAN_SYSROOT=".toUTF8 ++ lean] }
  if let some cc := cc then
    linker := { linker with updates := linker.updates.push ("LEAN_CC=".toUTF8 ++ (← invocationCompiler cc)) }
    linker := (linker.add #["-L"]).addFile (join lean "lib")
  else linker := { linker with updates := linker.updates.push "LEAN_CC".toUTF8 }
  linker := linker.add #["-O2"]
  if r.stdio then
    write "stage stream buffer" "streams.h" (include_str "../llvm/runtime/streams.h").toUTF8
    write "stage the stdio host" "stdio.c" (include_str "../llvm/runtime/stdio.c").toUTF8
    linker := linker.addFile (join directory "stdio.c")
  if r.primitive then
    write "stage the primitive runtime" primitives (← Embedded.primitiveArchive)
  return linker

/-- Everything of a build but the installation. The result is the program in the
private directory. -/
private def link (a : Artifact) (output : Path) (cc openblas : Option Path) : Staging Path := do
  let r := a.runtime
  let provider ← OpenBLAS.select openblas r.gemm
  if r.gemm && provider.isNone then
    fail "E_BUILD: numerical program requires --openblas-prefix with pinned sequential LP64 OpenBLAS 0.3.34"
  if !r.gemm && provider.isSome then
    fail "E_USAGE: --openblas-prefix requires a checked GEMM operation in the LLVM program"
  if let some provider := provider then
    for (name,text) in adapter do
      write s!"stage the fixed numerical adapter {name}" name text.toUTF8
    set (← provider.stage (← get))
  -- The GEMM adapter includes headers of the host, which the compiler inside
  -- the Lean toolchain does not have.
  let host := "cc".toUTF8
  let mut linker : Linker := { program := host }
  if r.exact then linker ← boxedLinker (cc <|> if r.gemm then some host else none) r
  else linker := { program := ← invocationCompiler (cc.getD host) }
  Files.checkOutput output (← get).sources
  let path := (← get).path
  let handoff := path "program.ll"
  context (Files.handoff handoff #[a.ir]) fun _ => "E_BUILD: cannot write LLVM handoff"
  checkInterrupt
  context (LLVM.emitObject a.ir handoff (path "program.o")) fun _ => "E_BUILD: LLVM object generation failed"
  checkInterrupt
  set (← context ((← get).identify "program.o") fun _ => "E_BUILD: cannot identify LLVM object")
  linker ← runtimeObject a (linker.addFile (path "program.o"))
  if r.exact then
    -- Each archive comes before those that define its symbols.
    let archives := if r.primitive then #[primitives, "libInit.a", "libleanrt.a"] else #["libleanrt.a"]
    for archive in archives do linker := linker.addFile (path archive)
  if provider.isSome then
    linker := linker.add #["-std=c11", "-O3", "-ffp-contract=off", "-fno-fast-math", "-I"]
    linker := (linker.addFile (path "openblas/include")).addFile (path "gemm.c")
    write "stage the numerical adapter" gemm (← Embedded.gemmArchive)
    linker := linker.addFile (path gemm)
    linker := (linker.addFile (path "openblas/lib/libopenblas.a")).add #["-pthread", "-lm"]
  let options ← context (record (← get) a linker.arguments (if r.exact then some Toolchain.toolchain else none))
    fun _ => "E_BUILD: cannot record native build"
  let program := path "program"
  let command := #[linker.program] ++ linker.arguments ++ options ++ #["-o".toUTF8, program]
  match ← (Process.capture command (.tail Process.tailLimit) linker.updates linker.directory).toBaseIO with
  | .error e => fail (Kernel.subprocessError "host linker" false e)
  | .ok result =>
    unless result.status == 0 do
      fail s!"E_BUILD: LLVM native link failed ({Process.status result.status})\n{lossy result.stdout}{lossy result.stderr}"
  return program

/-- Build the program of a checked module and install it at `output`, which must
be none of the `inputs`. -/
def build (a : Artifact) (output : Path) (inputs : Array Files.Protected) (cc openblas : Option Path) :
    IO Unit := do
  let directory ← context temporary fun _ => "E_BUILD: cannot create LLVM build directory"
  try
    let (program,stage) ← (link a output cc openblas).run { directory, sources := inputs }
    Files.install program output stage.sources
  finally discard (removeTree directory).toBaseIO

end Vastitas.Host.Build
