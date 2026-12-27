import Lake
open Lake DSL System

package vastitas where
  version := v!"0.1.7"
  -- One step writes both halves of the connection to LLVM. A cache would restore only one.
  enableArtifactCache := false

/-- The files that the modules of the compiler embed or compare while Lean
elaborates them. -/
private def embeddedFiles : Array FilePath := #["lean-toolchain", "lean-kernel/lean-toolchain",
  "lean-kernel/compiler-limits.json", "lean-kernel/VastitasKernel/Protocol.lean",
  "config/nanoda-internal-audit.json", "config/fast-coverage.json",
  "config/lean-4.35.0-standard-axioms.ndjson", "lean-kernel/native/storage.h",
  "lean-kernel/native/diagonal.h", "lean-kernel/numerical/gemm.c", "lean-kernel/numerical/gemm.h",
  "lean-kernel/numerical/gemm_kernels.inc", "llvm/runtime/exact.c", "llvm/runtime/extent.c",
  "llvm/runtime/output.c", "llvm/runtime/stdio.c", "llvm/runtime/streams.h", "llvm/runtime/primitive.c"]

target embedded pkg : Array FilePath := do
  return Job.collectArray (← embeddedFiles.mapM fun file => inputTextFile (pkg.dir / file))

lean_lib cli where
  -- cli.LLVM.Generate runs only for the connection below.
  roots := #[`cli.Platform, `cli.Process, `cli.Files, `cli.Kernel, `cli.Frontend, `cli.Json,
    `cli.Sha256, `cli.SourceDigest, `cli.Toolchain, `cli.Verification, `cli.Audit, `cli.LLVM, `cli.LLVM.Main,
    `cli.Artifact, `cli.Build, `cli.Checker, `cli.Embedded, `cli.Revision, `cli.Driver, `cli.Main,
    `cli.Identity]
  needs := #[embedded]

/-- Lake runs this program while it builds the compiler. -/
lean_exe «vastitas-identity» where
  root := `cli.Identity.Main

/-- The recorded proof modules that `cli.Tests.Generator` compares. -/
input_dir proofFixtures where
  path := "tests/fixtures/verification"
  filter := .extension "json"
  text := true

lean_lib cliTests where
  roots := #[`cli.Tests]
  needs := #[proofFixtures]

/-- Library semantics are checked independently of the compiler and oracle. -/
lean_lib libraryProofs where
  globs := #[.submodules `stdlib.proofs, .submodules `monad.proofs]

/-- The program of `lake test`. Each file of `tests/` holds the tests of one
part, and `tests.Main` imports them. -/
lean_lib tests where
  globs := #[.submodules `tests]

/-! ## The native executables

The C compiler of the host compiles and links them. It knows the platform SDK
and the C library that the static LLVM libraries need. -/

private def hostCC : String := if Platform.isOSX then "/usr/bin/clang" else "cc"

/-- The oldest macOS that runs the executables, unless the caller names one. -/
private def nativeEnv : BaseIO (Array (String × Option String)) := do
  unless Platform.isOSX do return #[]
  return #[("MACOSX_DEPLOYMENT_TARGET", some ((← IO.getEnv "MACOSX_DEPLOYMENT_TARGET").getD "11.0"))]

private def nativeDir (pkg : Package) : FilePath := pkg.dir / "target" / "lake" / "native"

private def addEnvTrace (env : Array (String × Option String)) : JobM Unit :=
  addPureTrace (env.map fun (name, value) => s!"{name}={value.getD ""}") "environment"

/-- Compile a C file. `inputs` are the files that it includes. -/
private def buildC (object source : FilePath) (options : Array String) (inputs : Array (Job FilePath)) :
    FetchM (Job FilePath) := do
  (Job.collectArray (inputs.push (← inputTextFile source))).mapM fun _ => do
    addLeanTrace
    addPlatformTrace
    let env ← nativeEnv
    addEnvTrace env
    let options := #["-O2", "-fPIC", "-ffunction-sections", "-fdata-sections",
      "-I", (← getLeanIncludeDir).toString] ++ options
    addPureTrace options "options"
    let art ← buildArtifactUnlessUpToDate object (ext := "o") do
      -- `compileO` passes no environment. A header would then select functions of this macOS.
      createParentDirs object
      proc { cmd := hostCC, args := #["-c", "-o", object.toString, source.toString] ++ options, env }
    return art.path

/-- Write a file that a later step reads, unless it has this text. -/
private def writeText (file : FilePath) (text : String) : IO Unit := do
  if let .ok old ← (IO.FS.readFile file).toBaseIO then if old == text then return
  createParentDirs file
  IO.FS.writeFile file text

/-! ### LLVM -/

/-- The files that LLVM's own tool names for a static link: `libraries` in the
SDK and the options for the libraries of the system. -/
private structure LLVMFiles where
  root : FilePath
  libraries : Array FilePath
  system : Array String

private def llvmVersion := "23.1.4"

private def findLLVM : JobM LLVMFiles := do
  let some root ← IO.getEnv "LLVM_SYS_231_PREFIX"
    | error s!"LLVM_SYS_231_PREFIX must name the LLVM {llvmVersion} SDK"
  let root : FilePath := root
  let query := fun args => captureProc { cmd := (root / "bin" / "llvm-config").toString, args }
  let words := fun (text : String) => (text.split Char.isWhitespace).toStringArray.filter (!·.isEmpty)
  let found ← query #["--version"]
  unless found == llvmVersion do error s!"expected LLVM {llvmVersion}, found {found}"
  -- `--libfiles` writes a space between two paths, and does not quote one in the path of the SDK.
  let directory : FilePath := ← query #["--libdir"]
  let libraries := (words (← query #["--libnames", "--link-static"])).map (directory / FilePath.mk ·)
  -- The archives hold about 500 MB. Their dates and sizes stand for them.
  for library in libraries do
    let data ← library.metadata
    addPureTrace s!"{library} {data.byteSize} {data.modified.sec} {data.modified.nsec}" "library"
  return { root, libraries, system := words (← query #["--system-libs", "--link-static"]) }

/-- The object of `cli.LLVM.API` with the C half of the connection to LLVM, and
the Rust half as an archive. Without LLVM there is no Rust half, and each
function of the C half ends the process. -/
private def buildConnection (pkg : Package) (linked : Bool) : FetchM (Job (Array FilePath)) := do
  let some api ← findModule? `cli.LLVM.API | error "missing module cli.LLVM.API"
  let directory := nativeDir pkg / (if linked then "connection" else "no-connection")
  let sources := pkg.dir / "llvm" / "connection"
  let inputs := Job.collectArray #[← inputTextFile (pkg.dir / "cli" / "LLVM" / "Generate.lean"),
    ← inputTextFile (sources / "Cargo.toml"), ← inputTextFile (sources / "Cargo.lock"),
    ← inputTextFile (pkg.dir / "rust-toolchain.toml")]
  let identity ← «vastitas-identity».fetch
  let half := directory / "llvm.c"
  let archive := directory / "libvastitas_llvm_connection.a"
  let generate (record : String) : JobM Unit := do
    IO.FS.createDirAll directory
    proc { cmd := (← getLean).toString, cwd := pkg.dir
           args := #["-DwarningAsError=true", "cli/LLVM/Generate.lean"]
           env := #[("LEAN_PATH", (← getLeanPath).toString), ("VASTITAS_LLVM_ARCHIVES", record),
                    ("VASTITAS_LLVM_CONNECTION", directory.toString)] }
  let generated ← (← api.olean.fetch).bindM fun _ => identity.bindM fun identity => inputs.mapM fun _ => do
    addLeanTrace
    addPlatformTrace
    let env ← nativeEnv
    addEnvTrace env
    if linked then
      let llvm ← findLLVM
      discard <| buildArtifactUnlessUpToDate archive (ext := "a") (restore := true) do
        generate <| ← captureProc {
          cmd := identity.toString, args := #["archives"] ++ llvm.libraries.map (·.toString) }
        for name in ["Cargo.toml", "Cargo.lock"] do
          IO.FS.writeFile (directory / name) (← IO.FS.readFile (sources / name))
        proc { cmd := "cargo", cwd := directory, args := #["build", "--quiet", "--locked", "--release"]
               env := env.push ("CARGO_TARGET_DIR", some (directory / "target").toString) }
        copyFile (directory / "target" / "release" / "libvastitas_llvm_connection.a") archive
    else discard <| buildArtifactUnlessUpToDate half (ext := "c") (text := true) (generate "")
  let source := directory / "api.c"
  (← api.c.fetch).bindM fun code => generated.bindM fun _ => do
    writeText source s!"#include \"{← IO.FS.realPath code}\"\n#include \"llvm.c\"\n"
    let object ← buildC (directory / "api.o") source #[] #[← inputTextFile code, ← inputTextFile half]
    object.mapM fun object => return if linked then #[object, archive] else #[object]

-- Lake runs a target once, even if two executables of one build need it.
target connection pkg : Array FilePath := buildConnection pkg true
target «no-connection» pkg : Array FilePath := buildConnection pkg false

/-! ### The runtime of the compiled programs -/

/-- The checked storage calls and the entry points of GEMM. -/
private def buildStorage (pkg : Package) : FetchM (Job FilePath) := do
  let kernel := pkg.dir / "lean-kernel"
  let runtime := pkg.dir / "llvm" / "runtime"
  let headers ← #[kernel / "native" / "storage.h", kernel / "native" / "diagonal.h",
    kernel / "native" / "diagonal_kernels.inc", kernel / "numerical" / "gemm.h",
    runtime / "storage_abi.h"].mapM (inputTextFile ·)
  let sources := #[kernel / "native" / "storage.c", kernel / "native" / "diagonal.c",
    runtime / "storage.c", runtime / "gemm.c"]
  buildStaticLib (nativeDir pkg / "libvastitas_llvm_storage.a") <| ← sources.zipIdx.mapM fun (source, i) =>
    buildC (nativeDir pkg / "storage" / s!"{i}-{source.fileStem.getD ""}.o") source
      #["-std=c11", "-Wall", "-Wextra", "-I", (kernel / "native").toString,
        "-I", (kernel / "numerical").toString] headers

/-- Build the kernel and the modules of its runtime that `vastitas build` links
into a program with an indexed primitive (#1018). The kernel's package has its
own input traces. Check them on every invocation, even after a nested clean. -/
private def buildKernel (pkg : Package) : FetchM (Job (Array FilePath)) := Job.async do
  let lake := fun args => { cmd := "lake", args := #["-q", "-d", "lean-kernel"] ++ args, cwd := pkg.dir }
  proc (lake #["build", "vastitas-kernel"])
  let modules := #["Indexed", "Algebra", "Smooth", "Frame", "Spectral", "Primitive"]
  let files ← captureProc (lake (#["query"] ++ modules.map (s!"+VastitasKernel.{·}Runtime:c")))
  return ((files.splitOn "\n").toArray.filter (!·.isEmpty)).map FilePath.mk

private def buildPrimitives (pkg : Package) : FetchM (Job FilePath) := do
  (← buildKernel pkg).bindM fun sources => do
    buildStaticLib (nativeDir pkg / "libvastitas_llvm_primitive.a") <| ← sources.mapM fun source =>
      buildC (nativeDir pkg / "primitive" / s!"{source.fileStem.getD ""}.o") source #[] #[]

/-! ### The compiler -/

/-- The sources that the compiler is built from. The program reads them on every
invocation, so that no list of them is necessary here. -/
private def writeIdentity (pkg : Package) : FetchM (Job FilePath) := do
  (← «vastitas-identity».fetch).bindM fun identity => do
    let file := nativeDir pkg / "identity.json"
    let root ← IO.FS.realPath pkg.dir
    writeText file <| ← captureProc {
      cmd := identity.toString, args := #["sources", root.toString, pkg.version.toString] }
    inputTextFile file

/-- The object of the code that Lean generated for a module. The C file that
defines its external functions joins it in one unit, so that the C compiler
compares the definitions with the declarations. With `probes`, a test can
simulate a signal or another account in them. -/
private def buildNative (mod : Module) (probes : Bool) : FetchM (Job FilePath) := do
  let pkg := mod.pkg
  let (prologue, companion) := match mod.name with
    | `cli.Platform => ("", some "platform.c")
    | `cli.Process => ("", some "process_io.c")
    | `cli.Files => ("", some "files_io.c")
    | `cli.Embedded => ("", some "embedded.c")
    | `cli.Main => ("#define main vastitas_lean_main\n", some "argv.c")
    | _ => ("", none)
  let companion := companion.map (pkg.dir / "cli" / FilePath.mk ·)
  let mut inputs ← (companion.toArray.push (pkg.dir / "cli" / "platform.h")).mapM (inputTextFile ·)
  if mod.name == `cli.Embedded then
    inputs := inputs ++ #[← writeIdentity pkg, ← buildStorage pkg, ← buildPrimitives pkg]
  let stem := if probes then s!"{mod.name}.probes" else s!"{mod.name}"
  let source := nativeDir pkg / s!"{stem}.c"
  (← mod.c.fetch).bindM fun code => do
    let units ← (#[code] ++ companion.toArray).mapM (IO.FS.realPath ·)
    writeText source (prologue ++ String.join (units.toList.map (s!"#include \"{·}\"\n")))
    buildC (nativeDir pkg / s!"{stem}.o") source
      (#["-D_GNU_SOURCE", "-D_DARWIN_C_SOURCE", "-I", (pkg.dir / "cli").toString,
        "-I", (nativeDir pkg).toString] ++ (if probes then #["-DVASTITAS_TEST_PROBES"] else #[]) ++
        -- The tests run other programs. Optimizing them costs more time than it saves.
        if mod.name.getRoot == `tests then #["-O0"] else #[])
      (inputs.push (← inputTextFile code))

module_facet nativeObject mod : FilePath := buildNative mod false
module_facet probedObject mod : FilePath := buildNative mod true

/-- Link the module `root`, the modules that it imports from this package, the
runtime of Lean and, if `linked`, LLVM. -/
private def linkNative (pkg : Package) (root : Lean.Name) (name : String) (linked := true) :
    FetchM (Job FilePath) := do
  let some root ← findModule? root | error s!"missing module {root}"
  let connection ← if linked then connection.fetch else «no-connection».fetch
  let imports ← (← root.transImports.fetch).await
  let modules := (imports.push root).filter (·.name != `cli.LLVM.API)
  let objects ← modules.mapM fun mod => fetch (mod.facet `nativeObject)
  let file := pkg.dir / "target" / "lake" / "release" / name
  (Job.collectArray objects).bindM fun objects => connection.mapM fun connection => do
    addPlatformTrace
    let env ← nativeEnv
    addEnvTrace env
    let llvm ← if linked then some <$> findLLVM else pure none
    let lean ← getLeanInstall
    let runtime := fun names => names.map fun name => (lean.systemLibDir / FilePath.mk name).toString
    let base := runtime #["lean/libleancpp.a", "lean/libStd.a", "lean/libInit.a", "lean/libleanrt.a",
      "libgmp.a", "libuv.a", "libssl.a", "libcrypto.a"]
    -- The linker of the SDK reads the LLVM bitcode in its archives. LLVM uses the C++ library of
    -- the system on Linux, and the runtime of Lean its own. Both then take the unwinder of the
    -- system, which comes before that of Lean.
    let withLLVM := llvm.elim #[] fun llvm =>
      (if Platform.isOSX then #[s!"-fuse-ld={llvm.root / "bin" / "ld64.lld"}",
          s!"-Wl,-cache_path_lto,{nativeDir pkg / "lto"}"]
        else #["-fuse-ld=lld", s!"-B{llvm.root / "bin"}"]) ++
      llvm.libraries.map (·.toString) ++
      (if Platform.isOSX then #[] else #["-lstdc++", "-lgcc_s"]) ++ llvm.system
    let options := withLLVM ++ if Platform.isOSX then base ++ #["-lc++", "-Wl,-dead_strip"]
      else #["-Wl,--start-group"] ++ base ++ runtime #["libc++.a", "libc++abi.a", "libunwind.a"] ++
        #["-Wl,--end-group", "-lm", "-Wl,--gc-sections"]
    addPureTrace options "options"
    let art ← buildArtifactUnlessUpToDate file (restore := true) (exe := true) do
      IO.FS.createDirAll (nativeDir pkg / "lto")
      createParentDirs file
      -- The linker warns about each file of the SDK, which is built for macOS 14. Only a failure
      -- shows its output.
      discard <| captureProc' { cmd := hostCC, env
                                args := (objects ++ connection).map (·.toString) ++ options ++
                                  #["-o", file.toString] }
    return art.path

@[default_target]
target vastitas pkg : FilePath := linkNative pkg `cli.Main "vastitas"

/-- The compiler without LLVM. It checks programs and proofs, and it needs no
LLVM SDK. -/
target «vastitas-check» pkg : FilePath := linkNative pkg `cli.Main "vastitas-check" (linked := false)

/-- The pinned LLVM without the compiler, for the checks of the native toolchain. -/
target «vastitas-llvm» pkg : FilePath := linkNative pkg `cli.LLVM.Main "vastitas-llvm"

/-! ### The tests -/

/-- The modules of `tests/` with those of the compiler that they call. The
attribute of a test is code of Lean's own library, which is shared here. -/
target «vastitas-tests» pkg : FilePath := do
  let some root ← findModule? `tests.Main | error "missing module tests.Main"
  let connection ← «no-connection».fetch
  let imports ← (← root.transImports.fetch).await
  let probed := #[`cli.Platform, `cli.Process, `cli.Files]
  let objects ← ((imports.push root).filter (·.name != `cli.LLVM.API)).mapM fun mod =>
    if probed.contains mod.name then fetch (mod.facet `probedObject) else fetch (mod.facet `nativeObject)
  let file := pkg.dir / "target" / "lake" / "release" / "vastitas-tests"
  (Job.collectArray objects).bindM fun objects => connection.mapM fun connection => do
    addPlatformTrace
    addLeanTrace
    let env ← nativeEnv
    addEnvTrace env
    let lean ← getLeanInstall
    -- On Linux the functions of `Float` are in a library of their own.
    let options := lean.sharedDynlibs.map (·.path.toString) ++ #[s!"-Wl,-rpath,{lean.leanLibDir}", "-lm"]
    addPureTrace options "options"
    let art ← buildArtifactUnlessUpToDate file (restore := true) (exe := true) do
      createParentDirs file
      discard <| captureProc' { cmd := hostCC, env
                                args := (objects ++ connection).map (·.toString) ++ options ++
                                  #["-o", file.toString] }
    return art.path

/-- Build the test program and run it. -/
@[test_driver]
script test (arguments) do
  let build ← IO.Process.spawn { cmd := "lake", args := #["-q", "build", "vastitas-tests", "vastitas-check"] }
  let status ← build.wait
  if status != 0 then return status
  let tests ← IO.Process.spawn { cmd := "target/lake/release/vastitas-tests", args := arguments.toArray }
  tests.wait
