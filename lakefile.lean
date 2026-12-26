import Lake
open Lake DSL System

package vastitas where
  version := v!"0.1.5"
  -- One step writes both halves of the connection to LLVM. A cache would restore only one.
  enableArtifactCache := false

-- Both build systems maintain their own input traces, including native
-- sources. Check both on every invocation, even after a nested clean.
private def buildCompiler (dir : System.FilePath) : FetchM (Job Unit) :=
  Job.async do
    proc { cmd := "lake", args := #["-d", "lean-kernel", "build", "vastitas-kernel"], cwd := dir }
    -- A second Lake build must ignore the Cargo tests' target directory.
    proc { cmd := "cargo", cwd := dir
           args := #["build", "--locked", "--release", "--target-dir", "target/lake",
                     "--features", "llvm-native", "--bin", "vastitas"] }

@[default_target]
target vastitas pkg : Unit := buildCompiler pkg.dir

lean_lib cli where
  -- Generate runs only inside build.rs with a private Cargo output path.
  -- LLVM.Generate runs only for the connection below.
  roots := #[`cli.Platform, `cli.Process, `cli.Files, `cli.Kernel, `cli.Frontend, `cli.Json,
             `cli.Sha256, `cli.Toolchain, `cli.Verification, `cli.Host, `cli.Audit, `cli.LLVM,
             `cli.LLVM.Main, `cli.Main]

/-- The recorded proof modules that `cli.Tests.Generator` compares. -/
input_dir proofFixtures where
  path := "tests/fixtures/verification"
  filter := .extension "json"
  text := true

lean_lib cliTests where
  roots := #[`cli.Tests]
  needs := #[proofFixtures]

/-! ## Native executables that contain LLVM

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
  let query := fun args => do
    let out ← captureProc { cmd := (root / "bin" / "llvm-config").toString, args }
    return (out.split Char.isWhitespace).toStringArray.filter (!·.isEmpty)
  let found ← query #["--version"]
  unless found == #[llvmVersion] do error s!"expected LLVM {llvmVersion}, found {found}"
  let libraries := (← query #["--libfiles", "--link-static"]).map FilePath.mk
  -- The archives hold about 500 MB. Their dates and sizes stand for them.
  for library in libraries do
    let data ← library.metadata
    addPureTrace s!"{library} {data.byteSize} {data.modified.sec} {data.modified.nsec}" "library"
  return { root, libraries, system := ← query #["--system-libs", "--link-static"] }

/-- The Rust half of the connection to LLVM as an archive, and its C half. -/
private def buildConnection (pkg : Package) : FetchM (Job (FilePath × FilePath)) := do
  let some api ← findModule? `cli.LLVM.API | error "missing module cli.LLVM.API"
  let directory := nativeDir pkg / "connection"
  let sources := pkg.dir / "llvm" / "connection"
  let inputs := Job.collectArray #[← inputTextFile (pkg.dir / "cli" / "LLVM" / "Generate.lean"),
    ← inputTextFile (sources / "Cargo.toml"), ← inputTextFile (sources / "Cargo.lock"),
    ← inputTextFile (pkg.dir / "rust-toolchain.toml")]
  (← api.olean.fetch).bindM fun _ => inputs.mapM fun _ => do
    addLeanTrace
    addPlatformTrace
    let env ← nativeEnv
    addEnvTrace env
    let llvm ← findLLVM
    let archive := directory / "libvastitas_llvm_connection.a"
    let art ← buildArtifactUnlessUpToDate archive (ext := "a") (restore := true) do
      IO.FS.createDirAll directory
      proc { cmd := (← getLean).toString, cwd := pkg.dir
             args := #["-DwarningAsError=true", "cli/LLVM/Generate.lean"]
             env := #[("LEAN_PATH", (← getLeanPath).toString),
                      ("VASTITAS_LLVM_CONNECTION", directory.toString)] }
      for name in ["Cargo.toml", "Cargo.lock"] do
        IO.FS.writeFile (directory / name) (← IO.FS.readFile (sources / name))
      proc { cmd := "cargo", cwd := directory, args := #["build", "--locked", "--release"]
             env := env ++ #[("LLVM_SYS_231_PREFIX", some llvm.root.toString),
                             ("CARGO_TARGET_DIR", some (directory / "target").toString)] }
      copyFile (directory / "target" / "release" / "libvastitas_llvm_connection.a") archive
    return (art.path, directory / "llvm.c")

/-- Compile the code that Lean generated for a module. The C files that define
its external functions join it in one unit, so that the C compiler compares
the definitions with the declarations. -/
private def buildObject (pkg : Package) (mod : Module) (companions : Array (Job FilePath)) :
    FetchM (Job FilePath) := do
  let object := nativeDir pkg / s!"{mod.name}.o"
  let unit := nativeDir pkg / s!"{mod.name}.c"
  let header ← inputTextFile (pkg.dir / "cli" / "platform.h")
  (Job.collectArray (#[← mod.c.fetch] ++ companions)).bindM fun sources => header.mapM fun _ => do
    addLeanTrace
    addPlatformTrace
    let env ← nativeEnv
    addEnvTrace env
    let options := #["-c", "-O2", "-fPIC", "-ffunction-sections", "-fdata-sections",
      "-D_GNU_SOURCE", "-D_DARWIN_C_SOURCE"]
    addPureTrace options "options"
    let art ← buildArtifactUnlessUpToDate object (ext := "o") do
      let sources ← sources.mapM (IO.FS.realPath ·)
      IO.FS.createDirAll (nativeDir pkg)
      IO.FS.writeFile unit <| String.join (sources.toList.map (s!"#include \"{·}\"\n"))
      proc { cmd := hostCC, env
             args := options ++ #["-I", (← getLeanIncludeDir).toString,
               "-I", (pkg.dir / "cli").toString, unit.toString, "-o", object.toString] }
    return art.path

/-- Link the module `root`, the modules that it imports from this package, the
runtime of Lean and LLVM. -/
private def linkNative (pkg : Package) (root : Lean.Name) (name : String) : FetchM (Job FilePath) := do
  let some root ← findModule? root | error s!"missing module {root}"
  let connection ← buildConnection pkg
  let imports ← (← root.transImports.fetch).await
  let objects ← (imports.push root).mapM fun mod => do
    let companions ← match mod.name with
      | `cli.Platform => pure #[← inputTextFile (pkg.dir / "cli" / "platform.c")]
      | `cli.Process => pure #[← inputTextFile (pkg.dir / "cli" / "process_io.c")]
      | `cli.Files => pure #[← inputTextFile (pkg.dir / "cli" / "files_io.c")]
      | `cli.LLVM.API => pure #[connection.map (·.2)]
      | _ => pure #[]
    buildObject pkg mod companions
  let file := pkg.dir / "target" / "lake" / "release" / name
  (Job.collectArray objects).bindM fun objects => connection.mapM fun (archive, _) => do
    addPlatformTrace
    let env ← nativeEnv
    addEnvTrace env
    let llvm ← findLLVM
    let lean ← getLeanInstall
    let archives := fun (files : Array FilePath) => files.map (·.toString)
    let runtime := fun names => archives <| names.map (lean.systemLibDir / FilePath.mk ·)
    let base := runtime #["lean/libleancpp.a", "lean/libStd.a", "lean/libInit.a", "lean/libleanrt.a",
      "libgmp.a", "libuv.a", "libssl.a", "libcrypto.a"]
    -- The linker of the SDK reads the LLVM bitcode in its archives.
    let options := if Platform.isOSX then
        #[s!"-fuse-ld={llvm.root / "bin" / "ld64.lld"}"] ++ archives llvm.libraries ++ llvm.system ++
        base ++ #["-lc++", "-Wl,-dead_strip", s!"-Wl,-cache_path_lto,{nativeDir pkg / "lto"}"]
      else
        -- LLVM uses the C++ library of the system, and the runtime of Lean its own. Both take the
        -- unwinder of the system, which comes before that of Lean.
        #["-fuse-ld=lld", s!"-B{llvm.root / "bin"}"] ++ archives llvm.libraries ++
        #["-lstdc++", "-lgcc_s"] ++
        llvm.system ++ #["-Wl,--start-group"] ++ base ++
        runtime #["libc++.a", "libc++abi.a", "libunwind.a"] ++
        #["-Wl,--end-group", "-lm", "-Wl,--gc-sections"]
    addPureTrace options "options"
    let art ← buildArtifactUnlessUpToDate file (restore := true) (exe := true) do
      IO.FS.createDirAll (nativeDir pkg / "lto")
      createParentDirs file
      -- The linker warns about each file of the SDK, which is built for macOS 14. Only a failure
      -- shows its output.
      discard <| captureProc' {
        cmd := hostCC, env, args := archives (objects.push archive) ++ options ++ #["-o", file.toString] }
    return art.path

/-- The pinned LLVM without the compiler, for the checks of the native toolchain. -/
target «vastitas-llvm» pkg : FilePath := linkNative pkg `cli.LLVM.Main "vastitas-llvm"
