import tests.common

/-! Driver and process-handling regressions from the v0.1.0-alpha review
(#519, #522, #550, #564), and what the kernel's build identity covers (#724).
Process-group signaling (#520) and package-lock fallback classification are
unit-tested next to their implementations. -/
namespace Vastitas.Test.DriverHardening

open Lean (Json toJson)
open System (FilePath)

def fixture : IO Scratch := do
  let s ← Scratch.empty "driver_hardening"
  discard <| s.write "main.vast" "fn main() -> Int { 42 }"
  return s

/-- The linker receives the output after its last -o. -/
def successfulLinker (s : Scratch) : IO Unit := do
  executable (s.path / "bin/cc")
      "#!/bin/sh\nset -eu\nfor output do :; done\nprintf '#!/bin/sh\\necho %s\\n' \"$NATIVE_TEXT\" > \"$output\"\nchmod +x \"$output\"\n"

def cli (s : Scratch) : IO Command := do
  -- The mock directory `bin` comes first on PATH; real `lean` stays reachable.
  return (← s.cli).env "VASTITAS_KERNEL" (← kernelPath) |>.env "PATH" (← searchPath (s.path / "bin"))

def stderr (output : Output) : String := output.err

def leftovers (directory : FilePath) : IO (Array String) :=
  return (← directory.readDir).map (·.fileName) |>.filter (·.startsWith ".vastitas-")

-- #519: a symlink to a regular file is written through, and protection agrees.
@[test] def output_symlink_is_written_through_to_its_target : IO Unit := do
  let s ← fixture
  successfulLinker s
  IO.FS.createDirAll (s.path / "dist")
  IO.FS.createDirAll (s.path / "bin-links")
  write (s.path / "dist/app") "old contents\n"
  symlink "../dist/app" (s.path / "bin-links/app")
  -- A chain of links resolves to the same final target.
  symlink "app" (s.path / "bin-links/chain")
  for (output, text) in #[("bin-links/app", "first"), ("bin-links/chain", "second")] do
    let result ← (← cli s).args #["build", "main.vast", "-o", output]
        |>.env "NATIVE_TEXT" text
        |>.output
    expect! result.success, stderr result
    let link ← FilePath.symlinkMetadata (s.path / output)
    expect! link.type == .symlink, s!"{output} was replaced"
    let ran ← (Command.new (s.path / "dist/app")).output
    expect! ran.out.trimmed == text
  expect! (← readLink (s.path / "bin-links/app")) == "../dist/app"
  expect! (← leftovers (s.path / "dist")).isEmpty
  expect! (← leftovers (s.path / "bin-links")).isEmpty
  -- Writing through `alias.vast` would replace the input it names, so the
  -- refusal matches what installation would do.
  symlink "main.vast" (s.path / "alias.vast")
  let result ← (← cli s).args #["build", "main.vast", "-o", "alias.vast"]
      |>.env "NATIVE_TEXT" "never"
      |>.output
  expect! (stderr result).startsWith "E_OUTPUT: output would overwrite input file main.vast",
    stderr result
  expect! (← read (s.path / "main.vast")) == "fn main() -> Int { 42 }"
  expect! (← FilePath.symlinkMetadata (s.path / "alias.vast")).type == .symlink

-- #564 (1): the generated Lake project is private regardless of the umask.
@[test] def build_directory_is_private_under_a_permissive_umask : IO Unit := do
  let s ← fixture
  let modes := s.path / "modes"
  executable (s.path / "bin/cc")
      "#!/bin/sh\npython3 -c 'import os, stat, sys; print(oct(stat.S_IMODE(os.stat(os.path.dirname(sys.argv[1])).st_mode)))' \"$1\" > \"$MODES\"\nexit 3\n"
  let temp := s.path / "tmp"
  IO.FS.createDir temp
  -- Command cannot set a umask; start the driver from a shell that does. As
  -- with common::cli(), the caller's kernel root does not reach the driver.
  let result ← (Command.new "sh").within s.path
      |>.args #["-c", "umask 000; exec \"$0\" build main.vast -o program"]
      |>.arg (← compilerPath)
      |>.without "VASTITAS_KERNEL_ROOT"
      |>.env "VASTITAS_KERNEL" (← kernelPath)
      |>.env "PATH" (← searchPath (s.path / "bin"))
      |>.env "TMPDIR" temp
      |>.env "MODES" modes
      |>.output
  discard <| expectCode result "E_BUILD"
  expect! (← read modes).trimmed == "0o700"
  expect! (← temp.readDir).size == 0

-- #564 (2): leftover staging names from a killed run with a reused PID are
-- skipped, and an unwritable output directory fails before any build work.
@[test] def staging_names_are_retried_and_output_directory_is_probed_first : IO Unit := do
  let s ← fixture
  let out := s.path / "out"
  IO.FS.createDir out
  -- The mock's parent is the driver: leave names that its counter will reach.
  executable (s.path / "bin/cc")
      "#!/bin/sh\nset -eu\ni=0\nwhile [ $i -lt 50 ]; do : > \"$OUT/.vastitas-$PPID-$i.tmp\"; i=$((i + 1)); done\nfor output do :; done\nprintf '#!/bin/sh\\necho staged\\n' > \"$output\"\nchmod +x \"$output\"\n"
  let result ← (← cli s).args #["build", "main.vast", "-o", "out/program"]
      |>.env "OUT" out
      |>.output
  expect! result.success, stderr result
  let ran ← (Command.new (out / "program")).output
  expect! ran.out.trimmed == "staged"
  expect! (← leftovers out).size == 50, "stale files must be left alone"
  if (← succeed "id" #["-u"]).trimmed == "0" then
    IO.eprintln "skipping unwritable-directory case: root bypasses permissions"
    return
  let locked := s.path / "locked"
  IO.FS.createDir locked
  chmod locked "555"
  let result ← (← cli s).args #["build", "main.vast", "-o", "locked/program"]
      |>.env "VASTITAS_KERNEL" (s.path / "absent-backend")
      |>.output
  chmod locked "755"
  let error := stderr result
  expect! error.startsWith "E_OUTPUT: cannot write to output directory locked", error
  expect! !error.contains "E_BACKEND", error

-- #564 (3): diagnostics keep a bounded tail; backend JSON has a hard limit.
@[test] def subprocess_output_is_bounded : IO Unit := do
  let s ← fixture
  executable (s.path / "bin/cc")
      "#!/bin/sh\nhead -c 40000000 /dev/zero | tr '\\0' x\nhead -c 40000000 /dev/zero | tr '\\0' y >&2\necho last-linker-line >&2\nexit 9\n"
  -- `Command.output` keeps the last bytes only, so the streams go to files.
  let child ← (← cli s).args #["build", "main.vast", "-o", "program"] |>.start
  let error := stderr (← child.finish 60000 "the failed link did not end")
  expect! error.startsWith "E_BUILD: LLVM native link failed", (error.take 200).toString
  expect! error.utf8ByteSize < 3 * 1024 * 1024, s!"{error.utf8ByteSize} bytes"
  expect! error.contains "earlier bytes omitted]"
  expect! error.trimmedEnd.endsWith "last-linker-line"
  let backend := s.path / "flooding-backend"
  executable backend "#!/bin/sh\ncat >/dev/null\nexec yes\n"
  let start ← IO.monoMsNow
  let result ← (← cli s).args #["check", "main.vast"] |>.env "VASTITAS_KERNEL" backend |>.output
  let error := stderr result
  expect! error.startsWith "E_BACKEND:" && error.contains "wrote more than 256 MiB", error
  expect! ((← IO.monoMsNow) - start) < 60000

-- #564 (6): module names are matched byte for byte, also on case-insensitive
-- filesystems. These are source → diagnostic-code cases.
@[test] def module_files_must_match_module_names_exactly : IO Unit := do
  for (root, files) in #[
    ("mod Math; fn main() -> Int { 0 }", #[("src/math.vast", "")]),
    ("mod a; mod A; fn main() -> Int { 0 }", #[("src/a.vast", "")]),
    ("mod geo; fn main() -> Int { 0 }", #[("src/Geo/mod.vast", "")]),
    ("mod geo; fn main() -> Int { 0 }",
     #[("src/geo/mod.vast", "mod Shape;"), ("src/geo/shape.vast", "")])] do
    let s ← Scratch.empty "driver_hardening modules"
    discard <| s.write "app/Vastitas.toml"
        "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\nroot = 'src/main.vast'\n"
    discard <| s.write "app/src/main.vast" root
    for (path, source) in files do
      discard <| s.write s!"app/{path}" source
    let result ← (← manifestCommand "check" (s.path / "app/Vastitas.toml")).env "VASTITAS_KERNEL"
            (← kernelPath)
        |>.output
    let error := stderr result
    expect! !result.success, s!"accepted {root} with {repr files}"
    assertFirstCode error "E_INPUT"
    -- Only a file system that ignores case finds a file at all.
    let reason :=
        if (← (s.path / "APP").pathExists) then
          "matches a file only case-insensitively"
          else "module requires "
    expect! error.contains reason, error
  -- The exact spelling still loads.
  let s ← Scratch.empty "driver_hardening modules"
  discard <| s.write "app/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\nroot = 'src/main.vast'\n"
  discard <| s.write "app/src/main.vast" "mod Geo; fn main() -> Int { 0 }"
  discard <| s.write "app/src/Geo/mod.vast" "mod Shape;"
  discard <| s.write "app/src/Geo/Shape.vast" ""
  let result ← (← manifestCommand "check" (s.path / "app/Vastitas.toml")).env "VASTITAS_KERNEL"
          (← kernelPath)
      |>.output
  expect! result.success, stderr result

@[test] def explicit_kernel_ignores_unrelated_root_and_environment_toolchain : IO Unit := do
  let s ← fixture
  for tool in #["lake", "lean"] do
    executable (s.path / "bin" / tool) "#!/bin/sh\nexit 1\n"
  let result ← (← cli s).args #["build", "main.vast", "-o", "program"]
      |>.env "VASTITAS_KERNEL_ROOT" (s.path / "absent")
      |>.output
  success result
  expect! (← (Command.new (s.path / "program")).output).code == some 42

-- #550: only a kernel built from this compiler's kernel sources is accepted.
@[test] def kernel_build_identity_fails_closed : IO Unit := do
  let s ← fixture
  let identity ← kernelIdentity
  let stale := identity.replace (← (← parseJson identity)["sources"].text) "0123456789abcdef"
  let backend := s.path / "kernel"
  for (response, problem) in #[
    (s!"\{\"version\":{currentProtocol},\"ok\":true}",
     "did not report a Vastitas kernel build identity"),
    (s!"\{\"version\":{currentProtocol},\"ok\":true,\"kernel\":{stale}}",
     "built from kernel sources 0123456789abcdef"),
    (s!"\{\"version\":{currentProtocol},\"ok\":true,\"kernel\":{identity.replace "\"lean\":\""
         "\"lean\":\"0."}}",
     "with Lean 0.")] do
    executable backend s!"#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{response}'\n"
    let result ← (← cli s).args #["check", "main.vast"] |>.env "VASTITAS_KERNEL" backend |>.output
    let error := stderr result
    expect! !result.success, s!"accepted {response}"
    expect! error.startsWith "E_BACKEND: incompatible kernel" && error.contains problem, error
    expect! error.contains "Rebuild the kernel", error
  -- A stale kernel's rejection is shown, with a note about its identity.
  executable backend
      s!"#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '\{\"version\":{currentProtocol},\"ok\":false,\"kernel\":{stale},\"diagnostics\":[\{\"code\":\"E_SENTINEL\",\"message\":\"stale rejection\"}]}'\nexit 1\n"
  let result ← (← cli s).args #["check", "main.vast"] |>.env "VASTITAS_KERNEL" backend |>.output
  let error := stderr result
  expect! error.contains "E_SENTINEL: stale rejection", error
  expect! error.contains "note: these diagnostics may come from a stale or foreign kernel", error
  -- The real kernel reports exactly the identity this driver was built for.
  let result ← (← cli s).args #["check", "main.vast"] |>.output
  expect! result.success, stderr result

@[test] def corrupt_or_ambiguous_envelopes_do_not_replace_output : IO Unit := do
  let s ← fixture
  let identity ← kernelIdentity
  let backend := s.path / "kernel"
  let input := s.path / "main.vast"
  let before ← IO.FS.readBinFile input
  let program := s.path / "program"
  IO.FS.writeBinFile program "previous program".toUTF8
  let valid := s!"\"version\":{currentProtocol},\"ok\":true,\"kernel\":{identity}"
  let repeated := identity.replaceFirst "{" r#"{"sources":"other","#
  let cases :=
      #[
        ("{", 0, "E_PROTOCOL: invalid backend response"),
        (s!"\{\"ok\":false,{valid}}", 0, "E_PROTOCOL: invalid backend response"),
        (s!"\{\"\\u0076ersion\":1,{valid}}", 0, "E_PROTOCOL: invalid backend response"),
        (s!"\{{valid.replace identity repeated}}", 0, "E_PROTOCOL: invalid backend response"),
        (s!"\{{valid},\"llvm\":\{\"ir\":\"bad\",\"ir\":\"good\"}}",
         0,
         "E_PROTOCOL: invalid backend response"),
        (s!"\{\"version\":9,\"ok\":true,\"kernel\":{identity}}",
         0,
         "E_PROTOCOL: incompatible backend protocol"),
        (s!"\{\"version\":{currentProtocol},\"ok\":1,\"kernel\":{identity}}",
         0,
         "E_BACKEND: backend failed"),
        (s!"\{{valid}}", 17, "E_BACKEND: backend failed")]
  for (response, status, expected) in cases do
    executable backend s!"#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{response}'\nexit {status}\n"
    let result ← (← cli s).args #["build", "main.vast", "-o", "program"]
        |>.env "VASTITAS_KERNEL" backend
        |>.output
    expect! result.code == some 1
    expect! result.stdout.isEmpty
    let diagnostic := stderr result
    expect! diagnostic.startsWith expected, s!"{response}: {diagnostic}"
    expect! (← IO.FS.readBinFile input) == before
    expect! (← IO.FS.readBinFile program) == "previous program".toUTF8
    expect! (← leftovers s.path).isEmpty

-- #557: the optional runtime flags of a success response are absent or JSON
-- booleans. Any other value fails closed before a native build starts.
@[test] def non_boolean_runtime_requirements_are_refused : IO Unit := do
  let s ← fixture
  let identity ← kernelIdentity
  let backend := s.path / "kernel"
  for field in #["storage_runtime", "numerical_runtime"] do
    for value in #[r#""true""#, "1", "null", "[true]"] do
      let response :=
          s!"\{\"version\":{currentProtocol},\"ok\":true,\"kernel\":{identity},\"lean_source\":\"\",\"{field}\":{value}}"
      executable backend s!"#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{response}'\n"
      let result ← (← cli s).args #["build", "main.vast", "-o", "program"]
          |>.env "VASTITAS_KERNEL" backend
          |>.output
      let error := stderr result
      expect! !result.success, s!"accepted {response}"
      expect! error.trimmedEnd == "E_PROTOCOL: incompatible LLVM checker response"
      expect! !(← (s.path / "program").pathExists), s!"{field} = {value}"

/-- `limits` with the value of `key` raised by one and nothing else changed. -/
def raisedLimit (limits : ByteArray) (key : String) : IO ByteArray := do
  let limits ← utf8 limits
  let marker := s!"\"{key}\": "
  let start := (← (limits.offset? marker).must) + marker.utf8ByteSize
  let digits := ((limits.cut start).takeWhile Char.isDigit).utf8ByteSize
  let value ← (limits.cut start (start + digits)).toNat?.must
  return s!"{limits.cut 0 start}{value + 1}{limits.cut (start + digits)}".toUTF8

-- #724: `Limits.lean` reads `compiler-limits.json` while it is elaborated, so
-- the file is an input of the kernel executable and of its identity. The build
-- script digests the files of `executable_inputs`. The kernel digests the same
-- files in Lean while `Main` is elaborated, and the built kernel must report
-- the digest of this checkout. A kernel root with the same Lean sources and
-- another limits file has another digest, and `check` rejects a kernel that
-- reports it.
@[test] def kernel_build_identity_covers_the_compiler_limits : IO Unit := do
  let LIMITS := "compiler-limits.json"
  let s ← fixture
  let identity ← kernelIdentity
  let reported ← (← parseJson identity)["sources"].text
  let kernel := (← root) / "lean-kernel"
  let inputs ← RuntimeInputs.executableInputs kernel
  expect! inputs.contains "Main.lean" && inputs.size > 2
  expect! RuntimeInputs.executableDigest inputs == reported
  -- A scratch kernel root with the files of the identity.
  let copy := s.path / "lean-kernel"
  for (relative, bytes) in inputs do
    let path := copy / relative
    IO.FS.createDirAll (← path.parent.must)
    IO.FS.writeBinFile path bytes
  let original ← IO.FS.readBinFile (kernel / LIMITS)
  IO.FS.writeBinFile (copy / LIMITS) original
  let digest := fun () => return RuntimeInputs.executableDigest (← RuntimeInputs.executableInputs copy)
  expect! (← digest ()) == reported
  let backend := s.path / "kernel"
  -- A limit that the kernel reads, a limit that only the frontend reads, and
  -- a change of the bytes that changes no limit.
  for limits in #[
    (← raisedLimit original "typeNesting"),
    (← raisedLimit original "parseNesting"),
    original ++ "\n".toUTF8] do
    IO.FS.writeBinFile (copy / LIMITS) limits
    let other ← digest ()
    expect! other != reported, s!"the identity ignores {LIMITS}"
    -- What a kernel built from that root answers.
    executable backend
        s!"#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '\{\"version\":{currentProtocol},\"ok\":true,\"kernel\":{identity.replace
            reported other}}'\n"
    let result ← (← cli s).args #["check", "main.vast"] |>.env "VASTITAS_KERNEL" backend |>.output
    let error := stderr result
    expect! !result.success, s!"accepted {other}"
    expect! error.startsWith "E_BACKEND: incompatible kernel" &&
              error.contains s!"built from kernel sources {other} with Lean" &&
          error.contains s!"requires kernel sources {reported} with Lean",
      error
  -- The root with its limits restored has the identity of this checkout
  -- again, and a changed Lean source still changes it.
  IO.FS.writeBinFile (copy / LIMITS) original
  expect! (← digest ()) == reported
  let main := copy / "Main.lean"
  IO.FS.writeBinFile main ((← inputs["Main.lean"]?.must) ++ "\n".toUTF8)
  expect! (← digest ()) != reported

/-- The entries of the array of tables `table` in a Lake configuration. -/
def lakeEntries (configuration : Json) (table : String) : Array Json :=
  (configuration.get? table |>.bind (·.items?)).getD #[]

/-- The entry of `table` whose name is `name`. -/
def lakeEntry (configuration : Json) (table : String) (name : String) : Option Json :=
  (lakeEntries configuration table).find? (fun (entry : Json) => entry["name"].text? == some name)

-- #724: the kernel embeds its digest while `Main` is elaborated. Lake
-- elaborates `Main` again when the `.olean` of an imported module changes. A
-- comment added after the last declaration of a module changes none, and
-- neither does a changed limit that no module reads. The executable must
-- therefore need every digested file as an input that Lake tracks by its
-- bytes. Otherwise a rebuilt kernel keeps a stale digest.
@[test] def kernel_executable_needs_every_file_of_its_identity : IO Unit := do
  let kernel := (← root) / "lean-kernel"
  let configuration ← toml (kernel / "lakefile.toml")
  -- The inputs that a target needs; none when it states no `needs`.
  let needs := fun (table : String) (name : String) => do
    let target ← (lakeEntry configuration table name).mustOr s!"no {table} named {name}"
    ((target.get? "needs").bind (·.items?)).getD #[] |>.mapM (·.text)
  let executable ← (lakeEntry configuration "lean_exe" "vastitas-kernel").must
  expect! executable["root"].text? == some "Main"
  let needed ← needs "lean_exe" "vastitas-kernel"
  let mut files := #[]
  let mut directories := #[]
  for need in needed do
    let file := lakeEntry configuration "input_file" need
    let directory := lakeEntry configuration "input_dir" need
    let input ← (file <|> directory).mustOr s!"{need} is not an input file or directory"
    -- Lake hashes a text input with normalized line endings.
    expect! input["text"] != true,
      s!"{need} is not tracked by its bytes"
    let path ← input["path"].text
    if file.isSome then
      files := files.push path
    else
      let extensions ← (← input["filter"]["extension"].items).mapM (fun extension => extension.text)
      directories := directories.push (s!"{path}/", extensions)
  let inputs ← RuntimeInputs.executableInputs kernel
  expect! inputs.size > RuntimeInputs.elaborationInputs.size + 1
  for relative in inputs.keysArray do
    let extension ← (relative : FilePath).extension.must
    let needed := files.contains relative || directories.any fun (directory, extensions) =>
      relative.startsWith directory && extensions.contains extension
    expect! needed, s!"{relative} is in the build identity, but the executable does not need it"
  -- A file that the kernel library needs is read while a kernel module is
  -- elaborated, so it belongs to the identity as well.
  for need in ← needs "lean_lib" "VastitasKernel" do
    expect! needed.contains need, s!"the executable does not need {need}"
    let path ← (← (lakeEntry configuration "input_file" need).must)["path"].text
    expect! RuntimeInputs.elaborationInputs.contains path,
      s!"{path} is an input of the kernel library, but not of the build identity"

-- #557: building over an existing regular output replaces its bytes and mode
-- and leaves no staging file behind.
@[test] def existing_output_is_replaced_with_new_bytes_and_mode : IO Unit := do
  let s ← fixture
  successfulLinker s
  let output := s.path / "program"
  write output "previous output\n"
  chmod output "600"
  for text in #["first", "second"] do
    let result ← (← cli s).args #["build", "main.vast", "-o", "program"]
        |>.env "NATIVE_TEXT" text
        |>.output
    expect! result.success, stderr result
    let metadata ← FilePath.symlinkMetadata output
    expect! metadata.type == .file
    expect! (← mode output) &&& 0o100 == 0o100, "not executable"
    expect! (← read output) == s!"#!/bin/sh\necho {text}\n"
    let ran ← (Command.new output).output
    expect! ran.out.trimmed == text
    expect! (← leftovers s.path).isEmpty, s!"{repr (← leftovers s.path)}"

@[test] def openblas_requires_a_checked_gemm_and_never_reaches_the_linker : IO Unit := do
  let s ← fixture
  let linked := s.path / "linked"
  executable (s.path / "bin/cc") s!"#!/bin/sh\ntouch '{linked}'\nexit 1\n"
  discard <| s.write "program" "previous output"
  let options := #["--openblas-prefix", "openblas"]
  let result ← (← cli s).args #["build", "main.vast", "-o", "program"] |>.args options |>.output
  let error ← expectCode result "E_USAGE"
  expect! error.contains "requires a checked GEMM", s!"{repr options}: {error}"
  expect! !(← linked.pathExists), s!"{repr options} reached linker"
  expect! (← read (s.path / "program")) == "previous output"

end Vastitas.Test.DriverHardening
