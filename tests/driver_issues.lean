import tests.common

/-! Driver configuration regressions; each child receives its own environment. -/
namespace Vastitas.Test.DriverIssues

open Lean (Json toJson)
open System (FilePath)

def fixture : IO Scratch := do
  let scratch ← Scratch.empty "driver_issues"
  write (scratch.path / "main.vast") "fn main() -> Int { 42 }"
  return scratch

/-- The compiler in this directory, with the built kernel selected by
`VASTITAS_KERNEL`. -/
def kernelCli (s : Scratch) : IO Command := do
  return (← s.cli).env "VASTITAS_KERNEL" (← kernelPath)

@[test] def ignored_sigchld_does_not_auto_reap_compiler_subprocesses : IO Unit := do
  let scratch ← fixture
  let command := (← kernelCli scratch).args #["check", "main.vast"]
  success (← (command.prepared "signal.signal(signal.SIGCHLD, signal.SIG_IGN)").output)

@[test] def exited_compilers_cannot_leave_pipe_holders_or_silent_descendants : IO Unit := do
  for build in #[false, true] do
    for detachedPipes in #[false, true] do
      let scratch ← fixture
      let bin := scratch.path / "bin"
      IO.FS.createDir bin
      let worker := scratch.path / "worker"
      let mock := if build then bin / "cc" else bin / "kernel"
      let redirection := if detachedPipes then " </dev/null >/dev/null 2>&1" else ""
      executable mock
          s!"#!/bin/sh\nsh -c 'trap \"\" TERM INT; exec sleep 60'{redirection} &\necho $! > \"$WORKER\"\nexit 0\n"
      write (scratch.path / "program") "existing artifact"
      let command ← kernelCli scratch
      let command :=
        if build then command.args #["build", "main.vast", "-o", "program"]
        else command.args #["check", "main.vast"] |>.env "VASTITAS_KERNEL" mock
      let child ← command.env "WORKER" worker |>.env "PATH" (← searchPath bin) |>.start
      let result ← try child.finish 12000 "post-exit cleanup exceeded watchdog"
        catch e =>
          if ← worker.pathExists then sendSignal (← (← read worker).trimmed.toNat?.must) "KILL"
          throw e
      expect! !result.success
      let error := result.err
      expect! error.contains (if build then "E_BUILD" else "E_BACKEND"), error
      expect! error.contains "forced cleanup", error
      expect! (← read (scratch.path / "program")) == "existing artifact"
      let state ← processState (← (← read worker).trimmed.toNat?.must)
      expect! state.isEmpty || state.startsWith 'Z', s!"worker still running: {state}"

@[test] def output_cannot_replace_any_input_or_alias : IO Unit := do
  let scratch ← fixture
  let original ← IO.FS.readBinFile (scratch.path / "main.vast")
  write (scratch.path / "library.vast") "fn answer() -> Int { 42 }"
  symlink "main.vast" (scratch.path / "alias.vast")
  IO.FS.hardLink (scratch.path / "main.vast") (scratch.path / "hard.vast")
  for output in #["main.vast", "./main.vast", "alias.vast", "hard.vast", "library.vast"] do
    let result ← (← kernelCli scratch).args
            #["build", "main.vast", "--lib", "library.vast", "-o", output]
        |>.env "VASTITAS_KERNEL" (scratch.path / "absent-backend")
        |>.output
    expect! !result.success
    expect! result.err.contains "E_OUTPUT: output would overwrite input"
    expect! (← IO.FS.readBinFile (scratch.path / "main.vast")) == original
    expect! (← read (scratch.path / "library.vast")) == "fn answer() -> Int { 42 }"

@[test] def interrupted_build_reaps_children_and_removes_temporary_files : IO Unit := do
  for (signal, code, detachedPipes, manifest) in #[
    ("INT", 130, false, false),
    ("TERM", 143, false, false),
    ("TERM", 143, true, false),
    ("TERM", 143, true, true),
    ("HUP", 129, true, true),
    ("QUIT", 131, true, true)] do
    let scratch ← fixture
    let temp := scratch.path / "tmp"
    let bin := scratch.path / "bin"
    IO.FS.createDir temp
    IO.FS.createDir bin
    let ready := scratch.path / "ready"
    let worker := scratch.path / "worker"
    executable (bin / "cc") <|
      if detachedPipes then
        -- This descendant ignores cancellation and closes every pipe.
        -- Waiting only for the direct child and I/O would leak it.
        "#!/bin/sh\ntrap 'exit 0' INT TERM HUP QUIT\nsh -c 'trap \"\" INT TERM HUP QUIT; echo ready > \"$READY\"; exec sleep 60' </dev/null >/dev/null 2>&1 &\necho $! > \"$WORKER\"\nwait\n"
      else
        "#!/bin/sh\ntrap 'exit 0' INT TERM\nsleep 60 &\necho $! > \"$WORKER\"\necho ready > \"$READY\"\nwait\n"
    write (scratch.path / "program") "existing output"
    if manifest then
      write (scratch.path / "Vastitas.toml")
          "[package]\nedition = \"2026\"\nname='test'\nversion='0.1.0'\nroot='main.vast'\n"
    let input := if manifest then #["--manifest-path", "Vastitas.toml"] else #["main.vast"]
    let child ← (← kernelCli scratch).arg "build"
        |>.args input
        |>.args #["-o", "program"]
        |>.env "TMPDIR" temp
        |>.env "READY" ready
        |>.env "WORKER" worker
        |>.env "PATH" (← searchPath bin)
        |>.start
    let deadline := (← IO.monoMsNow) + 15000
    let started ← eventually 15000 do
      expect! !(← child.ended), "build exited before mock readiness"
      return (← ready.pathExists) && (← worker.pathExists)
    expect! started, "linker mock did not start"
    sendSignal child.pid signal
    let result ← child.finish (deadline - (← IO.monoMsNow)) "interrupted build did not terminate"
    expect! result.code == some code
    let error := result.err
    expect! error.contains "E_INTERRUPTED: compilation interrupted", error
    expect! !error.contains "cannot start", error
    expect! !error.contains "Build it with", error
    expect! (← temp.readDir).isEmpty
    expect! (← read (scratch.path / "program")) == "existing output"
    expect! !(← scratch.path.readDir).any (·.fileName.contains ".vastitas-")
    -- The worker may briefly be a zombie awaiting the host's init reaper.
    let state ← processState (← (← read worker).trimmed.toNat?.must)
    expect! state.isEmpty || state.startsWith 'Z', s!"worker still running: {state}"

@[test] def invalid_output_paths_fail_before_starting_the_backend : IO Unit := do
  let scratch ← fixture
  IO.FS.createDir (scratch.path / "directory")
  symlink "directory" (scratch.path / "directory-link")
  for path in #[
    "",
    ".",
    "..",
    "directory",
    "directory-link",
    "new/",
    "directory/.",
    "directory/..",
    "absent/program",
    "main.vast/program"] do
    let result ← (← kernelCli scratch).args #["build", "main.vast", "-o", path]
        |>.env "VASTITAS_KERNEL" (scratch.path / "absent-backend")
        |>.output
    let error := result.err
    expect! !result.success, s!"accepted {path.quote}"
    expect! error.startsWith "E_OUTPUT:", s!"{path.quote}: {error}"
    expect! !error.contains "E_BACKEND", error

@[test] def output_protection_still_precedes_source_parsing : IO Unit := do
  let scratch ← fixture
  write (scratch.path / "main.vast") "invalid source"
  let result ← (← kernelCli scratch).args #["build", "main.vast", "-o", "main.vast"] |>.output
  let error := result.err
  expect! error.startsWith "E_OUTPUT: output would overwrite input", error

@[test] def subcommand_help_succeeds_without_inputs_or_backend : IO Unit := do
  let scratch ← fixture
  for mode in #["check", "build"] do
    for help in #["--help", "-h"] do
      let result ← (← kernelCli scratch).args #[mode, help]
          |>.env "VASTITAS_KERNEL" (scratch.path / "absent-backend")
          |>.output
      expect! result.success
      expect! result.out.contains "Usage:"
      expect! result.stderr.isEmpty

@[test] def interrupted_backend_has_no_spawn_failure_or_rebuild_hint : IO Unit := do
  for (signal, code) in #[("INT", 130), ("TERM", 143)] do
    let scratch ← fixture
    let ready := scratch.path / "ready"
    let backend := scratch.path / "slow-kernel"
    executable backend "#!/bin/sh\ncat >/dev/null\necho ready > \"$READY\"\nexec sleep 60\n"
    let child ← (← kernelCli scratch).args #["check", "main.vast"]
        |>.env "VASTITAS_KERNEL" backend
        |>.env "READY" ready
        |>.start
    let deadline := (← IO.monoMsNow) + 15000
    let started ← eventually 15000 do
      expect! !(← child.ended)
      ready.pathExists
    expect! started, "backend did not start"
    sendSignal child.pid signal
    let result ← child.finish (deadline - (← IO.monoMsNow)) "backend interruption did not terminate"
    expect! result.code == some code
    let error := result.err
    expect! error.contains "E_INTERRUPTED: compilation interrupted", error
    expect! !error.contains "cannot start", error
    expect! !error.contains "Build it with", error

@[test] def explicit_kernel_check_does_not_require_a_kernel_root : IO Unit := do
  let scratch ← fixture
  let result ← (← kernelCli scratch).args #["check", "main.vast"]
      |>.env "VASTITAS_KERNEL_ROOT" (scratch.path / "absent")
      |>.output
  expect! result.success, result.err
  let result ← (← kernelCli scratch).args #["build", "main.vast", "-o", "program"]
      |>.env "VASTITAS_KERNEL_ROOT" (scratch.path / "absent")
      |>.output
  success result
  expect! (← (Command.new (scratch.path / "program")).output).code == some 42

@[test] def unbuilt_default_kernel_names_its_absolute_root : IO Unit := do
  let scratch ← fixture
  let root := scratch.path / "kernel-root"
  IO.FS.createDir root
  let result ← (← kernelCli scratch).args #["check", "main.vast"]
      |>.without "VASTITAS_KERNEL"
      |>.env "VASTITAS_KERNEL_ROOT" root
      |>.output
  expect! !result.success
  let error := result.err
  let root ← IO.FS.realPath root
  expect! error.contains "is not built", error
  expect! error.contains s!"lake -d {root} build vastitas-kernel", error
  expect! !error.contains "VASTITAS_KERNEL_ROOT is not set", error

@[test] def native_build_reuses_the_kernel_without_a_generated_project : IO Unit := do
  let scratch ← fixture
  let root := (← root) / "lean-kernel"
  let artifacts :=
      #[(← kernelPath), root / ".lake/build/lib/lean/VastitasKernel/LLVM/Emission.olean"]
  let before ← artifacts.mapM fun path => return (← path.metadata).modified
  let result ← (← kernelCli scratch).args #["build", "main.vast", "-o", "program"]
      |>.env "VASTITAS_KERNEL_ROOT" root
      |>.output
  expect! result.success, result.err
  for (path, timestamp) in artifacts.zip before do
    expect! (← path.metadata).modified == timestamp, s!"native build recompiled {path}"
  let result ← (Command.new (scratch.path / "program")).output
  expect! (← ran result) == exits 42

@[test] def mismatched_failure_version_preserves_diagnostics_but_success_is_rejected : IO Unit := do
  let scratch ← fixture
  let backend := scratch.path / "kernel"
  executable backend
      "#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{\"version\":9,\"ok\":false,\"diagnostics\":[{\"code\":\"E_SENTINEL\",\"message\":\"original diagnostic\"}]}'\nexit 1\n"
  let output ← (← kernelCli scratch).env "VASTITAS_KERNEL" backend
      |>.args #["check", "main.vast"]
      |>.output
  expect! !output.success
  let message := output.err
  expect! message.contains "E_SENTINEL: original diagnostic", message
  expect! message.contains "note: incompatible backend protocol version", message
  executable backend "#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{\"version\":9,\"ok\":true}'\n"
  let output ← (← kernelCli scratch).env "VASTITAS_KERNEL" backend
      |>.args #["check", "main.vast"]
      |>.output
  expect! !output.success
  expect! output.err.contains "E_PROTOCOL: incompatible"

/-- `--version` reports the package and the one wire protocol (#521, #533):
exactly the kernel's `currentProtocol`. -/
@[test] def version_reports_package_and_the_wire_protocol : IO Unit := do
  let result ← (← cli).arg "--version" |>.output
  expect! result.success
  expect! (← utf8 result.stdout).trimmed ==
      s!"vastitas {← packageVersion} (wire protocol {(← kernelProtocol)})"

@[test] def relocated_launcher_checks_with_its_kernel_and_audits_with_its_toolchain : IO Unit := do
  -- The manual distribution run extracts the whole toolchain and builds both
  -- backends offline. Exercise path selection here with the same real tools.
  let scratch ← fixture
  let stage := scratch.path / "before relocation"
  let data := stage / "share/vastitas"
  let kernelBin := ("lean-kernel/.lake/build/bin/vastitas-kernel" : FilePath)
  for dir in #["bin", "libexec", "share/vastitas/toolchains"] do
    IO.FS.createDirAll (stage / dir)
  IO.FS.createDirAll (data / (← kernelBin.parent.must))
  symlink (← kernelPath) (data / kernelBin)
  symlink (← compilerPath) (stage / "libexec/vastitas")
  let pin := ((← read "lean-toolchain").trimmed.replace "/" "--").replace ":" "---"
  let prefix' ← (Command.new "lean").arg "--print-prefix" |>.output
  success prefix'
  symlink ((← utf8 prefix'.stdout).trimmed : FilePath) (data / "toolchains" / pin)
  executable (stage / "bin/vastitas")
      ((← read "scripts/native_launcher.sh").replace "@TOOLCHAIN@" pin)
  let installed := scratch.path / "after relocation"
  IO.FS.rename stage installed
  let command := scratch.path / "compiler"
  symlink "after relocation/bin/vastitas" command
  let run := fun (args : Array String) => do
    let absent := scratch.path / "absent"
    (Command.new command).within scratch.path
        |>.env "PATH" "/usr/bin:/bin"
        |>.env "HOME" scratch.path
        |>.env "ELAN_HOME" absent
        |>.env "VASTITAS_KERNEL_ROOT" absent
        |>.env "VASTITAS_KERNEL" absent
        |>.args args
        |>.isolated
        |>.output
  success (← run #["check", "main.vast"])
  discard <| scratch.write "proof.ndjson" (← read "tests/fixtures/lean_audit/id_prop.ndjson")
  success (← run #["audit-lean", "proof.ndjson"])
  IO.FS.removeFile (installed / "share/vastitas" / kernelBin)
  let rejected ← run #["check", "main.vast"]
  discard <| expectCode rejected "E_BUILD"
  expect! rejected.err.contains "missing executable"

@[test] def cli_rejects_ambiguous_requests_before_host_io : IO Unit := do
  for args in #[
    #["check", "--manifest-path", "missing", "--lib", "lib"],
    #["check", "input", "--mode=fast", "--mode", "official"],
    #["build", "input", "--mode=fast", "--mode=fast", "-o", "missing/out"],
    #["check", "input", "--llvm-preview", "--target-triple", "x"],
    #["check", "input", "--llvm-proof-input", "--expect-function-revision", "rev"],
    #["check", "input", "--print-function-revision", "--print-function-revision"],
    #["audit-lean", "export", "extra"]] do
    let result ← (← cli).args args |>.output
    expect! result.code == some 1, s!"{repr args}"
    expect! result.stdout.isEmpty
    let message ← utf8 result.stderr
    expect! message.startsWith "E_USAGE:", s!"{repr args}: {message}"
    expect! message.contains "Usage:" == (args[0]? != some "audit-lean")

@[test] def cli_preserves_raw_unix_paths_and_rejects_non_utf8_target_text : IO Unit := do
  let scratch ← fixture
  let source := "input-".toUTF8.push 0xff ++ ".vast".toUTF8
  -- Even on filesystems that reject non-UTF-8 names, lossy conversion
  -- would incorrectly open this existing file containing U+FFFD.
  write (scratch.path / "input-\ufffd.vast") "fn main() -> Int { 42 }"
  let missing ← (← kernelCli scratch).arg "check" |>.raw source |>.output
  let refusal := "E_INPUT: cannot read input-".toUTF8
  expect! missing.stderr.extract 0 refusal.size == refusal
  -- macOS refuses such names.
  if !System.Platform.isOSX then
    let library := "lib-".toUTF8.push 0xfe ++ ".vast".toUTF8
    for (name, text) in #[(source, "fn main() -> Int { answer() }"), (library, "fn answer() -> Int { 42 }")] do
      write (scratch.path / "plain") text
      success (← (Command.new "cp").within scratch.path |>.arg "plain" |>.raw name |>.output)
    let check ← (← kernelCli scratch).arg "check"
        |>.raw source
        |>.arg "--lib"
        |>.raw library
        |>.output
    success check
  let invalid ← (← kernelCli scratch).arg "check"
      |>.raw source
      |>.args #["--llvm-preview", "--target-triple"]
      |>.raw source
      |>.args #["--data-layout", "x"]
      |>.output
  expect! invalid.code == some 1
  expect! invalid.err.startsWith "E_USAGE:"

end Vastitas.Test.DriverIssues
