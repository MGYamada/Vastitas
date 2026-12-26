import tests.common

/-! `audit-lean` through the `nanoda_bin` shipped with the pinned Lean toolchain.
Positive and export-rejection cases run the real toolchain checker (located
through `ELAN_HOME` as in CI, or `~/.elan`). Resolution failures use fake
elan homes so they never depend on, or modify, the real installation. -/
namespace Vastitas.Test.InternalLeanAudit

open Lean (Json toJson)
open System (FilePath)

def TOOLCHAIN_DIRECTORY : String := "leanprover--lean4---v4.35.0"

def FIXTURE : IO String := read "tests/fixtures/lean_audit/id_prop.ndjson"

def fixture : IO FilePath := do
  return (← root) / "tests/fixtures/lean_audit/id_prop.ndjson"

def header : IO String := do
  (← FIXTURE).textLines[0]?.must

def temporary : IO FilePath := return (← IO.getEnv "TMPDIR").getD "/tmp"

/-- A path in the temporary directory. What stands there when the test has
ended is removed. -/
def temporaryPath (kind : String) : IO FilePath := do
  let n ← serial.modifyGet fun n => (n, n + 1)
  let path := (← temporary) / s!"vastitas-audit-test-{← IO.Process.getPID}-{n}{kind}"
  Harness.atEnd do
    if ← path.isDir then IO.FS.removeDirAll path else if ← path.pathExists then IO.FS.removeFile path
  return path

def auditCommand (path : FilePath) : IO Command := do
  let mut command := Command.new (← compilerPath)
  command := command.arg "audit-lean" |>.arg path
  return command

def runAudit (path : FilePath) : IO Output := do
  (← auditCommand path).output

def temporaryExport (contents : String) : IO Output := do
  let path ← temporaryPath ".ndjson"
  write path contents
  let output ← runAudit path
  IO.FS.removeFile path
  return output

def export' (lines : Array String) : IO String := do
  return (#[← header] ++ lines).joined "\n"

def accepted (output : Output) : IO String := do
  expect! output.success, s!"unexpected rejection: {repr output}"
  let stdout := output.out
  for required in #[
    "internal-only conditional Lean audit completed (nanoda_bin 0.4.19 from the Lean 4.35.0 toolchain)",
    "commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
    "Result is relative to the supplied environment",
    "NOT authenticated as the standard Lean axioms",
    "nanoda is not the official Lean kernel",
    "NOT official Lean-kernel verification",
    "no Vastitas Core or constitutional acceptance"] do
    expect! stdout.contains required, s!"missing {required.quote}: {stdout}"
  for forbidden in #["kernel_verified", "official_kernel_checked", "audit passed"] do
    expect! !stdout.contains forbidden, stdout
  return stdout

def rejected (output : Output) : IO String := do
  expect! !output.success, s!"unexpected success: {repr output}"
  expect! output.code == some 1, s!"{repr output}"
  expect! output.stdout.isEmpty, s!"{repr output}"
  let stderr := output.err
  expect! stderr.contains "E_LEAN_AUDIT", s!"audit rejection did not reach the driver: {stderr}"
  return stderr

def checkerRejected (output : Output) : IO String := do
  let stderr ← rejected output
  expect! stderr.contains "E_LEAN_AUDIT: nanoda_bin 0.4.19 rejected", stderr
  return stderr

/-- The real elan home, as `audit-lean` resolves it without overrides. -/
def realToolchain : IO FilePath := do
  let home : FilePath ← match (← IO.getEnv "ELAN_HOME").filter (!·.isEmpty) with
    | some home => pure home
    | none => pure ((← (← IO.getEnv "HOME").must : FilePath) / ".elan")
  return home / "toolchains" / TOOLCHAIN_DIRECTORY

/-- A fake elan home whose pinned toolchain contains the given `bin` scripts. -/
structure FakeElan where
  home : FilePath

namespace FakeElan

def bin (elan : FakeElan) : FilePath := elan.home / "toolchains" / TOOLCHAIN_DIRECTORY / "bin"

/-- A fake elan home at `home`. -/
def at' (home : FilePath) (scripts : Array (String × String)) : IO FakeElan := do
  let elan : FakeElan := { home }
  IO.FS.createDirAll elan.bin
  for (name, body) in scripts do executable (elan.bin / name) s!"#!/bin/sh\n{body}\n"
  return elan

def new (scripts : Array (String × String)) : IO FakeElan := do at' (← temporaryPath "-elan") scripts

def audit (elan : FakeElan) (path : FilePath) : IO Output := do
  ((← auditCommand path).env "ELAN_HOME" elan.home).output

end FakeElan

/-- Single-quote a path for a POSIX shell script. -/
def shellQuote (path : FilePath) : String := s!"'{path.toString.replace "\'" "'\\''"}'"

/-- A fake `lean` that delegates to the real pinned one, so the toolchain
identity check passes and only the checker under test differs. -/
def realLean : IO (String × String) := do
  let lean := (← realToolchain) / "bin/lean"
  return ("lean", s!"exec {shellQuote lean} \"$@\"")

/-- A fake checker reporting the pinned identity and otherwise running `body`. -/
def identifiedChecker (body : String) : (String × String) :=
  ("nanoda_bin", s!"if [ \"$1\" = --help ]; then echo 'nanoda_bin 0.4.19'; exit 0; fi\n{body}")

@[test] def checked_export_returns_conditional_receipt_with_checker_identity : IO Unit := do
  let stdout ← accepted (← runAudit (← fixture))
  expect! stdout.contains ": 1 declarations in ", stdout
  let checker ← IO.FS.realPath ((← realToolchain) / "bin/nanoda_bin")
  expect! stdout.contains s!"Checker: {checker}", stdout

@[test] def standard_axiom_names_cannot_authenticate_arbitrary_statements : IO Unit := do
  -- Well-typed but inconsistent assumption: propext : forall P : Prop, P.
  -- It has an allowed name, but is not Lean's propositional extensionality,
  -- and a theorem that every proposition holds checks against it.
  let spoofed ← export'
      #[
        r#"{"in":1,"str":{"pre":0,"str":"propext"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"P"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"everything"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"bvar":0}"#,
        r#"{"ie":2,"forallE":{"binderInfo":"default","body":1,"name":2,"type":0}}"#,
        r#"{"ie":3,"const":{"name":1,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":2,"isUnsafe":false}}"#,
        r#"{"thm":{"name":3,"levelParams":[],"type":2,"value":3}}"#]
  let stdout ← accepted (← temporaryExport spoofed)
  expect! stdout.contains ": 2 declarations in ", stdout
  -- Finding (#539): nanoda compares rendered names, so a single-component
  -- name spelled `Classical.choice` also passes the name policy. The result
  -- stays conditional because no name is authenticated.
  let dotted ← export'
      #[
        r#"{"in":1,"str":{"pre":0,"str":"Classical.choice"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#]
  discard <| accepted (← temporaryExport dotted)

@[test] def invalid_proof_term_is_rejected_with_the_checker_status : IO Unit := do
  -- Replace the identity proof lambda with Prop itself (a wrong type).
  let modified := (← FIXTURE).replaceFirst r#""type":4,"value":6}}"# r#""type":4,"value":0}}"#
  expect! (← FIXTURE) != modified
  let stderr ← checkerRejected (← temporaryExport modified)
  expect! stderr.contains "exit status: 101", stderr

@[test] def unauthorized_axioms_are_hard_errors_even_if_unused : IO Unit := do
  for name in #["NotPermitted", "sorryAx", "Lean.trustCompiler", "Classical.propext"] do
    let input ← export'
        #[
          s!"\{\"in\":1,\"str\":\{\"pre\":0,\"str\":\"{name}\"}}",
          r#"{"ie":0,"sort":0}"#,
          r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#]
    let stderr ← checkerRejected (← temporaryExport input)
    expect! stderr.contains "unpermitted axiom", s!"{name}: {stderr}"

@[test] def spoofed_axiom_environments_are_rejected : IO Unit := do
  -- An unsafe declaration with an allowed name.
  let unsafeAxiom ← export'
      #[
        r#"{"in":1,"str":{"pre":0,"str":"propext"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":true}}"#]
  discard <| checkerRejected (← temporaryExport unsafeAxiom)
  -- Two declarations of one allowed name.
  let axiom' := r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#
  let duplicate ← export'
      #[r#"{"in":1,"str":{"pre":0,"str":"propext"}}"#, r#"{"ie":0,"sort":0}"#, axiom', axiom']
  discard <| checkerRejected (← temporaryExport duplicate)

@[test] def checker_diagnostics_cannot_drive_the_terminal : IO Unit := do
  let input ← export'
      #[
        r#"{"in":1,"str":{"pre":0,"str":"Evil\u001b[2J\u202e"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#]
  let output ← temporaryExport input
  discard <| checkerRejected output
  expect! !output.stderr.toList.contains 0x1b, s!"{repr output}"
  expect! !output.err.contains '\u202e'

/-- The audit shows the path of the export, and the paths of the toolchain that
the environment selects, as the compiler shows every path (#718): it names
a control character by its code point. The names are created in the
temporary directory only. -/
@[test] def audit_paths_cannot_drive_the_terminal : IO Unit := do
  -- Clear the screen, ring the bell, start a forged line, the one-character
  -- control sequence introducer, a tab and a right-to-left override.
  let HOSTILE := "x\x1b[2J\x07\nE_FORGED: \u009b2J\t\u202e"
  let NAMED := "x<U+001B>[2J<U+0007><U+000A>E_FORGED: <U+009B>2J<U+0009><U+202E>"
  let ABSENT := "No such file or directory (os error 2)"
  let shown := fun (path : FilePath) => path.toString.replace HOSTILE NAMED
  -- The failed cases. One run reports all of them, so a run without the
  -- fix shows that every case depends on it. A stream must start with
  -- `start` and hold `lines` lines, and the line feeds that end them must
  -- be its only control characters.
  let mut failures : Array String := #[]
  let case := fun (name : String) (stream : ByteArray) (start : String) (lines : Nat) =>
    let text := Host.lossy stream
    let control := text.any fun ch => ch.isControl && ch != '\n' || ch == '\u202e'
    if control || !text.endsWith "\n" || !text.startsWith start || text.textLines.size != lines then
      #[s!"{name}: expected {start.quote} in {lines} lines, found {text.quote}"]
    else #[]
  -- The export, as the command line gives it.
  let export' ← temporaryPath s!"{HOSTILE}.ndjson"
  let name := shown export'
  let output ← runAudit export'
  discard <| rejected output
  failures := failures ++ case "export absent" output.stderr
      s!"E_LEAN_AUDIT: cannot read {name}: {ABSENT}\n" 1
  IO.FS.createDir export'
  let output ← runAudit export'
  IO.FS.removeDir export'
  discard <| rejected output
  failures := failures ++ case "export directory" output.stderr
      s!"E_LEAN_AUDIT: {name} is a directory, not a Lean export\n" 1
  write export' (← FIXTURE)
  let rejecting ← FakeElan.new #[(← realLean), identifiedChecker "exit 3"]
  let output ← rejecting.audit export'
  discard <| rejected output
  -- The checker wrote no diagnostics, so an empty line follows.
  failures := failures ++ case "export rejected" output.stderr
      s!"E_LEAN_AUDIT: nanoda_bin 0.4.19 rejected {name} (exit status: 3)\n" 2
  let accepting ← FakeElan.new
      #[(← realLean), identifiedChecker "echo 'Checked 1 declarations with no errors'"]
  let output ← accepting.audit export'
  IO.FS.removeFile export'
  let stdout ← accepted output
  let report := (stdout.splitOnce? ": 1 declarations in ").map (·.2)
  failures := failures ++ case "export accepted" (report.getD "").toUTF8 s!"{name}\nChecker: " 4
  -- The toolchain, under the elan home of the environment.
  let home := fun (kind : String) => temporaryPath s!"-{kind}{HOSTILE}"
  let empty ← home "empty"
  IO.FS.createDir empty
  let output ← (← auditCommand (← fixture)).env "ELAN_HOME" empty |>.output
  IO.FS.removeDir empty
  discard <| rejected output
  failures := failures ++ case "toolchain absent" output.stderr
      s!"E_LEAN_AUDIT_CHECKER: the pinned Lean toolchain leanprover/lean4:v4.35.0 is not installed at {shown
          empty}/toolchains/{TOOLCHAIN_DIRECTORY}: {ABSENT}\n" 2
  let file ← home "file"
  IO.FS.createDirAll (file / "toolchains")
  write (file / "toolchains" / TOOLCHAIN_DIRECTORY) ""
  let toolchain ← IO.FS.realPath (file / "toolchains" / TOOLCHAIN_DIRECTORY)
  let output ← (← auditCommand (← fixture)).env "ELAN_HOME" file |>.output
  IO.FS.removeDirAll file
  discard <| rejected output
  failures := failures ++ case "toolchain file" output.stderr
      s!"E_LEAN_AUDIT_CHECKER: {shown toolchain} is not a Lean toolchain directory\n" 1
  -- Each case: the scripts of the toolchain, the start of stderr after the
  -- code, and its number of lines. `BIN` stands for the directory of the
  -- scripts and `HOME` for the toolchain directory that holds it.
  let other := "echo 'Lean (version 0.0.0)'"
  for (kind, scripts, start, lines) in #[
    ("toolchain without lean",
     #[],
     "the pinned Lean toolchain leanprover/lean4:v4.35.0 at HOME provides no lean: ",
     2),
    ("lean failing", #[("lean", "exit 7")], "BIN/lean --version failed (exit status: 7)\n", 2),
    ("lean other", #[("lean", other)], "BIN/lean is not the official Lean ", 1),
    ("checker other",
     #[(← realLean), ("nanoda_bin", "echo other")],
     "BIN/nanoda_bin does not identify as nanoda_bin 0.4.19, ",
     1)] do
    let elan ← FakeElan.at' (← home "elan") scripts
    let bin := shown (← IO.FS.realPath elan.bin)
    let output ← elan.audit (← fixture)
    discard <| rejected output
    let start := (start.replace "BIN" bin).replace "HOME" (← (bin.before? "/bin").must)
    failures := failures ++ case kind output.stderr s!"E_LEAN_AUDIT_CHECKER: {start}" lines
  let unusable ← FakeElan.at' (← home "unusable") #[]
  write (unusable.bin / "lean") ""
  let output ← unusable.audit (← fixture)
  discard <| rejected output
  failures := failures ++ case "lean not executable" output.stderr
      s!"E_LEAN_AUDIT_CHECKER: {shown
          (← IO.FS.realPath unusable.bin)}/lean is not a regular executable file of the pinned toolchain\n"
      1
  expect! failures.isEmpty, s!"{failures.size} failed cases:\n{failures.joined "\n"}"

@[test] def malformed_empty_and_missing_exports_are_rejected : IO Unit := do
  discard <| checkerRejected (← temporaryExport "not-json\n")
  let truncated ← ((← FIXTURE).trimmedEnd.before? "}}").must
  discard <| checkerRejected (← temporaryExport truncated)
  let stderr ← rejected (← temporaryExport (← header))
  expect! stderr.contains "without declarations", stderr
  let stderr ← rejected (← runAudit (← temporaryPath "-missing.ndjson"))
  expect! stderr.contains "E_LEAN_AUDIT: cannot read", stderr
  let stderr ← rejected (← runAudit (← temporary))
  expect! stderr.contains "is a directory", stderr

@[test] def missing_toolchain_or_checker_fails_closed_without_path_fallback : IO Unit := do
  -- An accepting `nanoda_bin` on PATH must never be used.
  let decoy ← FakeElan.new #[identifiedChecker "echo 'Checked 1 declarations with no errors'"]
  let path := s!"{decoy.bin}:/usr/bin:/bin"
  let empty ← temporaryPath "-empty-elan"
  IO.FS.createDir empty
  let output ← (← auditCommand (← fixture)).env "ELAN_HOME" empty |>.env "PATH" path |>.output
  IO.FS.removeDir empty
  let stderr ← rejected output
  expect! stderr.contains
        "E_LEAN_AUDIT_CHECKER: the pinned Lean toolchain leanprover/lean4:v4.35.0 is not installed",
    stderr
  let withoutChecker ← FakeElan.new #[(← realLean)]
  let output ← (← auditCommand (← fixture)).env "ELAN_HOME" withoutChecker.home
      |>.env "PATH" path
      |>.output
  let stderr ← rejected output
  expect! stderr.contains "provides no nanoda_bin", stderr
  expect! stderr.contains "no fallback checker", stderr

@[test] def mismatched_toolchain_or_checker_identity_fails_closed : IO Unit := do
  let accept := "echo 'Checked 1 declarations with no errors'"
  let newer ← FakeElan.new
      #[
        (← realLean),
        ("nanoda_bin", s!"[ \"$1\" = --help ] && echo 'nanoda_bin 0.4.31' && exit 0\n{accept}")]
  let stderr ← rejected (← newer.audit (← fixture))
  expect! stderr.contains "does not identify as nanoda_bin 0.4.19" && stderr.contains "0.4.31",
    stderr
  let olderLean ← FakeElan.new
      #[
        ("lean",
         "echo 'Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'"),
        identifiedChecker accept]
  let stderr ← rejected (← olderLean.audit (← fixture))
  expect! stderr.contains "is not the official Lean 4.35.0 release", stderr
  -- The toolchain's own regular file is required, not a link to elsewhere.
  let linked ← FakeElan.new #[(← realLean)]
  symlink ((← realToolchain) / "bin/nanoda_bin") (linked.bin / "nanoda_bin")
  let stderr ← rejected (← linked.audit (← fixture))
  expect! stderr.contains "not a regular executable file", stderr

@[test] def audit_removes_the_checker_tree_without_following_links : IO Unit := do
  for (tail, succeeds) in #[
    ("echo 'Checked 1 declarations with no errors'", true),
    ("exit 3", false)] do
    let elan ← FakeElan.new #[(← realLean), identifiedChecker s!"set -e
test -f nanoda-config.json
mkdir -p cache/nested
echo leftover > cache/nested/file
ln -s \"$ELAN_HOME\" cache/external
{tail}"]
    let scratch := elan.home / "audit scratch"
    IO.FS.createDir scratch
    let output ← (← auditCommand (← fixture)).env "ELAN_HOME" elan.home
        |>.env "TMPDIR" scratch
        |>.output
    if succeeds then
      discard <| accepted output
    else
      expect! (← checkerRejected output).contains "exit status: 3"
    expect! (← (elan.bin / "nanoda_bin").isFile)
    expect! (← scratch.readDir).isEmpty

@[test] def audit_defaults_to_the_darwin_user_directory_without_tmpdir : IO Unit := do
  unless System.Platform.isOSX do return
  let elan ← FakeElan.new #[(← realLean), identifiedChecker r#"test -f nanoda-config.json || exit 8
test .. -ef "$EXPECTED_PARENT" || exit 9
echo 'Checked 1 declarations with no errors'"#]
  for empty in #[false, true] do
    let mut command ← auditCommand (← fixture)
    let mut lookup := Command.new "/usr/bin/getconf"
    lookup := lookup.arg "DARWIN_USER_TEMP_DIR" |>.without "TMPDIR"
    command := command.without "TMPDIR"
    if empty then
      command := command.env "TMPDIR" ""
      lookup := lookup.env "TMPDIR" ""
    -- Some sandboxes deny the system lookup. Check the final fallback
    -- there, and the Darwin directory on an ordinary macOS host.
    let expected ← lookup.output
    let parent ← if expected.success then utf8 expected.stdout else pure "/tmp"
    discard <| accepted
        (← command.env "ELAN_HOME" elan.home |>.env "EXPECTED_PARENT" parent.trimmedEnd |>.output)

@[test] def checker_uses_upstream_configuration_and_its_report_is_validated : IO Unit := do
  -- Record the configuration the checker receives, then exit with a status
  -- or report chosen by the test.
  let record ← temporaryPath "-config.json"
  let checker := fun (tail : String) =>
    identifiedChecker
        s!"cp \"$1\" {shellQuote record} || exit 9\ntest -f nanoda-config.json || exit 8\n{tail}"
  let elan ← FakeElan.new #[(← realLean), checker "exit 3"]
  let stderr ← rejected (← elan.audit (← fixture))
  expect! stderr.contains "nanoda_bin 0.4.19 rejected", stderr
  expect! stderr.contains "exit status: 3", stderr
  let config ← parseBytes (← IO.FS.readBinFile record)
  IO.FS.removeFile record
  let expected ← Place.of (← parseJson (← read "config/nanoda-internal-audit.json"))
  expected["export_file_path"].set (← fixture).toString
  expect! config == (← expected.get)
  for (tail, message) in #[
    ("exit 0", "unexpected nanoda_bin 0.4.19 success report"),
    ("echo 'Checked 1 declarations with no errors, skipping exported but unpermitted axioms [\"x\"]'",
     "unexpected nanoda_bin 0.4.19 success report"),
    ("echo 'Checked 1 declarations with no errors'; echo warning >&2",
     "reported diagnostics despite success")] do
    let elan ← FakeElan.new #[(← realLean), checker tail]
    let stderr ← rejected (← elan.audit (← fixture))
    expect! stderr.contains message, s!"{tail}: {stderr}"
  discard <| (IO.FS.removeFile record).toBaseIO

@[test] def ordinary_compiler_help_is_unchanged : IO Unit := do
  let output ← (Command.new (← compilerPath)).args #["check", "--help"] |>.output
  expect! output.success
  expect! output.out.contains "vastitas check INPUT.vast"

/-- Open a FIFO for writing. That succeeds only while a reader opens it or holds
it open. Wait at most the given seconds for one, then hold the FIFO open until
standard input ends. The first line of the output is `open` or `no reader`. -/
def fifoWriter := "import errno, os, sys, time
deadline = time.monotonic() + float(sys.argv[2])
while True:
    try:
        os.open(sys.argv[1], os.O_WRONLY | os.O_NONBLOCK)
        break
    except OSError as error:
        if error.errno != errno.ENXIO: raise
    if time.monotonic() >= deadline:
        print('no reader')
        sys.exit()
    time.sleep(0.01)
print('open', flush=True)
sys.stdin.read()"

@[test] def interrupted_audit_terminates_and_reaps_the_checker : IO Unit := do
  for (signal, code) in #[("INT", 130), ("TERM", 143)] do
    let path ← temporaryPath ".fifo"
    fifo path
    let child ← (← auditCommand path).start
    -- The writer opens the FIFO only once the toolchain checker is opening
    -- it. Keep it open without bytes so checking cannot finish by itself, and
    -- signal only the Vastitas process.
    let writer ← IO.Process.spawn {
      cmd := "python3", args := #["-c", fifoWriter, path.toString, "10"], stdin := .piped, stdout := .piped }
    let (input, writer) ← writer.takeStdin
    let line ← writer.stdout.getLine
    expect! line == "open\n", "checker did not open input"
    expect! !(← child.ended)
    sendSignal child.pid signal
    -- No wall-clock bound beyond the watchdog: under load, forwarding and
    -- TERM/KILL escalation both finish well inside it. The checker runs no
    -- Vastitas code, so #564 (4)'s worker signal dispositions no longer apply.
    let output ← child.finish 5000 "audit cancellation exceeded watchdog"
    expect! output.code == some code
    expect! output.err.contains "E_LEAN_AUDIT: audit interrupted"
    -- No FIFO reader may survive Vastitas. A leaked checker would make
    -- this open succeed even though it emits no output.
    expect! (← succeed "python3" #["-c", fifoWriter, path.toString, "0"]) == "no reader\n"
    input.flush
    discard <| writer.kill
    discard <| writer.wait

end Vastitas.Test.InternalLeanAudit
