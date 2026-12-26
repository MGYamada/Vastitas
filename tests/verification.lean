import cli.Identity
import cli.Verification
import tests.common.Probes

/-! The workers and the audit of `cli/Verification` with substitute tools,
substitute oracles, and the proof modules of recorded programs.
`cli/Verification/Tests.lean` and `cli/Tests/Generator.lean` cover the parts
without effects. -/
namespace Vastitas.Test.Verification

open Vastitas.Host
open Vastitas.Host.Verification
open System (FilePath)

private instance : Harness.Shown Json := ⟨Json.render⟩

private def lockFile (home : FilePath) : FilePath := home / ".vastitas" / "proof-slot.lock"

/-- The record and the output of one worker. -/
private def worker (work : FilePath) (name : String) (command : Array String) (limitMs := 30000)
    (modules := #["/one", "/two words"]) : IO (Phase × ByteArray) :=
  let session : Session := ⟨bytes work, "/opt/lean".toUTF8, modules.map String.toUTF8⟩
  session.phase name (command.map String.toUTF8) limitMs

private def shell (work : FilePath) (name script : String) (limitMs := 30000) :
    IO (Phase × ByteArray) :=
  worker work name #["/bin/sh", "-c", script] limitMs

@[test] def a_worker_is_recorded_with_its_output : IO Unit := workspace fun work => do
  let (phase,output) ← shell work "passing" "pwd; read -r line || echo no input; printf diagnostics >&2"
  let expected := s!"{← IO.FS.realPath work}\nno input\n"
  expect! output == expected.toUTF8
  expect! (← IO.FS.readFile (work / "passing.stdout")) == expected
  expect! (← IO.FS.readFile (work / "passing.stderr")) == "diagnostics"
  let record := phase.record
  expect! record.hasFields ["phase", "exit_code", "timed_out", "status", "peak_rss_scope", "peak_rss_bytes",
    "wall_seconds", "user_seconds", "system_seconds"]
  expect! record.get "phase" == .str "passing"
  expect! record.get "exit_code" == .nat 0
  expect! record.get "timed_out" == .bool false
  expect! record.get "status" == .str "passed"
  expect! record.get "peak_rss_scope" ==
    .str "wait4 maximum resident set; not summed concurrent process memory"
  for (key,value) in [("wall_seconds", seconds phase.wallNanos 9), ("user_seconds", seconds phase.userMicros 6),
      ("system_seconds", seconds phase.systemMicros 6)] do expect! record.get key == value
  expect! 0 < phase.wallNanos && phase.wallNanos < 30 * 10 ^ 9
  expect! phase.userMicros < 30 * 10 ^ 6 && phase.systemMicros < 30 * 10 ^ 6
  -- The unit is bytes on every system: a shell needs hundreds of KiB.
  expect! record.get "peak_rss_bytes" == .nat phase.peakRss
  expect! 2 ^ 18 ≤ phase.peakRss && phase.peakRss < 2 ^ 30, toString phase.peakRss

@[test] def a_failure_names_the_phase_and_quotes_its_logs : IO Unit := workspace fun work => do
  for (script,reason) in [("printf ' out '; printf ' err' >&2; exit 3", "err out"), ("exit 3", "exit 3"),
      ("kill -TERM $$", "exit -15")] do
    expect! (← errorOf (shell work "failing" script)) == s!"failing failed: {reason}"
  let long ← errorOf (shell work "long" "yes | head -c 9000 >&2; exit 1")
  expect! long == "long failed: " ++ "\n".intercalate (List.replicate 600 "y")
  expect! (← errorOf (shell work "bytes" "printf '\\377'")) == "bytes output is not UTF-8"
  let missing ← errorOf (worker work "missing" #["/nonexistent/vastitas"])
  expect! missing.startsWith "cannot start missing: ", missing
  IO.FS.createDir (work / "occupied.stdout")
  let occupied ← errorOf (shell work "occupied" "true")
  expect! occupied.startsWith "cannot create the occupied output: ", occupied

@[test] def a_worker_gets_the_lean_variables_once : IO Unit := workspace fun work => do
  let (_,output) ← worker work "env" #["/usr/bin/env"]
  let lines := (lossy output).splitOn "\n"
  for (key,value) in [("LEAN_SYSROOT", "/opt/lean"), ("LEAN_NUM_THREADS", "1"),
      ("LEAN_PATH", "/one:/two words")] do
    expect! lines.filter (·.startsWith s!"{key}=") == [s!"{key}={value}"]
  if let some path ← IO.getEnv "PATH" then expect! lines.contains s!"PATH={path}"
  let split ← errorOf (worker work "split" #["/bin/sh"] (modules := #["/one:two"]))
  expect! split == "a Lean module path contains the path-list separator"

private def descendant := "sleep 30 & echo $! > descendant; wait"

@[test] def a_time_limit_kills_the_worker_group : IO Unit := workspace fun work => do
  let (error,elapsed) ← timed (errorOf (shell work "slow" descendant 500))
  expect! error == "slow failed: wall-time limit exceeded"
  expect! elapsed < 10000, s!"{elapsed} ms"
  expect! ← ended (← pidIn (work / "descendant"))

@[test] def a_signal_kills_the_worker_group_and_starts_no_other : IO Unit := workspace fun work => do
  let (error,elapsed) ← timed <| interruptedIn 500 <| errorOf (shell work "interrupted" descendant 60000)
  expect! error == interruptMessage
  expect! elapsed < 10000, s!"{elapsed} ms"
  expect! ← ended (← pidIn (work / "descendant"))
  let error ← interruptedIn 0 <| errorOf (shell work "late" "touch started" 60000)
  expect! error == interruptMessage
  for name in ["started", "late.stdout"] do expect! !(← (work / name).pathExists)

@[test] def a_signal_after_the_installation_does_not_stop_the_report : IO Unit := workspace fun work => do
  let report := "built program\n".toUTF8
  for (name,cancel) in [("cancelled", true), ("reported", false)] do
    let fd ← Files.openNew (work / name).toString.toUTF8
    let result ← interruptedIn 0 (Files.writeAll fd report cancel).toBaseIO
    Process.close fd
    if cancel then expect! (← errorOf (IO.ofExcept result)) == interruptMessage else IO.ofExcept result
    expect! (← IO.FS.readBinFile (work / name)) == if cancel then ByteArray.empty else report

@[test] def a_finished_worker_leaves_no_process_in_its_group : IO Unit := workspace fun work => do
  discard <| shell work "finished" "sleep 30 >/dev/null 2>&1 & echo $! > descendant"
  expect! ← ended (← pidIn (work / "descendant"))

/-- A worker that passes its memory limit fails like any other. The descendant
that it left dies with its group. -/
@[test] def a_worker_beyond_its_memory_leaves_no_process : IO Unit := workspace fun work => do
  -- The proof workers run `lean -M`, whose allocator reports the excess and
  -- exits. The file names the toolchain where elan has no default one.
  write (work / "lean-toolchain") (← IO.FS.readFile ((← root) / "lean-toolchain"))
  write (work / "Memory.lean") "def grow (n : Nat) : Nat := Id.run do
  let mut a := #[]
  for i in [:n] do a := a.push (i + 2^70)
  return a.size
#eval grow 100000000
"
  let (error,elapsed) ← timed <| errorOf <|
    shell work "bounded" "sleep 30 & echo $! > descendant; exec lean -M 400 Memory.lean" 60000
  expect! error.startsWith "bounded failed: ", error
  expect! error.contains "excessive memory consumption", error
  expect! elapsed < 50000, s!"{elapsed} ms"
  expect! ← ended (← pidIn (work / "descendant"))

/-- Take the lock of `home` without waiting. -/
private def lockIsFree (home : FilePath) : IO Bool := do
  let file ← IO.FS.Handle.mk (lockFile home) .read
  if ← file.tryLock then file.unlock; return true
  return false

@[test] def a_worker_holds_the_inherited_slot : IO Unit := workspace fun work => do
  -- A descendant in a session of its own outlives the worker's group. It
  -- keeps the slot through the descriptor that it inherited.
  write (work / "detach.py") "import os, time
pid = os.fork()
if pid == 0:
    os.setsid()
    time.sleep(30)
else:
    open('descendant', 'w').write(str(pid))
    time.sleep(0.5)
"
  discard <| worker work "detached" #["/usr/bin/env", "python3", "detach.py"]
  let descendant ← pidIn (work / "descendant")
  let free ← lockIsFree work
  discard <| succeed "kill" #["-9", toString descendant]
  expect! !free
  expect! ← ended descendant
  discard <| shell work "after" "true"
  -- A process that another test forks meanwhile holds a copy of the
  -- descriptor until it runs its program.
  let start ← IO.monoMsNow
  while !(← lockIsFree work) do
    expect! (← IO.monoMsNow) < start + 10000
    IO.sleep 10

@[test] def the_slot_is_a_private_singly_linked_file : IO Unit := workspace fun work => do
  let lock := lockFile work
  let run := fun name => shell work name "true"
  discard <| run "first"
  expect! (← stat (bytes lock)).mode &&& 0o777 == 0o600
  IO.FS.hardLink lock (work / "alias")
  expect! (← errorOf (run "linked")) == "invalid compiler-proof worker lock"
  IO.FS.removeFile lock
  symlink (work / "alias") lock
  let error ← errorOf (run "redirected")
  expect! error.startsWith "cannot start a proof worker: ", error
  for name in ["linked.stdout", "redirected.stdout"] do expect! !(← (work / name).pathExists)

@[test] def the_slot_directory_is_private_and_not_redirected : IO Unit := workspace fun work => do
  let slot := work / ".vastitas"
  let other := work / "other"
  IO.FS.createDir other
  chmod other "700"
  symlink other slot
  discard <| errorOf (shell work "redirected" "true")
  expect! !(← (other / "proof-slot.lock").pathExists)
  IO.FS.removeFile slot
  IO.FS.createDir slot
  chmod slot "755"
  discard <| errorOf (shell work "shared" "true")
  expect! !(← (slot / "proof-slot.lock").pathExists)

private def advice := "; proof workers need a private writable .vastitas directory in the account home; " ++
  "HOME and TMPDIR do not move it"

/-- A user without an account entry, as under `docker run --user` (#1189). -/
@[test] def a_missing_account_entry_is_named_and_starts_no_worker : IO Unit := scratch "test" fun work => do
  let error ← withHome "" <| errorOf (shell work "missing" "true")
  -- The test made the directory, so its owner is the user of the test.
  expect! error == "cannot start a proof worker: cannot find the account home of the compiler-proof " ++
    s!"worker lock: user ID {(← stat (bytes work)).uid} has no account entry{advice}"
  expect! !(← (work / "missing.stdout").pathExists)

/-- A read-only account home, as in a container without a user directory
(#1153): the error names the lock once, says what it needs, and creates no lock
in another place. -/
@[test] def an_unwritable_home_is_named_with_its_lock : IO Unit := scratch "test" fun work => do
  -- The superuser of a container writes to every directory: use a home that
  -- does not exist as well.
  let closed := work / "sealed"
  IO.FS.createDir closed
  chmod closed "500"
  let writable := (← (IO.FS.writeFile (closed / "probe") "").toBaseIO) matches .ok _
  for home in [work / "absent"] ++ (if writable then [] else [closed]) do
    let error ← withHome home <| errorOf (shell work "homeless" "true")
    expect! error.startsWith
      s!"cannot start a proof worker: cannot open the compiler-proof worker lock {lockFile home}: ", error
    expect! (error.splitOn "worker lock").length == 2, error
    expect! error.endsWith advice, error
    expect! !(← (home / ".vastitas").pathExists)

/-! ## The oracle -/

private def kernelFiles := #["Main.lean", "VastitasKernel/Core.lean"]

private def library (package : FilePath) : FilePath := package / ".lake" / "build" / "lib" / "lean"

/-- A checkout in `root` with a built oracle whose kernel sources have the
given texts, and their digest. -/
private def checkout (root : FilePath) (texts : Array String) : IO String := do
  for (package,module) in [("lean", "VastitasOracle/Capture"), ("lean-kernel", "VastitasKernel/ExactModelSource")] do
    write (library (root / package) / s!"{module}.olean") ""
  for (name,text) in kernelFiles.zip texts do write (root / "lean-kernel" / name) text
  return Identity.digest ((kernelFiles.zip texts).map fun (name,text) => (name, text.toUTF8))

/-- The compiled modules that the proofs import, with this value of
`VASTITAS_ORACLE_ROOT` and this directory beside the compiler's sources. -/
private def oracle (selected default : FilePath) (digest : String) : IO (Array String) := do
  let found ← withVariables [("VASTITAS_ORACLE_ROOT", selected)] <|
    locatedOracle ⟨bytes default, "unread", kernelFiles.map String.toUTF8, digest⟩
  return #[lossy found.library, lossy found.kernel]

/-- The proofs import the kernel library beside the oracle, which the oracle's
own modules were compiled with. No installation has to contain it (#1179). -/
@[test] def the_oracle_brings_its_own_kernel_library : IO Unit := scratch "test" fun root => do
  let here := root / "here"
  let other := root / "two words"
  let texts := #["import VastitasKernel.Core", "-- é"]
  let digest ← checkout here texts
  expect! (← checkout other texts) == digest
  let libraries := fun (root : FilePath) => ["lean", "lean-kernel"].toArray.map fun (name : String) => (library (root / name)).toString
  expect! (← oracle "" (here / "lean") digest) == libraries here
  expect! (← oracle (other / "lean") (here / "lean") digest) == libraries other
  symlink (other / "lean") (root / "link")
  expect! (← oracle (root / "link") (here / "lean") digest) == libraries other

/-- `scripts/test_package_source.py` expects the same digest of the same files.
The runs of the verification modes compare it with that of the Lean macro. -/
@[test] def the_oracle_digest_covers_every_lean_file_of_both_packages : IO Unit := scratch "test" fun root => do
  for (name,text) in [
      ("lean-kernel/VastitasKernel/A/B.lean", "é"), ("lean-kernel/VastitasKernel/A.lean", ""),
      ("lean-kernel/VastitasKernel/A.txt", "ignored"), ("lean-kernel/Main.lean", "ignored"),
      ("lean-kernel/compiler-limits.json", "{}"), ("lean/VastitasOracle/Capture.lean", "x\n"),
      ("lean/VastitasOracle.lean", "ignored")] do write (root / name) text
  let digest := return Identity.digest (← Identity.oracleInputs root)
  expect! (← digest) == "59d080b8edc00678"
  write (root / "lean/VastitasOracle/Capture.lean") "x"
  expect! (← digest) != "59d080b8edc00678"

@[test] def an_unusable_oracle_is_named_with_its_remedy : IO Unit := scratch "test" fun root => do
  let lean := root / "lean"
  let absent := root / "build machine" / "lean"
  -- The directory of the machine that built the compiler says nothing.
  let text ← errorOf (oracle "" absent "")
  expect! text.contains "set VASTITAS_ORACLE_ROOT", text
  expect! !text.contains "build machine", text
  let text ← errorOf (oracle absent root "")
  expect! text.startsWith s!"cannot locate the proof oracle {absent} of VASTITAS_ORACLE_ROOT: ", text
  let digest ← checkout root #["one", "two"]
  let build := s!"is not built; run `lake -d {lean} build VastitasOracle.Capture`"
  let kernel := s!"the kernel library {root / "lean-kernel"} of the proof oracle"
  let other := s!"{kernel} belongs to another version than this compiler; set VASTITAS_ORACLE_ROOT to the " ++
    "`lean` directory of a full checkout of the same version"
  let find := oracle lean absent
  discard <| find digest
  expect! (← errorOf (find "0123456789abcdef")) == other
  let source := root / "lean-kernel" / "Main.lean"
  write source "One"
  expect! (← errorOf (find digest)) == other
  IO.FS.removeFile source
  expect! (← errorOf (find digest)) == other
  -- Each missing library has its own message, before any proof worker.
  IO.FS.removeDirAll (library (root / "lean-kernel"))
  expect! (← errorOf (find digest)) == s!"{kernel} {build}"
  IO.FS.removeDirAll (library lean)
  expect! (← errorOf (find digest)) == s!"the proof oracle {lean} {build}"

/-! ## The toolchain -/

private def version := "Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit " ++
  "eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)"

private def toolchainIn (elan : FilePath) : FilePath :=
  elan / "toolchains" / "leanprover--lean4---v4.35.0"

/-- The pinned toolchain with these values of `ELAN_HOME` and `HOME`. -/
private def located (elan home : FilePath) (mode : Mode) : IO String :=
  lossy <$> withVariables [("ELAN_HOME", elan), ("HOME", home)] (pinned mode)

/-- The pinned toolchain in the substitute elan home `elan`. -/
private def found (elan : FilePath) (mode : Mode) : IO String := located elan "" mode

private def tool (path : FilePath) (script : String) : IO Unit := executable path s!"#!/bin/sh\n{script}\n"

/-- An elan home whose tools print the given identities. -/
private def installation (root : FilePath) (version help : String) : IO FilePath := do
  let elan := root / "elan"
  let bin := toolchainIn elan / "bin"
  tool (bin / "lean") s!"[ \"$*\" = --version ] && printf '%s\\n' '{version}'"
  tool (bin / "leanexport") "exit 0"
  tool (bin / "leanchecker") "exit 0"
  tool (bin / "nanoda_bin") s!"[ \"$*\" = --help ] && printf '{help}'"
  return elan

@[test] def the_pinned_toolchain_has_its_own_tools : IO Unit := scratch "test" fun root => do
  let elan ← installation root version "nanoda_bin 0.4.19\\n\\nhelp\\n"
  let toolchain := toolchainIn elan
  let prefix_ := toolchain.toString
  expect! (← found elan .fast) == prefix_
  expect! (← found elan .official) == prefix_
  let checker := toolchain / "bin" / "leanchecker"
  let missing := "missing pinned toolchain binary"
  chmod checker "644"
  expect! (← errorOf (found elan .official)) == missing
  expect! (← found elan .fast) == prefix_
  -- A link may resolve only within the directory of the tools.
  IO.FS.removeFile checker
  symlink "/bin/sh" checker
  expect! (← errorOf (found elan .official)) == missing
  IO.FS.removeFile checker
  symlink "leanexport" checker
  expect! (← found elan .official) == prefix_
  IO.FS.removeFile checker
  let error ← errorOf (found elan .official)
  expect! error.startsWith "cannot resolve the pinned toolchain's leanchecker: ", error
  let error ← errorOf (found (root / "absent") .fast)
  expect! error.startsWith "cannot resolve the pinned Lean toolchain: ", error

@[test] def an_empty_variable_does_not_locate_the_toolchain : IO Unit := scratch "test" fun root => do
  let elan ← installation root version ""
  let prefix_ := (toolchainIn elan).toString
  let home := root / "home"
  IO.FS.createDir home
  symlink elan (home / ".elan")
  withHome root do
    expect! (← located elan root .official) == prefix_
    expect! (← located "" home .official) == prefix_
    -- The home of the account is the last resort.
    discard <| errorOf (located "" "" .official)
  expect! (← withHome home (located "" "" .official)) == prefix_
  expect! (← withHome "" (errorOf (located "" "" .official))) ==
    "cannot locate the pinned Lean toolchain: neither ELAN_HOME nor a home directory is set"

@[test] def the_pinned_tools_have_their_identities : IO Unit := scratch "test" fun root => do
  let elan ← installation root (version.replace "4.35.0" "4.36.0") "nanoda_bin 0.4.19\\n"
  expect! (← errorOf (found elan .official)) == "unexpected Lean identity"
  discard <| installation root version "nanoda_bin 0.4.20\\n"
  discard <| found elan .official
  let unexpected := "unexpected nanoda identity"
  expect! (← errorOf (found elan .fast)) == unexpected
  let bin := toolchainIn elan / "bin"
  -- The line may come from standard error, but not from a failed command or
  -- beside output without a bound.
  tool (bin / "nanoda_bin") "printf 'nanoda_bin 0.4.19\\n' >&2"
  discard <| found elan .fast
  for script in ["echo 'nanoda_bin 0.4.19'; exit 2", "yes | head -c 2000000; echo 'nanoda_bin 0.4.19'",
      "echo 'nanoda_bin 0.4.19'; yes | head -c 2000000 >&2"] do
    tool (bin / "nanoda_bin") script
    expect! (← errorOf (found elan .fast)) == unexpected
  tool (bin / "lean") "exit 4"
  expect! (← errorOf (found elan .official)) == "lean --version failed with exit code 4"

@[test] def a_hanging_identity_probe_is_killed_at_its_limit : IO Unit := scratch "test" fun root => do
  let elan ← installation root version ""
  let descendant := root / "descendant"
  tool (toolchainIn elan / "bin" / "lean") s!"sleep 60 & echo $! > '{descendant}'; wait"
  let (error,elapsed) ← timed (errorOf (found elan .official))
  expect! error == "lean --version timed out after 10 seconds"
  expect! elapsed < 20000, s!"{elapsed} ms"
  expect! ← ended (← pidIn descendant)

/-! ## The audit

The next name and expression indices after the standard export, and the number
of its records. -/

private def name := 40
private def expr := 171
private def records := 225

private def named (id : Nat) (text : String) (parent := 0) : String :=
  s!"\{\"in\":{id},\"str\":\{\"pre\":{parent},\"str\":\"{text}\"}}\n"

private def constant (id name : Nat) : String := s!"\{\"ie\":{id},\"const\":\{\"name\":{name},\"us\":[]}}\n"

private def definition (name : Nat) : String :=
  s!"\{\"def\":\{\"name\":{name},\"type\":0,\"value\":0,\"levelParams\":[],\"hints\":\"abbrev\"," ++
  s!"\"safety\":\"safe\",\"all\":[{name}]}}\n"

/-- The proof `VastitasProof.checked` of the goal, whose names start at `first`. -/
private def proofRecords (first : Nat) : String :=
  named first "VastitasProof" ++ named (first + 1) "checked" first ++ constant (expr + 1) name ++
  s!"\{\"thm\":\{\"name\":{first + 1},\"type\":{expr + 1},\"value\":0,\"levelParams\":[],\"all\":[{first + 1}]}}\n"

private def standardText := lossy standard
private def incomplete := standardText ++ named name "Goal" ++ named (name + 1) "Missing" ++
  constant expr (name + 1) ++ definition name
private def authority := incomplete ++ definition (name + 1)
/-- The authority with the proof of its goal. -/
private def certificate := authority ++ proofRecords (name + 2)

/-- The `leanexport` of a substitute toolchain. It prints one fixture for the
standard axioms, one for the first authority pass, one for a pass with the root
`«Missing»`, and one for the certificate. -/
private def exporter (toolchain : FilePath) : String := s!"cd '{toolchain}' || exit 8
[ \"$LEAN_NUM_THREADS\" = 1 ] || exit 7
case \"$*\" in
'Init -- propext Classical.choice Quot.sound')
  [ \"$LEAN_PATH\" = '{toolchain / "lib" / "lean"}' ] || exit 6
  exec cat standard;;
'Module -- Goal') exec cat incomplete;;
'Module -- Goal «Missing»') exec cat authority;;
'Certificate -- Goal «Missing» VastitasProof.checked') exec cat certificate;;
*) echo \"unexpected $*\" >&2; exit 5;;
esac"

private structure Substitute where
  root : FilePath
  toolchain := root / "toolchain"
  work := root / "work"

private def Substitute.fixture (s : Substitute) (name : String) (data : ByteArray) : IO Unit :=
  IO.FS.writeBinFile (s.toolchain / name) data

private def Substitute.tool (s : Substitute) (name script : String) : IO Unit :=
  Verification.tool (s.toolchain / "bin" / name) script

private def Substitute.create (root : FilePath) : IO Substitute := do
  let s : Substitute := { root }
  IO.FS.createDirAll (s.toolchain / "bin")
  IO.FS.createDir s.work
  for (name,text) in [("standard", standardText), ("incomplete", incomplete), ("authority", authority),
      ("certificate", certificate)] do s.fixture name text.toUTF8
  s.tool "leanexport" (exporter s.toolchain)
  s.tool "nanoda_bin" "printf 'Checked 19 declarations with no errors\\n'"
  s.tool "leanchecker" "[ \"$1\" = --from-export ] && [ -f \"$2\" ] || exit 9
echo 'Lean default kernel accepts the solution'"
  return s

private def Substitute.audit (s : Substitute) (mode : Mode) : IO Report :=
  Verification.audit mode ⟨bytes s.work, bytes s.toolchain, #[bytes s.work]⟩ "Module" #["Goal"] "Goal"
    "VastitasProof.checked"

/-- The SHA-256 of a file, from another implementation. -/
private def sha256 (path : FilePath) : IO Json := do
  let text ← succeed "python3" #["-c",
    "import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], 'rb').read()).hexdigest())", path.toString]
  return .str text.trimAscii.toString

private def phases : Json → List (Option String)
  | .arr phases => phases.toList.map fun phase => (phase.get "phase").str?
  | _ => []

@[test] def an_audit_exports_seals_and_replays_the_proof : IO Unit := do
  for (mode,replay,field,value) in [(Mode.fast, "nanoda", "checked_declarations", Json.nat 19),
      (.official, "official_export", "official_replay", .bool true)] do
    workspace fun root => do
      let s ← Substitute.create root
      let work := s.work
      -- Three names of two files, a link and a nested file.
      write (work / "a") "abc"
      IO.FS.hardLink (work / "a") (work / "b")
      write (work / "c") "12345"
      symlink (work / "c") (work / "d")
      write (work / "nested" / "e") "ignored"
      let report ← s.audit mode
      expect! phases (.arr report.phases) == [some "export_proof", some replay]
      let fields := Json.obj report.fields
      expect! fields.hasFields ["standard_environment", "authority_closure", "certificate",
        "private_file_bytes_at_seal", "exported_declarations", field]
      expect! fields.get field == value
      expect! fields.get "standard_environment" == .obj #[("bytes", .nat standard.size),
        ("records", .nat records), ("sha256", ← sha256 (s.toolchain / "standard"))]
      expect! (← IO.FS.readFile (work / "sealed.ndjson")) == certificate
      let size := certificate.utf8ByteSize
      expect! fields.get "certificate" == .obj #[("bytes", .nat size),
        ("sha256", ← sha256 (s.toolchain / "certificate"))]
      expect! fields.get "exported_declarations" == .nat 19
      let closure := fields.get "authority_closure"
      expect! phases (closure.get "export_measurements") == [some "export_boxed_0", some "export_boxed_1"]
      let expected := [("records", Json.nat (records + 5)), ("expressions", .nat (expr + 1)),
        ("declarations", .nat 18),
        ("standard_axioms", .arr #[.str "Classical.choice", .str "Quot.sound", .str "propext"]),
        ("closed_references", .nat 10), ("additional_roots", .nat 1), ("export_passes", .nat 2),
        ("bytes", .nat authority.utf8ByteSize)]
      for (key,value) in expected do expect! (key, closure.get key).2 == value
      expect! closure.hasFields ("export_measurements" :: expected.map Prod.fst)
      -- The worker copies are gone. At the seal they were the certificate
      -- twice, once also under its sealed name. The logs were empty.
      for name in ["authority.ndjson", "generated.ndjson"] do expect! !(← (work / name).pathExists)
      expect! fields.get "private_file_bytes_at_seal" == .nat (2 * size + 3 + 5)
      if mode == .fast then
        let policy ← IO.ofExcept (Json.parse (← IO.FS.readFile (work / "nanoda.json")))
        expect! policy.get "export_file_path" == .str (work / "sealed.ndjson").toString

/-- The audit reads each record once. A copy of its tables for each name or
declaration would take minutes for this export. -/
@[test] def an_audit_takes_time_linear_in_the_records : IO Unit := workspace fun root => do
  let count := 200000
  let s ← Substitute.create root
  -- Two unused names keep the indices of the certificate.
  let mut text := authority ++ named (name + 2) "unused" ++ named (name + 3) "unused2"
  for index in [0:count] do
    let name := name + 4 + index
    text := text ++ named name s!"n{index}" ++ definition name
  s.fixture "authority" text.toUTF8
  s.fixture "certificate" (text ++ proofRecords (name + 4 + count)).toUTF8
  s.tool "nanoda_bin" s!"printf 'Checked {count + 19} declarations with no errors\\n'"
  let (report,elapsed) ← timed (s.audit .fast)
  expect! (Json.obj report.fields).get "exported_declarations" == .nat (count + 19)
  expect! elapsed < 20000, s!"{elapsed} ms"

/-- Run the audit with one part of the toolchain changed and give the error to
`check`, before the files are removed. -/
private def broken (mode : Mode) (change : Substitute → IO Unit)
    (check : String → Substitute → IO Unit) : IO Unit := workspace fun root => do
  let s ← Substitute.create root
  change s
  check (← errorOf (discard <| s.audit mode)) s

private def flip (data : ByteArray) (index : Nat) : ByteArray := data.set! index (data[index]! ^^^ 1)

@[test] def the_standard_axioms_must_be_the_pinned_bytes : IO Unit := do
  let changed := "pinned Init axiom environment changed"
  for data in [flip standard 100, standard.push 10, standard.extract 1 standard.size] do
    broken .fast (·.fixture "standard" data) fun error _ => expect! error == changed
  broken .fast (fun s => s.tool "leanexport" s!"echo warning >&2\n{exporter s.toolchain}") fun error _ =>
    expect! error == changed
  broken .fast (·.tool "leanexport" "echo 'unknown package Init' >&2\nexit 1") fun error _ =>
    expect! error == "standard axiom export failed: unknown package Init\n"

@[test] def the_authority_export_must_be_complete : IO Unit := do
  -- An exporter that never emits a requested root.
  broken .fast (·.fixture "authority" incomplete.toUTF8) fun error _ =>
    expect! error == "pinned exporter did not emit a requested declaration"
  let failed := "failed or oversized authority export for boxed"
  broken .fast (fun s => IO.FS.removeFile (s.toolchain / "incomplete")) fun error _ => expect! error == failed
  -- A sparse image beyond 1 GiB is rejected without being read.
  broken .fast (fun s => s.tool "leanexport" <| "case \"$1\" in Module) python3 -c 'import sys; " ++
      s!"open(sys.argv[1], \"r+b\").truncate(2**30 + 1)' '{s.work / "authority.ndjson"}'; exit;; esac\n" ++
      exporter s.toolchain) fun error _ => expect! error == failed

@[test] def only_an_extension_of_the_authority_is_sealed : IO Unit := do
  let differs := "declaration environment differs from current input"
  let base := authority.utf8ByteSize
  let whole := certificate.toUTF8
  for (data,expected) in [(flip whole (base - 2), differs),
      (whole.extract 0 (base - 1), s!"{differs}: incomplete prefix"),
      (whole.extract 0 base, "expected a certificate with a proof suffix")] do
    broken .fast (·.fixture "certificate" data) fun error s => do
      expect! error == expected
      expect! !(← (s.work / "sealed.ndjson").pathExists)
  -- A pipe in place of the candidate neither blocks nor counts as a file.
  let pipe := fun (s : Substitute) =>
    let generated := s.work / "generated.ndjson"
    s.tool "leanexport" <| s!"case \"$1\" in Certificate) rm '{generated}' && mkfifo '{generated}'; exit;; esac\n" ++
      exporter s.toolchain
  broken .fast pipe fun error _ =>
    expect! error == "expected bounded regular certificate with a proof suffix"
  -- A failure after the comparison restores the image of the authority.
  broken .fast (fun s => write (s.work / "sealed.ndjson") "occupied") fun error s => do
    expect! error.startsWith "cannot link the sealed certificate: ", error
    expect! (← IO.FS.readFile (s.work / "authority.ndjson")) == authority

@[test] def a_foreign_suffix_is_rejected_before_the_replay : IO Unit :=
  broken .fast (·.fixture "certificate" (certificate ++ definition (name + 2)).toUTF8) fun error s => do
    expect! error == "unexpected declaration or proof subject after authority"
    expect! !(← (s.work / "nanoda.stdout").pathExists)

@[test] def a_replay_must_confirm_every_declaration : IO Unit := do
  let ok := "printf 'Checked 19 declarations with no errors\\n'"
  for script in ["printf 'Checked 18 declarations with no errors\\n'", "true", s!"{ok}; echo warning >&2",
      -- White space beyond the limit of the log.
      s!"{ok}; head -c 1048577 /dev/zero | tr '\\0' ' ' >&2"] do
    broken .fast (·.tool "nanoda_bin" script) fun error _ =>
      expect! error == "nanoda did not confirm the complete declaration count"
  broken .fast (·.tool "nanoda_bin" "echo bad >&2; exit 1") fun error _ => expect! error == "nanoda failed: bad"
  for script in ["true", "echo 'Lean default kernel accepts the solution'; echo note >&2"] do
    broken .official (·.tool "leanchecker" script) fun error _ =>
      expect! error == "missing official replay of the complete export"

/-- Fast replay checks declarations in succession. Only on macOS the cache of
large allocations is off (#1069), and the soft stack limit is 48 MiB. -/
@[test] def the_fast_checker_runs_with_its_own_limits : IO Unit := do
  let script := "echo \"cache=$MallocLargeCache stack=$(ulimit -S -s)\" >&2; exit 1"
  let cache := if System.Platform.isOSX then "0" else ""
  broken .fast (·.tool "nanoda_bin" script) fun error _ =>
    expect! error == s!"nanoda failed: cache={cache} stack=49152"

/-! ## The proof modules -/

private def text (j : Json) : IO String := do
  let some text := j.str? | throw <| IO.userError s!"expected a text, got {j.render}"
  return text

private def items : Json → Array Json
  | .arr items => items
  | _ => #[]

/-- Use a recorded program of `tests/fixtures/verification` in a private
directory. -/
private def recorded (name : String) (use : FilePath → Json → IO Unit) : IO Unit := scratch "test" fun work => do
  let file := (← root) / "tests" / "fixtures" / "verification" / s!"{name}.json"
  let fixture ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  write (work / "proof-input.json") (← text (fixture.get "publication"))
  use work fixture

private def inputsOf (work : FilePath) (package : Bool) : IO ProofInputs := do
  proofInputs (bytes work) (← publication (bytes work)) package

private def proofOf (work : FilePath) (fixture : Json) (package : Bool) : IO Proof := do
  let word := fun key => text (fixture.get key)
  proofModules (bytes work) (← publication (bytes work)) (← IO.ofExcept (Json.parse (← word "model")))
    (← word "target_triple") (← word "data_layout") package

/-- Consecutive groups of four modules. -/
private def batchesOf (modules : Array (String × String)) : Array (Array (String × String)) :=
  (Array.range ((modules.size + 3) / 4)).map fun i => modules.extract (4 * i) (4 * i + 4)

/-- The capture worker reads copies of the traced files, and the generator
reads its traces. `cli/Tests/Generator.lean` compares every generated module. -/
@[test] def the_proof_modules_are_files_of_the_private_directory : IO Unit := do
  for (name,copies) in [("source-dependency", #["manifest1", "manifest2"]), ("source-scanned-single", #["scan1"])] do
    recorded name fun work fixture => do
      let package := fixture.get "manifest" == .bool true
      let files := items ((fixture.get "physical_inputs").get "files")
      let mut traced := #[]
      for (file,stem) in files.zip copies do
        let trace := s!"{stem}.jsonl"
        let arguments := if package then #[s!"{stem}.toml", trace]
          else #["scan", s!"{stem}.txt", (file.get "offset").render, trace]
        traced := traced.push (traced.size + 1, (← text (file.get "text")).utf8ByteSize, arguments)
      let inputs ← inputsOf work package
      expect! inputs.physical == files.size
      expect! !inputs.request
      expect! inputs.traced.map (fun t => (t.number, t.size, t.arguments)) == traced
      let (extension,traces) := if package then ("toml", "manifest_traces") else ("txt", "scan_traces")
      for ((file,stem),trace) in (files.zip copies).zip (items (fixture.get traces)) do
        expect! (← IO.FS.readFile (work / s!"{stem}.{extension}")) == (← text (file.get "text"))
        expect! (items trace)[0]! == file.get "name"
        write (work / s!"{stem}.jsonl") (← text (items trace)[1]!)
      let proof ← proofOf work fixture package
      let rows := #["modules", "helper_modules", "program_modules"].flatMap fun key => items (fixture.get key)
      let modules ← rows.mapM fun row => do
        let row := items row
        return (← text row[row.size - 2]!, ← text row[row.size - 1]!)
      let batches := batchesOf modules
      expect! proof.batches == batches.map (·.back!.1)
      expect! proof.module == "SourceProgram"
      expect! proof.roots.back? == some "VastitasProof.sourceObligation"
      for (batch,modules) in proof.batches.zip batches do
        let bodies := modules.map fun (_,text) =>
          let lines := (text.splitOn "\n").filter fun line => !line.startsWith "import "
          let body := "\n".intercalate lines
          s!"section\n{if body.endsWith "\n" then body else body ++ "\n"}end\n"
        expect! (← IO.FS.readFile (work / s!"{batch}.lean")).endsWith (String.join bodies.toList), s!"{name}: {batch}"
      expect! (← IO.FS.readFile (work / "Certificate.lean")) == (← text ((fixture.get "certificate").get "text"))
      -- No file of the directory is replaced.
      for action in [discard <| proofOf work fixture package, discard <| inputsOf work package] do
        let error ← errorOf action
        expect! error.startsWith "cannot write ", error

@[test] def an_incomplete_publication_has_no_proof_inputs : IO Unit := recorded "storage-payloads" fun work _ => do
  let input := work / "proof-input.json"
  let .obj fields ← IO.ofExcept (Json.parse (← IO.FS.readFile input)) | throw <| IO.userError "expected an object"
  write input (Json.obj (fields.map fun (key,value) => (key, if key == "revision" then .obj #[] else value))).render
  discard <| errorOf (discard <| inputsOf work true)
  expect! (← work.readDir).size == 1
  IO.FS.removeFile input
  let error ← errorOf (discard <| inputsOf work true)
  expect! error.startsWith "cannot read the proof input", error

end Vastitas.Test.Verification
