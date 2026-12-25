//! Runs the workers and the audit of `cli/Verification` with substitute
//! tools, locates substitute oracles, and writes the proof modules of recorded
//! programs.
//! `cli/Verification/Tests.lean` and `cli/Tests/Generator.lean` cover the parts
//! without effects.
use crate::driver::PrivateDirectory;
use crate::host;
#[path = "runtime_inputs.rs"]
#[allow(dead_code)]
mod runtime_inputs;
use nix::errno::Errno;
use nix::sys::signal::{Signal, kill};
use nix::unistd::Pid;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::ffi::CString;
use std::fmt::Write as _;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

const STANDARD: &[u8] = include_bytes!("../config/lean-4.35.0-standard-axioms.ndjson");
const LOCK: &str = ".vastitas/proof-slot.lock";

unsafe extern "C" {
    fn vhost_test_home(path: *const std::ffi::c_char);
    fn vhost_test_interrupt(delay_ms: i64);
    fn vhost_test_oracle(root: *const std::ffi::c_char);
    fn vhost_test_variables(elan: *const std::ffi::c_char, home: *const std::ffi::c_char);
}

/// A private directory that is also the account home of this test thread, so
/// that no test waits for a real proof worker.
struct Workspace {
    directory: PrivateDirectory,
    home: CString,
}

impl Workspace {
    fn new() -> Self {
        let directory = PrivateDirectory::create("E_TEST", "test directory").unwrap();
        let home = directory.0.clone();
        let mut workspace = Self {
            directory,
            home: CString::default(),
        };
        workspace.move_home(&home);
        workspace
    }

    fn move_home(&mut self, home: &Path) {
        let home = CString::new(home.as_os_str().as_bytes()).unwrap();
        // SAFETY: the override is local to this test thread. This value owns
        // the string until the next call, and its drop withdraws the override.
        unsafe { vhost_test_home(home.as_ptr()) };
        self.home = home;
    }

    fn path(&self) -> &Path {
        &self.directory.0
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        // SAFETY: both overrides are local to this test thread.
        unsafe {
            vhost_test_home(std::ptr::null());
            vhost_test_interrupt(-1);
        }
    }
}

/// Simulate a signal to the compiler on this test thread, `delay` from now.
fn interrupted_in<T>(delay: Duration, run: impl FnOnce() -> T) -> T {
    // SAFETY: the override is local to this test thread.
    unsafe { vhost_test_interrupt(delay.as_millis() as i64) };
    let result = run();
    unsafe { vhost_test_interrupt(-1) };
    result
}

/// Install an executable script. A copying child writes it, so this process
/// never holds a writable descriptor of a file that a concurrently started
/// child could keep open while it is executed (`ETXTBSY`).
fn executable(path: &Path, script: &str) {
    let source = path.with_extension("source");
    fs::write(&source, script).unwrap();
    let _ = fs::remove_file(path);
    let copied = Command::new("cp").arg(&source).arg(path).status().unwrap();
    assert!(copied.success());
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    fs::remove_file(source).unwrap();
}

/// The record and the output of one worker.
fn worker(
    work: &Path,
    name: &str,
    command: &[&str],
    limit_ms: u64,
) -> Result<(Value, Vec<u8>), String> {
    let command: Vec<&[u8]> = command.iter().map(|word| word.as_bytes()).collect();
    let reply = host::worker(
        work.as_os_str().as_bytes(),
        b"/opt/lean",
        &[b"/one", b"/two words"],
        name.as_bytes(),
        &command,
        limit_ms,
    )?;
    Ok((
        serde_json::from_slice(reply.data()).unwrap(),
        reply.extra().to_vec(),
    ))
}

fn shell(work: &Path, name: &str, script: &str, limit_ms: u64) -> Result<(Value, Vec<u8>), String> {
    worker(work, name, &["/bin/sh", "-c", script], limit_ms)
}

/// Whether the process is gone or a zombie, within a few seconds.
fn ended(pid: i32) -> bool {
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        if kill(Pid::from_raw(pid), None) == Err(Errno::ESRCH) {
            return true;
        }
        let stat = fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
        if stat
            .rsplit_once(") ")
            .is_some_and(|(_, rest)| rest.starts_with('Z'))
        {
            return true;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    false
}

fn pid_in(path: &Path) -> i32 {
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        if let Ok(text) = fs::read_to_string(path)
            && let Ok(pid) = text.trim().parse()
        {
            return pid;
        }
        assert!(Instant::now() < deadline, "no PID in {}", path.display());
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn a_worker_is_recorded_with_its_output() {
    let workspace = Workspace::new();
    let work = workspace.path();
    let (record, output) = shell(
        work,
        "passing",
        "pwd; read -r line || echo no input; printf diagnostics >&2",
        30_000,
    )
    .unwrap();
    let expected = format!("{}\nno input\n", work.canonicalize().unwrap().display());
    assert_eq!(String::from_utf8(output).unwrap(), expected);
    assert_eq!(
        fs::read(work.join("passing.stdout")).unwrap(),
        expected.as_bytes()
    );
    assert_eq!(
        fs::read(work.join("passing.stderr")).unwrap(),
        b"diagnostics"
    );
    let record = record.as_object().unwrap();
    assert_eq!(record.len(), 9);
    assert_eq!(record["phase"], "passing");
    assert_eq!(record["exit_code"], 0);
    assert_eq!(record["timed_out"], false);
    assert_eq!(record["status"], "passed");
    assert_eq!(
        record["peak_rss_scope"],
        "wait4 maximum resident set; not summed concurrent process memory"
    );
    for key in ["wall_seconds", "user_seconds", "system_seconds"] {
        let seconds = record[key].as_f64().unwrap();
        assert!((0.0..30.0).contains(&seconds), "{key}: {seconds}");
    }
    // The unit is bytes on every system: a shell needs hundreds of KiB.
    let peak = record["peak_rss_bytes"].as_u64().unwrap();
    assert!((1 << 18..1 << 30).contains(&peak), "{peak}");
}

#[test]
fn a_failure_names_the_phase_and_quotes_its_logs() {
    let workspace = Workspace::new();
    let work = workspace.path();
    for (script, reason) in [
        ("printf ' out '; printf ' err' >&2; exit 3", "err out"),
        ("exit 3", "exit 3"),
        ("kill -TERM $$", "exit -15"),
    ] {
        assert_eq!(
            shell(work, "failing", script, 30_000).unwrap_err(),
            format!("failing failed: {reason}"),
            "{script}"
        );
    }
    let long = shell(work, "long", "yes | head -c 9000 >&2; exit 1", 30_000).unwrap_err();
    assert_eq!(long, format!("long failed: {}", "y\n".repeat(600).trim()));
    assert_eq!(
        shell(work, "bytes", "printf '\\377'", 30_000).unwrap_err(),
        "bytes output is not UTF-8"
    );
    let missing = worker(work, "missing", &["/nonexistent/vastitas"], 30_000).unwrap_err();
    assert!(missing.starts_with("cannot start missing: "), "{missing}");
    fs::create_dir(work.join("occupied.stdout")).unwrap();
    let occupied = shell(work, "occupied", "true", 30_000).unwrap_err();
    assert!(
        occupied.starts_with("cannot create the occupied output: "),
        "{occupied}"
    );
}

#[test]
fn a_worker_gets_the_lean_variables_once() {
    let workspace = Workspace::new();
    let (_, output) = worker(workspace.path(), "env", &["/usr/bin/env"], 30_000).unwrap();
    let text = String::from_utf8_lossy(&output);
    for (key, value) in [
        ("LEAN_SYSROOT", "/opt/lean"),
        ("LEAN_NUM_THREADS", "1"),
        ("LEAN_PATH", "/one:/two words"),
    ] {
        let start = format!("{key}=");
        let values: Vec<_> = text
            .lines()
            .filter_map(|line| line.strip_prefix(&start))
            .collect();
        assert_eq!(values, [value], "{key}");
    }
    if let Ok(path) = std::env::var("PATH") {
        assert!(text.lines().any(|line| line == format!("PATH={path}")));
    }
    let reply = host::worker(
        workspace.path().as_os_str().as_bytes(),
        b"/opt/lean",
        &[b"/one:two"],
        b"split",
        &[b"/bin/sh"],
        30_000,
    );
    assert_eq!(
        reply.err().unwrap(),
        "a Lean module path contains the path-list separator"
    );
}

const DESCENDANT: &str = "sleep 30 & echo $! > descendant; wait";

#[test]
fn a_time_limit_kills_the_worker_group() {
    let workspace = Workspace::new();
    let start = Instant::now();
    let error = shell(workspace.path(), "slow", DESCENDANT, 500).unwrap_err();
    assert_eq!(error, "slow failed: wall-time limit exceeded");
    assert!(start.elapsed() < Duration::from_secs(10));
    assert!(ended(pid_in(&workspace.path().join("descendant"))));
}

#[test]
fn a_signal_kills_the_worker_group_and_starts_no_other() {
    let workspace = Workspace::new();
    let work = workspace.path();
    let interrupted = "E_INTERRUPTED: compilation interrupted";
    let start = Instant::now();
    let error = interrupted_in(Duration::from_millis(500), || {
        shell(work, "interrupted", DESCENDANT, 60_000)
    });
    assert_eq!(error.unwrap_err(), interrupted);
    assert!(start.elapsed() < Duration::from_secs(10));
    assert!(ended(pid_in(&work.join("descendant"))));
    let error = interrupted_in(Duration::ZERO, || {
        shell(work, "late", "touch started", 60_000)
    });
    assert_eq!(error.unwrap_err(), interrupted);
    assert!(!work.join("started").exists() && !work.join("late.stdout").exists());
}

#[test]
fn a_finished_worker_leaves_no_process_in_its_group() {
    let workspace = Workspace::new();
    let work = workspace.path();
    let script = "sleep 30 >/dev/null 2>&1 & echo $! > descendant";
    shell(work, "finished", script, 30_000).unwrap();
    assert!(ended(pid_in(&work.join("descendant"))));
}

/// A worker that passes its memory limit fails like any other. The descendant
/// that it left dies with its group.
#[test]
fn a_worker_beyond_its_memory_leaves_no_process() {
    let workspace = Workspace::new();
    let work = workspace.path();
    // The proof workers run `lean -M`, whose allocator reports the excess and
    // exits. The file names the toolchain where elan has no default one.
    let toolchain = Path::new(env!("CARGO_MANIFEST_DIR")).join("lean-toolchain");
    fs::copy(toolchain, work.join("lean-toolchain")).unwrap();
    fs::write(
        work.join("Memory.lean"),
        "def grow (n : Nat) : Nat := Id.run do\n  let mut a := #[]\n  for i in [:n] do a := a.push (i + 2^70)\n  return a.size\n#eval grow 100000000\n",
    )
    .unwrap();
    let start = Instant::now();
    let error = shell(
        work,
        "bounded",
        "sleep 30 & echo $! > descendant; exec lean -M 400 Memory.lean",
        60_000,
    )
    .unwrap_err();
    assert!(error.starts_with("bounded failed: "), "{error}");
    assert!(error.contains("excessive memory consumption"), "{error}");
    assert!(start.elapsed() < Duration::from_secs(50));
    assert!(ended(pid_in(&work.join("descendant"))));
}

/// Take the lock of `home` without waiting.
fn lock_is_free(home: &Path) -> bool {
    use nix::fcntl::{Flock, FlockArg};
    let file = fs::File::open(home.join(LOCK)).unwrap();
    match Flock::lock(file, FlockArg::LockExclusiveNonblock) {
        Ok(_) => true,
        Err((_, error)) => {
            assert_eq!(error, Errno::EWOULDBLOCK);
            false
        }
    }
}

#[test]
fn a_worker_holds_the_inherited_slot() {
    let workspace = Workspace::new();
    let work = workspace.path();
    // A descendant in a session of its own outlives the worker's group. It
    // keeps the slot through the descriptor that it inherited.
    let python = "import os, time\npid = os.fork()\nif pid == 0:\n    os.setsid()\n    \
                  time.sleep(30)\nelse:\n    open('descendant', 'w').write(str(pid))\n    \
                  time.sleep(0.5)\n";
    fs::write(work.join("detach.py"), python).unwrap();
    worker(
        work,
        "detached",
        &["/usr/bin/env", "python3", "detach.py"],
        30_000,
    )
    .unwrap();
    let descendant = pid_in(&work.join("descendant"));
    let free = lock_is_free(work);
    kill(Pid::from_raw(descendant), Signal::SIGKILL).unwrap();
    assert!(!free);
    assert!(ended(descendant));
    shell(work, "after", "true", 30_000).unwrap();
    // A process that another test forks meanwhile holds a copy of the
    // descriptor until it runs its program.
    let start = Instant::now();
    while !lock_is_free(work) {
        assert!(start.elapsed() < Duration::from_secs(10));
        std::thread::sleep(Duration::from_millis(10));
    }
}

#[test]
fn the_slot_is_a_private_singly_linked_file() {
    let workspace = Workspace::new();
    let work = workspace.path();
    let lock = work.join(LOCK);
    let run = |name: &str| shell(work, name, "true", 30_000);
    run("first").unwrap();
    assert_eq!(fs::metadata(&lock).unwrap().mode() & 0o777, 0o600);
    fs::hard_link(&lock, work.join("alias")).unwrap();
    assert_eq!(
        run("linked").unwrap_err(),
        "invalid compiler-proof worker lock"
    );
    fs::remove_file(&lock).unwrap();
    symlink(work.join("alias"), &lock).unwrap();
    let error = run("redirected").unwrap_err();
    assert!(
        error.starts_with("cannot start a proof worker: "),
        "{error}"
    );
    assert!(!work.join("linked.stdout").exists() && !work.join("redirected.stdout").exists());
}

#[test]
fn the_slot_directory_is_private_and_not_redirected() {
    let workspace = Workspace::new();
    let work = workspace.path();
    let slot = work.join(".vastitas");
    let other = work.join("other");
    fs::create_dir(&other).unwrap();
    fs::set_permissions(&other, fs::Permissions::from_mode(0o700)).unwrap();
    symlink(&other, &slot).unwrap();
    assert!(shell(work, "redirected", "true", 30_000).is_err());
    assert!(!other.join("proof-slot.lock").exists());
    fs::remove_file(&slot).unwrap();
    fs::create_dir(&slot).unwrap();
    fs::set_permissions(&slot, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(shell(work, "shared", "true", 30_000).is_err());
    assert!(!slot.join("proof-slot.lock").exists());
}

/// A user without an account entry, as under `docker run --user` (#1189).
#[test]
fn a_missing_account_entry_is_named_and_starts_no_worker() {
    let mut workspace = Workspace::new();
    workspace.move_home(Path::new(""));
    let work = workspace.path();
    let error = shell(work, "missing", "true", 30_000).unwrap_err();
    // The test made the directory, so its owner is the user of the test.
    let user = fs::metadata(work).unwrap().uid();
    let expected = format!(
        "cannot start a proof worker: cannot find the account home of the compiler-proof worker \
         lock: user ID {user} has no account entry; proof workers need a private writable \
         .vastitas directory in the account home; HOME and TMPDIR do not move it"
    );
    assert_eq!(error, expected);
    assert!(!work.join("missing.stdout").exists());
}

/// A read-only account home, as in a container without a user directory
/// (#1153): the error names the lock once, says what it needs, and creates no
/// lock in another place.
#[test]
fn an_unwritable_home_is_named_with_its_lock() {
    let mut workspace = Workspace::new();
    let work = workspace.path().to_path_buf();
    // The superuser of a container writes to every directory: use a home that
    // does not exist as well.
    let absent = work.join("absent");
    let sealed = work.join("sealed");
    fs::create_dir(&sealed).unwrap();
    fs::set_permissions(&sealed, fs::Permissions::from_mode(0o500)).unwrap();
    let writable = fs::write(sealed.join("probe"), "").is_ok();
    for home in [&absent, &sealed] {
        if home == &sealed && writable {
            continue;
        }
        workspace.move_home(home);
        let text = shell(&work, "homeless", "true", 30_000).unwrap_err();
        let start = format!(
            "cannot start a proof worker: cannot open the compiler-proof worker lock {}: ",
            home.join(LOCK).display()
        );
        assert!(text.starts_with(&start), "{text}");
        assert_eq!(text.matches("worker lock").count(), 1, "{text}");
        let advice = "; proof workers need a private writable .vastitas directory in the \
                      account home; HOME and TMPDIR do not move it";
        assert!(text.ends_with(advice), "{text}");
        assert!(!home.join(".vastitas").exists());
    }
    fs::set_permissions(&sealed, fs::Permissions::from_mode(0o700)).unwrap();
}

const FILES: [&[u8]; 2] = [b"Main.lean", b"VastitasKernel/Core.lean"];

/// A checkout in `root` with a built oracle whose kernel sources have the
/// given texts, and their digest.
fn checkout(root: &Path, texts: [&str; 2]) -> String {
    let files = FILES.map(|name| std::str::from_utf8(name).unwrap());
    for (package, module) in [
        ("lean", "VastitasOracle/Capture"),
        ("lean-kernel", "VastitasKernel/ExactModelSource"),
    ] {
        let path = library(&root.join(package)).join(module);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path.with_extension("olean"), "").unwrap();
    }
    fs::create_dir_all(root.join("lean-kernel/VastitasKernel")).unwrap();
    for (name, text) in files.iter().zip(texts) {
        fs::write(root.join("lean-kernel").join(name), text).unwrap();
    }
    let entries = files.iter().zip(&texts);
    runtime_inputs::digest(entries.map(|(name, text)| (*name, text.as_bytes())))
}

fn library(package: &Path) -> PathBuf {
    package.join(".lake/build/lib/lean")
}

/// The compiled modules that the proofs import, with this value of
/// `VASTITAS_ORACLE_ROOT` and this directory beside the compiler's sources.
fn oracle(selected: &Path, default: &Path, digest: &str) -> Result<[PathBuf; 2], String> {
    let selected = CString::new(selected.as_os_str().as_bytes()).unwrap();
    // SAFETY: the override is local to this test thread, and the string lives
    // until it is withdrawn.
    unsafe { vhost_test_oracle(selected.as_ptr()) };
    let result = host::oracle(default.as_os_str().as_bytes(), &FILES, digest.as_bytes());
    unsafe { vhost_test_oracle(std::ptr::null()) };
    let path = |bytes: &[u8]| PathBuf::from(std::ffi::OsStr::from_bytes(bytes));
    result.map(|reply| [path(reply.data()), path(reply.extra())])
}

/// The proofs import the kernel library beside the oracle, which the oracle's
/// own modules were compiled with. No installation has to contain it (#1179).
#[test]
fn the_oracle_brings_its_own_kernel_library() {
    let workspace = Workspace::new();
    let root = workspace.path().canonicalize().unwrap();
    let [here, other] = ["here", "two words"].map(|name| root.join(name));
    let digest = checkout(&here, ["import VastitasKernel.Core", "-- é"]);
    assert_eq!(
        checkout(&other, ["import VastitasKernel.Core", "-- é"]),
        digest
    );
    let libraries = |root: &Path| ["lean", "lean-kernel"].map(|name| library(&root.join(name)));
    let unset = Path::new("");
    let found = oracle(unset, &here.join("lean"), &digest).unwrap();
    assert_eq!(found, libraries(&here));
    let found = oracle(&other.join("lean"), &here.join("lean"), &digest).unwrap();
    assert_eq!(found, libraries(&other));
    symlink(other.join("lean"), root.join("link")).unwrap();
    let found = oracle(&root.join("link"), &here.join("lean"), &digest).unwrap();
    assert_eq!(found, libraries(&other));
}

/// `scripts/test_package_source.py` expects the same digest of the same files.
/// The runs of the verification modes compare it with that of the Lean macro.
#[test]
fn the_oracle_digest_covers_every_lean_file_of_both_packages() {
    let workspace = Workspace::new();
    let sources = [
        ("lean-kernel/VastitasKernel/A/B.lean", "é"),
        ("lean-kernel/VastitasKernel/A.lean", ""),
        ("lean-kernel/VastitasKernel/A.txt", "ignored"),
        ("lean-kernel/Main.lean", "ignored"),
        ("lean-kernel/compiler-limits.json", "{}"),
        ("lean/VastitasOracle/Capture.lean", "x\n"),
        ("lean/VastitasOracle.lean", "ignored"),
    ];
    for (name, text) in sources {
        let path = workspace.path().join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    let digest = || {
        let inputs = runtime_inputs::oracle_inputs(workspace.path()).unwrap();
        runtime_inputs::executable_digest(&inputs)
    };
    assert_eq!(digest(), "59d080b8edc00678");
    fs::write(
        workspace.path().join("lean/VastitasOracle/Capture.lean"),
        "x",
    )
    .unwrap();
    assert_ne!(digest(), "59d080b8edc00678");
}

#[test]
fn an_unusable_oracle_is_named_with_its_remedy() {
    let workspace = Workspace::new();
    let root = workspace.path().canonicalize().unwrap();
    let [unset, lean] = [PathBuf::new(), root.join("lean")];
    let absent = root.join("build machine/lean");
    // The directory of the machine that built the compiler says nothing.
    let text = oracle(&unset, &absent, "").unwrap_err();
    assert!(text.contains("set VASTITAS_ORACLE_ROOT"), "{text}");
    assert!(!text.contains("build machine"), "{text}");
    let text = oracle(&absent, &root, "").unwrap_err();
    let start = format!(
        "cannot locate the proof oracle {} of VASTITAS_ORACLE_ROOT: ",
        absent.display()
    );
    assert!(text.starts_with(&start), "{text}");

    let digest = checkout(&root, ["one", "two"]);
    let build = format!(
        "is not built; run `lake -d {} build VastitasOracle.Capture`",
        lean.display()
    );
    let kernel = format!(
        "the kernel library {} of the proof oracle",
        root.join("lean-kernel").display()
    );
    let other = format!(
        "{kernel} belongs to another version than this compiler; set VASTITAS_ORACLE_ROOT to \
         the `lean` directory of a full checkout of the same version"
    );
    let find = |digest: &str| oracle(&lean, &absent, digest);
    find(&digest).unwrap();
    assert_eq!(find("0123456789abcdef").unwrap_err(), other);
    let source = root.join("lean-kernel/Main.lean");
    fs::write(&source, "One").unwrap();
    assert_eq!(find(&digest).unwrap_err(), other);
    fs::remove_file(source).unwrap();
    assert_eq!(find(&digest).unwrap_err(), other);
    // Each missing library has its own message, before any proof worker.
    fs::remove_dir_all(library(&root.join("lean-kernel"))).unwrap();
    assert_eq!(find(&digest).unwrap_err(), format!("{kernel} {build}"));
    fs::remove_dir_all(library(&lean)).unwrap();
    assert_eq!(
        find(&digest).unwrap_err(),
        format!("the proof oracle {} {build}", lean.display())
    );
}

const VERSION: &str = "Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit \
                       eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)";
const PINNED: &str = "toolchains/leanprover--lean4---v4.35.0";

/// The pinned toolchain in the substitute elan home `elan`.
fn pinned(elan: &Path, mode: &str) -> Result<PathBuf, String> {
    pinned_with(elan, Path::new(""), mode)
}

/// The pinned toolchain with these values of `ELAN_HOME` and `HOME`.
fn pinned_with(elan: &Path, home: &Path, mode: &str) -> Result<PathBuf, String> {
    let [elan, home] = [elan, home].map(|path| CString::new(path.as_os_str().as_bytes()).unwrap());
    // SAFETY: the overrides are local to this test thread, and both strings
    // live until they are withdrawn.
    unsafe { vhost_test_variables(elan.as_ptr(), home.as_ptr()) };
    let result = host::pinned(mode.as_bytes());
    unsafe { vhost_test_variables(std::ptr::null(), std::ptr::null()) };
    result.map(|reply| PathBuf::from(std::ffi::OsStr::from_bytes(reply.data())))
}

/// An elan home whose tools print the given identities.
fn installation(root: &Path, version: &str, help: &str) -> PathBuf {
    let bin = root.join("elan").join(PINNED).join("bin");
    fs::create_dir_all(&bin).unwrap();
    for (name, script) in [
        (
            "lean",
            format!("[ \"$*\" = --version ] && printf '%s\\n' '{version}'"),
        ),
        ("leanexport", "exit 0".to_owned()),
        ("leanchecker", "exit 0".to_owned()),
        (
            "nanoda_bin",
            format!("[ \"$*\" = --help ] && printf '{help}'"),
        ),
    ] {
        executable(&bin.join(name), &format!("#!/bin/sh\n{script}\n"));
    }
    root.join("elan")
}

#[test]
fn the_pinned_toolchain_has_its_own_tools() {
    let workspace = Workspace::new();
    let elan = installation(workspace.path(), VERSION, "nanoda_bin 0.4.19\\n\\nhelp\\n");
    let prefix = elan.join(PINNED).canonicalize().unwrap();
    assert_eq!(pinned(&elan, "fast").unwrap(), prefix);
    assert_eq!(pinned(&elan, "official").unwrap(), prefix);

    let checker = prefix.join("bin/leanchecker");
    let missing = "missing pinned toolchain binary";
    fs::set_permissions(&checker, fs::Permissions::from_mode(0o644)).unwrap();
    assert_eq!(pinned(&elan, "official").unwrap_err(), missing);
    assert_eq!(pinned(&elan, "fast").unwrap(), prefix);
    // A link may resolve only within the directory of the tools.
    fs::remove_file(&checker).unwrap();
    symlink("/bin/sh", &checker).unwrap();
    assert_eq!(pinned(&elan, "official").unwrap_err(), missing);
    fs::remove_file(&checker).unwrap();
    symlink("leanexport", &checker).unwrap();
    assert_eq!(pinned(&elan, "official").unwrap(), prefix);
    fs::remove_file(&checker).unwrap();
    let error = pinned(&elan, "official").unwrap_err();
    let start = "cannot resolve the pinned toolchain's leanchecker: ";
    assert!(error.starts_with(start), "{error}");
    let error = pinned(&workspace.path().join("absent"), "fast").unwrap_err();
    let start = "cannot resolve the pinned Lean toolchain: ";
    assert!(error.starts_with(start), "{error}");
}

#[test]
fn an_empty_variable_does_not_locate_the_toolchain() {
    let mut workspace = Workspace::new();
    let root = workspace.path().to_path_buf();
    let elan = installation(&root, VERSION, "");
    let prefix = elan.join(PINNED).canonicalize().unwrap();
    let (home, unset) = (root.join("home"), Path::new(""));
    fs::create_dir(&home).unwrap();
    symlink(&elan, home.join(".elan")).unwrap();
    assert_eq!(pinned_with(&elan, &root, "official").unwrap(), prefix);
    assert_eq!(pinned_with(unset, &home, "official").unwrap(), prefix);
    // The home of the account is the last resort.
    assert!(pinned_with(unset, unset, "official").is_err());
    workspace.move_home(&home);
    assert_eq!(pinned_with(unset, unset, "official").unwrap(), prefix);
    workspace.move_home(unset);
    assert_eq!(
        pinned_with(unset, unset, "official").unwrap_err(),
        "cannot locate the pinned Lean toolchain: neither ELAN_HOME nor a home directory is set"
    );
}

#[test]
fn the_pinned_tools_have_their_identities() {
    let workspace = Workspace::new();
    let help = "nanoda_bin 0.4.19\\n";
    let elan = installation(workspace.path(), &VERSION.replace("4.35.0", "4.36.0"), help);
    assert_eq!(
        pinned(&elan, "official").unwrap_err(),
        "unexpected Lean identity"
    );
    installation(workspace.path(), VERSION, "nanoda_bin 0.4.20\\n");
    pinned(&elan, "official").unwrap();
    let unexpected = "unexpected nanoda identity";
    assert_eq!(pinned(&elan, "fast").unwrap_err(), unexpected);
    let bin = elan.join(PINNED).join("bin");
    // The line may come from standard error, but not from a failed command or
    // beside output without a bound.
    for (script, accepted) in [
        ("printf 'nanoda_bin 0.4.19\\n' >&2", true),
        ("echo 'nanoda_bin 0.4.19'; exit 2", false),
        ("yes | head -c 2000000; echo 'nanoda_bin 0.4.19'", false),
        ("echo 'nanoda_bin 0.4.19'; yes | head -c 2000000 >&2", false),
    ] {
        executable(&bin.join("nanoda_bin"), &format!("#!/bin/sh\n{script}\n"));
        let result = pinned(&elan, "fast");
        assert_eq!(result.is_ok(), accepted, "{script}");
        if let Err(error) = result {
            assert_eq!(error, unexpected, "{script}");
        }
    }
    executable(&bin.join("lean"), "#!/bin/sh\nexit 4\n");
    assert_eq!(
        pinned(&elan, "official").unwrap_err(),
        "lean --version failed with exit code 4"
    );
}

#[test]
fn a_hanging_identity_probe_is_killed_at_its_limit() {
    let workspace = Workspace::new();
    let elan = installation(workspace.path(), VERSION, "");
    let descendant = workspace.path().join("descendant");
    let script = format!(
        "#!/bin/sh\nsleep 60 & echo $! > '{}'; wait\n",
        descendant.display()
    );
    executable(&elan.join(PINNED).join("bin/lean"), &script);
    let start = Instant::now();
    assert_eq!(
        pinned(&elan, "official").unwrap_err(),
        "lean --version timed out after 10 seconds"
    );
    assert!(start.elapsed() < Duration::from_secs(20));
    assert!(ended(pid_in(&descendant)));
}

/// The next name and expression indices after the standard export, and the
/// number of its records.
const NAME: u64 = 40;
const EXPR: u64 = 171;
const RECORDS: u64 = 225;

fn named(id: u64, text: &str) -> Value {
    json!({"in": id, "str": {"pre": 0, "str": text}})
}

fn constant(id: u64, name: u64) -> Value {
    json!({"ie": id, "const": {"name": name, "us": []}})
}

fn definition(name: u64) -> Value {
    json!({"def": {"name": name, "type": 0, "value": 0, "levelParams": [], "hints": "abbrev",
                   "safety": "safe", "all": [name]}})
}

/// The standard export followed by `records`.
fn export(records: &[Value]) -> Vec<u8> {
    let mut bytes = STANDARD.to_vec();
    for record in records {
        serde_json::to_writer(&mut bytes, record).unwrap();
        bytes.push(b'\n');
    }
    bytes
}

/// A substitute toolchain. Its `leanexport` prints one fixture for the
/// standard axioms, one for the first authority pass, one for a pass with the
/// root `«Missing»`, and one for the certificate.
struct Toolchain {
    prefix: PathBuf,
}

impl Toolchain {
    fn new(root: &Path) -> Self {
        let prefix = root.join("toolchain");
        fs::create_dir_all(prefix.join("bin")).unwrap();
        let toolchain = Self { prefix };
        let incomplete = [
            named(NAME, "Goal"),
            named(NAME + 1, "Missing"),
            constant(EXPR, NAME + 1),
            definition(NAME),
        ];
        let mut complete = incomplete.to_vec();
        complete.push(definition(NAME + 1));
        toolchain.fixture("standard", STANDARD);
        toolchain.fixture("incomplete", &export(&incomplete));
        toolchain.fixture("authority", &export(&complete));
        toolchain.fixture("certificate", &toolchain.certificate());
        toolchain.tool("leanexport", &toolchain.exporter());
        toolchain.tool(
            "nanoda_bin",
            "printf 'Checked 19 declarations with no errors\\n'",
        );
        toolchain.tool(
            "leanchecker",
            "[ \"$1\" = --from-export ] && [ -f \"$2\" ] || exit 9\n\
             echo 'Lean default kernel accepts the solution'",
        );
        toolchain
    }

    fn exporter(&self) -> String {
        format!(
            "cd '{}' || exit 8\n[ \"$LEAN_NUM_THREADS\" = 1 ] || exit 7\ncase \"$*\" in\n\
             'Init -- propext Classical.choice Quot.sound')\n  \
             [ \"$LEAN_PATH\" = '{}' ] || exit 6\n  exec cat standard;;\n\
             'Module -- Goal') exec cat incomplete;;\n\
             'Module -- Goal «Missing»') exec cat authority;;\n\
             'Certificate -- Goal «Missing» VastitasProof.checked') exec cat certificate;;\n\
             *) echo \"unexpected $*\" >&2; exit 5;;\nesac",
            self.prefix.display(),
            self.prefix.join("lib/lean").display()
        )
    }

    /// The authority with the proof of its goal.
    fn certificate(&self) -> Vec<u8> {
        let mut bytes = fs::read(self.prefix.join("authority")).unwrap();
        let proof = [
            json!({"in": NAME + 2, "str": {"pre": 0, "str": "VastitasProof"}}),
            json!({"in": NAME + 3, "str": {"pre": NAME + 2, "str": "checked"}}),
            constant(EXPR + 1, NAME),
            json!({"thm": {"name": NAME + 3, "type": EXPR + 1, "value": 0, "levelParams": [],
                           "all": [NAME + 3]}}),
        ];
        bytes.extend_from_slice(&export(&proof)[STANDARD.len()..]);
        bytes
    }

    fn fixture(&self, name: &str, bytes: &[u8]) {
        fs::write(self.prefix.join(name), bytes).unwrap();
    }

    fn tool(&self, name: &str, script: &str) {
        executable(
            &self.prefix.join("bin").join(name),
            &format!("#!/bin/sh\n{script}\n"),
        );
    }

    fn audit(&self, mode: &str, work: &Path) -> Result<Value, String> {
        host::audit(
            mode.as_bytes(),
            work.as_os_str().as_bytes(),
            self.prefix.as_os_str().as_bytes(),
            &[work.as_os_str().as_bytes()],
            b"Module",
            &[b"Goal"],
            b"Goal",
            b"VastitasProof.checked",
        )
        .map(|reply| serde_json::from_slice(reply.data()).unwrap())
    }
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn phases(value: &Value) -> Vec<&str> {
    let phases = value.as_array().unwrap().iter();
    phases.map(|it| it["phase"].as_str().unwrap()).collect()
}

#[test]
fn an_audit_exports_seals_and_replays_the_proof() {
    for (mode, replay, field, value) in [
        ("fast", "nanoda", "checked_declarations", json!(19)),
        (
            "official",
            "official_export",
            "official_replay",
            json!(true),
        ),
    ] {
        let workspace = Workspace::new();
        let toolchain = Toolchain::new(workspace.path());
        let work = workspace.path().join("work");
        fs::create_dir(&work).unwrap();
        // Three names of two files, a link and a nested file.
        fs::write(work.join("a"), b"abc").unwrap();
        fs::hard_link(work.join("a"), work.join("b")).unwrap();
        fs::write(work.join("c"), b"12345").unwrap();
        symlink(work.join("c"), work.join("d")).unwrap();
        fs::create_dir(work.join("nested")).unwrap();
        fs::write(work.join("nested/e"), b"ignored").unwrap();

        let record = toolchain.audit(mode, &work).unwrap();
        assert_eq!(phases(&record["phases"]), ["export_proof", replay]);
        let fields = record["fields"].as_object().unwrap();
        assert_eq!(fields.len(), 6);
        assert_eq!(fields[field], value);
        assert_eq!(
            fields["standard_environment"],
            json!({"bytes": STANDARD.len(), "records": RECORDS, "sha256": digest(STANDARD)})
        );
        let certificate = toolchain.certificate();
        assert_eq!(fs::read(work.join("sealed.ndjson")).unwrap(), certificate);
        assert_eq!(
            fields["certificate"],
            json!({"bytes": certificate.len(), "sha256": digest(&certificate)})
        );
        assert_eq!(fields["exported_declarations"], 19);

        let authority = fields["authority_closure"].as_object().unwrap();
        assert_eq!(
            phases(&authority["export_measurements"]),
            ["export_boxed_0", "export_boxed_1"]
        );
        let bytes = fs::metadata(toolchain.prefix.join("authority"))
            .unwrap()
            .len();
        for (key, expected) in [
            ("records", json!(RECORDS + 5)),
            ("expressions", json!(EXPR + 1)),
            ("declarations", json!(18)),
            (
                "standard_axioms",
                json!(["Classical.choice", "Quot.sound", "propext"]),
            ),
            ("closed_references", json!(10)),
            ("additional_roots", json!(1)),
            ("export_passes", json!(2)),
            ("bytes", json!(bytes)),
        ] {
            assert_eq!(authority[key], expected, "{key}");
        }
        assert_eq!(authority.len(), 9);

        // The worker copies are gone. At the seal they were the certificate
        // twice, once also under its sealed name. The logs were empty.
        assert!(!work.join("authority.ndjson").exists());
        assert!(!work.join("generated.ndjson").exists());
        assert_eq!(
            fields["private_file_bytes_at_seal"],
            json!(2 * certificate.len() + 3 + 5)
        );
        if mode == "fast" {
            let policy: Value =
                serde_json::from_slice(&fs::read(work.join("nanoda.json")).unwrap()).unwrap();
            assert_eq!(
                policy["export_file_path"],
                work.join("sealed.ndjson").to_str().unwrap()
            );
        }
    }
}

/// The audit reads each record once. A copy of its tables for each name or
/// declaration would take minutes for this export.
#[test]
fn an_audit_takes_time_linear_in_the_records() {
    const COUNT: u64 = 200_000;
    let workspace = Workspace::new();
    let toolchain = Toolchain::new(workspace.path());
    let work = workspace.path().join("work");
    fs::create_dir(&work).unwrap();
    let mut records = String::new();
    for index in 0..COUNT {
        let name = NAME + 4 + index;
        let _ = writeln!(
            records,
            "{{\"in\":{name},\"str\":{{\"pre\":0,\"str\":\"n{index}\"}}}}\n\
             {{\"def\":{{\"name\":{name},\"type\":0,\"value\":0,\"levelParams\":[],\
             \"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{name}]}}}}"
        );
    }
    // Two unused names keep the indices of the certificate.
    let gap = export(&[named(NAME + 2, "unused"), named(NAME + 3, "unused2")]);
    let gap = &gap[STANDARD.len()..];
    let mut authority = fs::read(toolchain.prefix.join("authority")).unwrap();
    authority.extend_from_slice(gap);
    authority.extend_from_slice(records.as_bytes());
    let first = NAME + 4 + COUNT;
    let proof = [
        json!({"in": first, "str": {"pre": 0, "str": "VastitasProof"}}),
        json!({"in": first + 1, "str": {"pre": first, "str": "checked"}}),
        constant(EXPR + 1, NAME),
        json!({"thm": {"name": first + 1, "type": EXPR + 1, "value": 0, "levelParams": [],
                       "all": [first + 1]}}),
    ];
    let mut certificate = authority.clone();
    certificate.extend_from_slice(&export(&proof)[STANDARD.len()..]);
    toolchain.fixture("authority", &authority);
    toolchain.fixture("certificate", &certificate);
    let confirm = format!(
        "printf 'Checked {} declarations with no errors\\n'",
        COUNT + 19
    );
    toolchain.tool("nanoda_bin", &confirm);
    let start = Instant::now();
    let record = toolchain.audit("fast", &work).unwrap();
    let elapsed = start.elapsed();
    assert_eq!(record["fields"]["exported_declarations"], COUNT + 19);
    assert!(elapsed < Duration::from_secs(20), "{elapsed:?}");
}

/// Run the audit with one part of the toolchain changed and return the error
/// and the private directory.
fn broken(mode: &str, change: impl FnOnce(&Toolchain, &Path)) -> (String, Workspace) {
    let workspace = Workspace::new();
    let toolchain = Toolchain::new(workspace.path());
    let work = workspace.path().join("work");
    fs::create_dir(&work).unwrap();
    change(&toolchain, &work);
    (toolchain.audit(mode, &work).unwrap_err(), workspace)
}

#[test]
fn the_standard_axioms_must_be_the_pinned_bytes() {
    let changed = "pinned Init axiom environment changed";
    let mut altered = STANDARD.to_vec();
    altered[100] ^= 1;
    for bytes in [altered, [STANDARD, b"\n"].concat(), STANDARD[1..].to_vec()] {
        let (error, _) = broken("fast", |toolchain, _| toolchain.fixture("standard", &bytes));
        assert_eq!(error, changed);
    }
    let (error, _) = broken("fast", |toolchain, _| {
        let script = format!("echo warning >&2\n{}", toolchain.exporter());
        toolchain.tool("leanexport", &script);
    });
    assert_eq!(error, changed);
    let (error, _) = broken("fast", |toolchain, _| {
        toolchain.tool("leanexport", "echo 'unknown package Init' >&2\nexit 1");
    });
    assert_eq!(
        error,
        "standard axiom export failed: unknown package Init\n"
    );
}

#[test]
fn the_authority_export_must_be_complete() {
    // An exporter that never emits a requested root.
    let (error, _) = broken("fast", |toolchain, _| {
        let incomplete = fs::read(toolchain.prefix.join("incomplete")).unwrap();
        toolchain.fixture("authority", &incomplete);
    });
    assert_eq!(
        error,
        "pinned exporter did not emit a requested declaration"
    );
    let (error, _) = broken("fast", |toolchain, _| {
        fs::remove_file(toolchain.prefix.join("incomplete")).unwrap();
    });
    assert_eq!(error, "failed or oversized authority export for boxed");
    // A sparse image beyond 1 GiB is rejected without being read.
    let (error, _) = broken("fast", |toolchain, work| {
        let image = work.join("authority.ndjson");
        let script = format!(
            "case \"$1\" in Module) python3 -c 'import sys; open(sys.argv[1], \"r+b\")\
             .truncate(2**30 + 1)' '{}'; exit;; esac\n{}",
            image.display(),
            toolchain.exporter()
        );
        toolchain.tool("leanexport", &script);
    });
    assert_eq!(error, "failed or oversized authority export for boxed");
}

#[test]
fn only_an_extension_of_the_authority_is_sealed() {
    let differs = "declaration environment differs from current input";
    let certificate = |change: fn(&mut Vec<u8>, usize)| {
        move |toolchain: &Toolchain, _: &Path| {
            let mut bytes = toolchain.certificate();
            let authority = fs::read(toolchain.prefix.join("authority")).unwrap();
            change(&mut bytes, authority.len());
            toolchain.fixture("certificate", &bytes);
        }
    };
    type Change = fn(&mut Vec<u8>, usize);
    let changes: [(Change, String); 3] = [
        (|bytes, base| bytes[base - 2] ^= 1, differs.into()),
        (
            |bytes, base| bytes.truncate(base - 1),
            format!("{differs}: incomplete prefix"),
        ),
        (
            |bytes, base| bytes.truncate(base),
            "expected a certificate with a proof suffix".into(),
        ),
    ];
    for (change, expected) in changes {
        let (error, workspace) = broken("fast", certificate(change));
        assert_eq!(error, expected);
        assert!(!workspace.path().join("work/sealed.ndjson").exists());
    }
    // A pipe in place of the candidate neither blocks nor counts as a file.
    let (error, _) = broken("fast", |toolchain, work| {
        let generated = work.join("generated.ndjson");
        let script = format!(
            "case \"$1\" in Certificate) rm '{0}' && mkfifo '{0}'; exit;; esac\n{1}",
            generated.display(),
            toolchain.exporter()
        );
        toolchain.tool("leanexport", &script);
    });
    assert_eq!(
        error,
        "expected bounded regular certificate with a proof suffix"
    );
    // A failure after the comparison restores the image of the authority.
    let (error, workspace) = broken("fast", |_, work| {
        fs::write(work.join("sealed.ndjson"), b"occupied").unwrap();
    });
    assert!(
        error.starts_with("cannot link the sealed certificate: "),
        "{error}"
    );
    assert_eq!(
        fs::read(workspace.path().join("work/authority.ndjson")).unwrap(),
        fs::read(workspace.path().join("toolchain/authority")).unwrap()
    );
}

#[test]
fn a_foreign_suffix_is_rejected_before_the_replay() {
    let (error, workspace) = broken("fast", |toolchain, _| {
        let mut bytes = toolchain.certificate();
        bytes.extend_from_slice(&export(&[definition(NAME + 2)])[STANDARD.len()..]);
        toolchain.fixture("certificate", &bytes);
    });
    assert_eq!(
        error,
        "unexpected declaration or proof subject after authority"
    );
    assert!(!workspace.path().join("work/nanoda.stdout").exists());
}

#[test]
fn a_replay_must_confirm_every_declaration() {
    let unconfirmed = "nanoda did not confirm the complete declaration count";
    let ok = "printf 'Checked 19 declarations with no errors\\n'";
    for script in [
        "printf 'Checked 18 declarations with no errors\\n'",
        "true",
        &format!("{ok}; echo warning >&2"),
        // White space beyond the limit of the log.
        &format!("{ok}; head -c 1048577 /dev/zero | tr '\\0' ' ' >&2"),
    ] {
        let (error, _) = broken("fast", |toolchain, _| {
            toolchain.tool("nanoda_bin", script);
        });
        assert_eq!(error, unconfirmed, "{script}");
    }
    let (error, _) = broken("fast", |toolchain, _| {
        toolchain.tool("nanoda_bin", "echo bad >&2; exit 1");
    });
    assert_eq!(error, "nanoda failed: bad");
    let accepted = "echo 'Lean default kernel accepts the solution'";
    for script in ["true", &format!("{accepted}; echo note >&2")] {
        let (error, _) = broken("official", |toolchain, _| {
            toolchain.tool("leanchecker", script);
        });
        assert_eq!(
            error, "missing official replay of the complete export",
            "{script}"
        );
    }
}

/// Fast replay checks declarations in succession. Only on macOS the cache of
/// large allocations is off (#1069), and the soft stack limit is 48 MiB.
#[test]
fn the_fast_checker_runs_with_its_own_limits() {
    let expected = if cfg!(target_os = "macos") { "0" } else { "" };
    let (error, _) = broken("fast", |toolchain, _| {
        toolchain.tool(
            "nanoda_bin",
            "echo \"cache=$MallocLargeCache stack=$(ulimit -S -s)\" >&2; exit 1",
        );
    });
    assert_eq!(
        error,
        format!("nanoda failed: cache={expected} stack=49152")
    );
}

/// A recorded program of `tests/fixtures/verification` in a private directory.
fn recorded(name: &str) -> (Workspace, Value) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/verification")
        .join(name)
        .with_extension("json");
    let fixture: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    let workspace = Workspace::new();
    let publication = fixture["publication"].as_str().unwrap();
    fs::write(workspace.path().join("proof-input.json"), publication).unwrap();
    (workspace, fixture)
}

fn proof_inputs(work: &Path, kind: &str, package: bool) -> Result<Value, String> {
    let work = work.as_os_str().as_bytes();
    let reply = host::proof_inputs(work, kind.as_bytes(), u64::from(package))?;
    Ok(serde_json::from_slice(reply.data()).unwrap())
}

/// The capture worker reads copies of the traced files, and the generator reads
/// its traces. `cli/Tests/Generator.lean` compares every generated module.
#[test]
fn the_proof_modules_are_files_of_the_private_directory() {
    for (name, copies) in [
        ("source-dependency", &["manifest1", "manifest2"][..]),
        ("source-scanned-single", &["scan1"]),
    ] {
        let (workspace, fixture) = recorded(name);
        let work = workspace.path();
        let package = fixture["manifest"].as_bool().unwrap();
        let files = fixture["physical_inputs"]["files"].as_array().unwrap();
        let mut traced = Vec::new();
        for (file, stem) in files.iter().zip(copies) {
            let bytes = file["text"].as_str().unwrap().len();
            let trace = format!("{stem}.jsonl");
            let arguments = if package {
                json!([format!("{stem}.toml"), trace])
            } else {
                json!([
                    "scan",
                    format!("{stem}.txt"),
                    file["offset"].to_string(),
                    trace
                ])
            };
            traced.push(json!([traced.len() + 1, bytes, arguments]));
        }
        assert_eq!(
            proof_inputs(work, "program", package).unwrap(),
            json!({"physical_inputs": files.len(), "request": false, "traced": traced})
        );
        let (extension, traces) = if package {
            ("toml", &fixture["manifest_traces"])
        } else {
            ("txt", &fixture["scan_traces"])
        };
        for ((file, stem), trace) in files.iter().zip(copies).zip(traces.as_array().unwrap()) {
            let copy = fs::read_to_string(work.join(stem).with_extension(extension)).unwrap();
            assert_eq!(copy, file["text"].as_str().unwrap());
            assert_eq!(trace[0], file["name"]);
            let text = trace[1].as_str().unwrap();
            fs::write(work.join(stem).with_extension("jsonl"), text).unwrap();
        }

        let word = |key: &str| fixture[key].as_str().unwrap().as_bytes();
        let generate = || {
            host::proof_modules(
                work.as_os_str().as_bytes(),
                word("model"),
                word("target_triple"),
                word("data_layout"),
                u64::from(package),
            )
        };
        let proof: Value = serde_json::from_slice(generate().unwrap().data()).unwrap();
        let modules: Vec<(&str, &str)> = ["modules", "helper_modules", "program_modules"]
            .iter()
            .flat_map(|key| fixture[key].as_array().unwrap())
            .map(|row| {
                let row = row.as_array().unwrap();
                let text = |i: usize| row[row.len() - i].as_str().unwrap();
                (text(2), text(1))
            })
            .collect();
        let batches: Vec<&str> = modules.chunks(4).map(|b| b.last().unwrap().0).collect();
        assert_eq!(proof["batches"], json!(batches));
        assert_eq!(proof["module"], "SourceProgram");
        assert_eq!(
            proof["roots"].as_array().unwrap().last().unwrap(),
            "VastitasProof.sourceObligation"
        );
        for (batch, modules) in batches.iter().zip(modules.chunks(4)) {
            let text = fs::read_to_string(work.join(batch).with_extension("lean")).unwrap();
            let bodies: String = modules
                .iter()
                .map(|(_, text)| {
                    let body = text.lines().filter(|line| !line.starts_with("import "));
                    let body: String = body.map(|line| format!("{line}\n")).collect();
                    format!("section\n{body}end\n")
                })
                .collect();
            assert!(text.ends_with(&bodies), "{name}: {batch}");
        }
        let certificate = fs::read_to_string(work.join("Certificate.lean")).unwrap();
        assert_eq!(
            certificate,
            fixture["certificate"]["text"].as_str().unwrap()
        );
        // No file of the directory is replaced.
        assert!(generate().is_err_and(|error| error.starts_with("cannot write ")));
        assert!(
            proof_inputs(work, "program", package)
                .is_err_and(|error| error.starts_with("cannot write "))
        );
    }
}

#[test]
fn a_program_outside_the_certified_fragment_has_no_proof_inputs() {
    let (workspace, fixture) = recorded("storage-payloads");
    let work = workspace.path();
    let mut publication: Value =
        serde_json::from_str(fixture["publication"].as_str().unwrap()).unwrap();
    publication["llvm"]["ir"] = json!("x".repeat(10241));
    fs::write(work.join("proof-input.json"), publication.to_string()).unwrap();
    let error = proof_inputs(work, "storage", true).unwrap_err();
    assert!(
        error.ends_with("modules of at most 10240 bytes, and this one has 10241"),
        "{error}"
    );
    assert_eq!(fs::read_dir(work).unwrap().count(), 1);
    fs::remove_file(work.join("proof-input.json")).unwrap();
    let error = proof_inputs(work, "program", true).unwrap_err();
    assert!(error.starts_with("cannot read the proof input"), "{error}");
}
