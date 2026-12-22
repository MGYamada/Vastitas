//! Measured proof workers (#282). A port of `measure` and `checked_count` in
//! `experiments/compiler_validation/reduction/run.py` and of `proof_slot` in
//! `scripts/proof_worker.py`. Each worker leads its own session under one
//! cross-process slot, with a wall-clock limit that kills its whole process
//! group and `wait4` resource figures. A signal to the compiler kills and reaps
//! the running worker group before the error returns.
use crate::process;
use nix::errno::Errno;
use nix::fcntl::{FcntlArg, FdFlag, OFlag, fcntl};
use nix::libc;
use nix::sys::signal::Signal;
use nix::unistd::{Pid, setsid};
use serde::Serialize;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt;
use std::fs::File;
use std::io::{self, Read};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

/// Why a verification stage stopped.
#[derive(Debug)]
pub(super) enum Error {
    /// A check rejected an input or a tool result (the reference's
    /// `ValueError`); the text is the reference's reason.
    Rejected(String),
    /// An operating-system operation failed (the reference's `OSError`),
    /// labelled with what was being done.
    Io(String, io::Error),
    /// A signal asked the compiler to stop. Every worker started here was
    /// killed and reaped first.
    Interrupted,
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rejected(reason) => formatter.write_str(reason),
            Self::Io(context, error) => write!(formatter, "{context}: {error}"),
            Self::Interrupted => formatter.write_str("verification interrupted"),
        }
    }
}

/// Reject with `message` unless `condition` holds (`require` in `fast_check.py`).
pub(super) fn require(condition: bool, message: impl Into<String>) -> Result<(), Error> {
    if condition {
        Ok(())
    } else {
        Err(Error::Rejected(message.into()))
    }
}

/// Label an operating-system error with what was being done.
pub(super) fn io_error(context: impl Into<String>) -> impl FnOnce(io::Error) -> Error {
    let context = context.into();
    move |error| Error::Io(context, error)
}

#[cfg(not(test))]
fn interrupted() -> bool {
    process::interrupted()
}

#[cfg(test)]
fn interrupted() -> bool {
    let injected = testing::INTERRUPT_AT.with(|at| at.get().is_some_and(|at| Instant::now() >= at));
    injected || process::interrupted()
}

/// Return `Error::Interrupted` once a signal asked the compiler to stop.
pub(super) fn check_interrupt() -> Result<(), Error> {
    if interrupted() {
        Err(Error::Interrupted)
    } else {
        Ok(())
    }
}

/// A worker's complete environment.
pub(super) type Environment = BTreeMap<OsString, OsString>;

/// Outcome of a measured worker: passed exactly when it exited with status 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Status {
    Passed,
    Failed,
}

/// The record of one measured worker, with the reference's fields and order.
/// Logs stay in the private directory; the record holds no paths.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub(super) struct Phase {
    pub(super) phase: String,
    /// The exit status, or the negated signal number that terminated it.
    pub(super) exit_code: i32,
    pub(super) timed_out: bool,
    pub(super) wall_seconds: f64,
    pub(super) user_seconds: f64,
    pub(super) system_seconds: f64,
    pub(super) peak_rss_bytes: u64,
    pub(super) peak_rss_scope: &'static str,
    pub(super) status: Status,
}

const PEAK_RSS_SCOPE: &str = "wait4 maximum resident set; not summed concurrent process memory";
/// `ru_maxrss` is in bytes on Apple platforms and in KiB elsewhere.
const RSS_UNIT: u64 = if cfg!(target_vendor = "apple") {
    1
} else {
    1024
};
/// Poll interval of a running worker and of a busy proof slot.
const POLL: Duration = Duration::from_millis(20);

/// A held compiler-proof slot. Workers inherit its descriptor, so the lock is
/// released only when this handle and every worker holding it have closed it.
pub(super) struct Slot(File);

/// Lean acquires the shared per-user lock. Tests pass a private home.
pub(super) fn proof_slot() -> Result<Slot, Error> {
    #[cfg(test)]
    let path = testing::SLOT_HOME
        .with(|slot| slot.borrow().clone())
        .expect("unit tests use a private proof slot");
    #[cfg(test)]
    let name = std::os::unix::ffi::OsStrExt::as_bytes(path.as_os_str());
    #[cfg(not(test))]
    let name = &[];
    let result = crate::host::lock(name).map_err(|err| {
        if process::interrupted() {
            Error::Interrupted
        } else if err == "invalid compiler-proof worker lock" {
            Error::Rejected(err)
        } else {
            // The Lean text names the lock, its path and what it needs.
            Error::Io("cannot start a proof worker".into(), io::Error::other(err))
        }
    })?;
    // SAFETY: Files.lock transfers sole ownership of the open descriptor.
    // Workers inherit a duplicate. No holder explicitly unlocks the file.
    Ok(Slot(unsafe { File::from_raw_fd(result.first as i32) }))
}

/// Run and measure one worker (`measure`). Under the proof slot, the worker
/// starts in `run_from` (default `work`) with exactly `env`, reads `/dev/null`,
/// writes standard output to `stdout` (default `work/<name>.stdout`) and
/// standard error to `work/<name>.stderr`, leads its own session and inherits
/// the slot descriptor. At `timeout` its whole process group is killed. The
/// record holds `wait4` figures of the direct child. On a signal the group is
/// killed and reaped and `Error::Interrupted` returns.
pub(super) fn measure(
    command: &[OsString],
    work: &Path,
    env: &Environment,
    name: &str,
    timeout: Duration,
    stdout: Option<&Path>,
    run_from: Option<&Path>,
) -> Result<Phase, Error> {
    let Some((program, arguments)) = command.split_first() else {
        return Err(Error::Rejected(format!("{name}: empty worker command")));
    };
    let output_path = stdout.map_or_else(|| work.join(format!("{name}.stdout")), Path::to_path_buf);
    let error_path = work.join(format!("{name}.stderr"));
    check_interrupt()?;
    let slot = proof_slot()?;
    let output =
        File::create(&output_path).map_err(io_error(format!("cannot create the {name} output")))?;
    let errors = File::create(&error_path)
        .map_err(io_error(format!("cannot create the {name} diagnostics")))?;
    // No worker starts after a signal, including one received while waiting.
    check_interrupt()?;
    let started = Instant::now();
    let mut worker = Command::new(program);
    worker
        .args(arguments)
        .current_dir(run_from.unwrap_or(work))
        .env_clear()
        .envs(env)
        .stdin(Stdio::null())
        .stdout(output)
        .stderr(errors);
    let descriptor = slot.0.as_raw_fd();
    // SAFETY: between fork and exec the hook calls only setsid and fcntl, both
    // async-signal-safe, and allocates nothing.
    unsafe {
        worker.pre_exec(move || {
            setsid()?;
            fcntl(descriptor, FcntlArg::F_SETFD(FdFlag::empty()))?;
            Ok(())
        });
    }
    let child = worker
        .spawn()
        .map_err(io_error(format!("cannot start {name}")))?;
    let pid = Pid::from_raw(child.id() as i32);
    let (status, usage, timed_out) = supervise(pid, started, timeout)?;
    drop(slot);
    let exit_code = wait_exit_code(status)?;
    Ok(Phase {
        phase: name.to_owned(),
        exit_code,
        timed_out,
        wall_seconds: started.elapsed().as_secs_f64(),
        user_seconds: seconds(usage.ru_utime),
        system_seconds: seconds(usage.ru_stime),
        peak_rss_bytes: u64::try_from(usage.ru_maxrss)
            .unwrap_or(0)
            .saturating_mul(RSS_UNIT),
        peak_rss_scope: PEAK_RSS_SCOPE,
        status: if exit_code == 0 {
            Status::Passed
        } else {
            Status::Failed
        },
    })
}

/// Wait until the worker exits, its deadline passes (the group is killed and
/// the child reaped) or a signal arrives (likewise, then `Interrupted`).
/// Returns the wait status, resource usage and whether the deadline passed.
fn supervise(
    pid: Pid,
    started: Instant,
    timeout: Duration,
) -> Result<(i32, libc::rusage, bool), Error> {
    loop {
        match wait4(pid, true) {
            Ok(Some((status, usage))) => return Ok((status, usage, false)),
            Ok(None) => {}
            Err(error) => {
                kill_and_reap(pid);
                return Err(Error::Io("cannot wait for a proof worker".into(), error));
            }
        }
        if interrupted() {
            kill_and_reap(pid);
            return Err(Error::Interrupted);
        }
        if started.elapsed() >= timeout {
            // The unreaped child reserves its group ID, so the signal reaches
            // only the worker's group.
            process::signal_group(pid, Signal::SIGKILL);
            return match wait4(pid, false) {
                Ok(Some((status, usage))) => Ok((status, usage, true)),
                Ok(None) => Err(Error::Rejected(
                    "a killed proof worker was not reaped".into(),
                )),
                Err(error) => Err(Error::Io("cannot reap a proof worker".into(), error)),
            };
        }
        std::thread::sleep(POLL);
    }
}

/// Kill the worker's group while its unreaped child still reserves the group
/// ID, then reap the child.
fn kill_and_reap(pid: Pid) {
    process::signal_group(pid, Signal::SIGKILL);
    let _ = wait4(pid, false);
}

/// `wait4` on the worker, retrying `EINTR`. With `nohang`, `None` while it runs.
fn wait4(pid: Pid, nohang: bool) -> io::Result<Option<(i32, libc::rusage)>> {
    let options = if nohang { libc::WNOHANG } else { 0 };
    loop {
        let mut status = 0;
        // SAFETY: rusage holds only integers, for which zero bytes are valid.
        let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
        // SAFETY: both pointers are valid for writes during the call.
        let reaped = unsafe { libc::wait4(pid.as_raw(), &mut status, options, &mut usage) };
        match reaped {
            -1 => {
                let error = io::Error::last_os_error();
                if error.kind() != io::ErrorKind::Interrupted {
                    return Err(error);
                }
            }
            0 => return Ok(None),
            _ => return Ok(Some((status, usage))),
        }
    }
}

/// `os.waitstatus_to_exitcode`: the exit status, or the negated signal.
fn wait_exit_code(status: i32) -> Result<i32, Error> {
    if libc::WIFEXITED(status) {
        Ok(libc::WEXITSTATUS(status))
    } else if libc::WIFSIGNALED(status) {
        Ok(-libc::WTERMSIG(status))
    } else {
        Err(Error::Rejected(
            "unexpected proof worker wait status".into(),
        ))
    }
}

fn seconds(time: libc::timeval) -> f64 {
    time.tv_sec as f64 + time.tv_usec as f64 / 1_000_000.0
}

/// The declaration count of nanoda's exact success message (`checked_count`):
/// standard output is exactly `Checked N declarations with no errors\n`, with
/// N in canonical decimal and equal to `expected`, and standard error is
/// blank in the sense of Python's `str.strip`.
pub(super) fn checked_count(
    output: &str,
    stderr: &Path,
    expected: u64,
) -> Result<Option<u64>, Error> {
    if expected == 0 || output != format!("Checked {expected} declarations with no errors\n") {
        return Ok(None);
    }
    let blank = File::open(stderr)
        .and_then(blank_log)
        .map_err(io_error("cannot read nanoda diagnostics"))?;
    Ok(blank.then_some(expected))
}

// A diagnostic can follow an arbitrarily long run of whitespace. Keep at
// most one unfinished UTF-8 character across reads and reject invalid bytes.
fn blank_log(mut reader: impl Read) -> io::Result<bool> {
    let mut buffer = [0; 8192];
    let mut pending = 0;
    loop {
        let n = match reader.read(&mut buffer[pending..]) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            other => other?,
        };
        if n == 0 {
            return Ok(pending == 0);
        }
        let end = pending + n;
        let valid = match str::from_utf8(&buffer[..end]) {
            Ok(text) => text,
            Err(e) if e.error_len().is_none() => {
                str::from_utf8(&buffer[..e.valid_up_to()]).expect("valid UTF-8 prefix")
            }
            Err(_) => return Ok(false),
        };
        if !valid.chars().all(python_space) {
            return Ok(false);
        }
        pending = end - valid.len();
        buffer.copy_within(end - pending..end, 0);
    }
}

/// Python's `str.isspace`: Unicode white space and the separators U+001C..U+001F.
fn python_space(character: char) -> bool {
    character.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&character)
}

/// Output of `capture`: the exit code (or negated signal) and the first
/// `limit` bytes of each stream, with whether more bytes followed.
#[derive(Debug)]
pub(super) struct Captured {
    pub(super) exit_code: i32,
    pub(super) stdout: Vec<u8>,
    pub(super) stdout_truncated: bool,
    pub(super) stderr: Vec<u8>,
    pub(super) stderr_truncated: bool,
}

/// One piped stream of `capture`. It retains a bounded prefix and reads and
/// discards the rest, so the child never blocks on a full pipe.
struct Sink<R> {
    pipe: Option<R>,
    bytes: Vec<u8>,
    truncated: bool,
    limit: usize,
}

impl<R: Read + AsRawFd> Sink<R> {
    fn new(pipe: Option<R>, limit: usize) -> Self {
        Self {
            pipe,
            bytes: Vec::new(),
            truncated: false,
            limit,
        }
    }

    fn nonblocking(&self) -> Result<(), Error> {
        if let Some(pipe) = &self.pipe {
            let failed = |error: Errno| Error::Io("cannot configure a pipe".into(), error.into());
            let flags = OFlag::from_bits_truncate(
                fcntl(pipe.as_raw_fd(), FcntlArg::F_GETFL).map_err(failed)?,
            );
            fcntl(
                pipe.as_raw_fd(),
                FcntlArg::F_SETFL(flags | OFlag::O_NONBLOCK),
            )
            .map_err(failed)?;
        }
        Ok(())
    }

    /// Read what is available, a bounded amount per call so that deadlines and
    /// signals are still checked. Returns whether any bytes arrived.
    fn drain(&mut self) -> Result<bool, Error> {
        let Some(reader) = &mut self.pipe else {
            return Ok(false);
        };
        let mut buffer = [0; 8192];
        let mut progress = false;
        for _ in 0..8 {
            match reader.read(&mut buffer) {
                Ok(0) => {
                    self.pipe = None;
                    break;
                }
                Ok(count) => {
                    progress = true;
                    let kept = count.min(self.limit - self.bytes.len());
                    self.bytes.extend_from_slice(&buffer[..kept]);
                    self.truncated |= kept < count;
                }
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => break,
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(Error::Io("cannot read a pipe".into(), error)),
            }
        }
        Ok(progress)
    }
}

/// Run a short command with piped output, as `subprocess.run(...,
/// capture_output=True, timeout=...)` does for identity probes and the
/// standard export. The command leads its own session and reads `/dev/null`.
/// Each stream keeps its first `limit` bytes. At `timeout`, or on a signal, an
/// unreaped child's group is killed and the child reaped before the error
/// returns. `label` names the command in errors.
pub(super) fn capture(
    mut command: Command,
    label: &str,
    timeout: Duration,
    limit: usize,
) -> Result<Captured, Error> {
    check_interrupt()?;
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    // SAFETY: setsid is async-signal-safe, and the hook allocates nothing.
    unsafe {
        command.pre_exec(|| {
            setsid()?;
            Ok(())
        });
    }
    let started = Instant::now();
    let mut child = command
        .spawn()
        .map_err(io_error(format!("cannot start {label}")))?;
    let pid = Pid::from_raw(child.id() as i32);
    let mut stdout = Sink::new(child.stdout.take(), limit);
    let mut stderr = Sink::new(child.stderr.take(), limit);
    let mut exited = false;
    let result = (|| {
        stdout.nonblocking()?;
        stderr.nonblocking()?;
        loop {
            let progress = stdout.drain()? | stderr.drain()?;
            if !exited {
                exited = process::leader_exited(pid)
                    .map_err(io_error(format!("cannot wait for {label}")))?;
            }
            if exited && stdout.pipe.is_none() && stderr.pipe.is_none() {
                return Ok(());
            }
            check_interrupt()?;
            if started.elapsed() >= timeout {
                return Err(Error::Rejected(format!(
                    "{label} timed out after {} seconds",
                    timeout.as_secs_f64()
                )));
            }
            if !progress {
                std::thread::sleep(Duration::from_millis(10));
            }
        }
    })();
    match result {
        Ok(()) => Ok(Captured {
            exit_code: status_code(
                child
                    .wait()
                    .map_err(io_error(format!("cannot reap {label}")))?,
            ),
            stdout: stdout.bytes,
            stdout_truncated: stdout.truncated,
            stderr: stderr.bytes,
            stderr_truncated: stderr.truncated,
        }),
        Err(error) => {
            process::signal_group(pid, Signal::SIGKILL);
            let _ = child.wait();
            Err(error)
        }
    }
}

fn status_code(status: ExitStatus) -> i32 {
    status
        .code()
        .or_else(|| status.signal().map(|signal| -signal))
        .unwrap_or(i32::MIN)
}

#[cfg(test)]
pub(super) mod testing {
    use crate::driver::PrivateDirectory;
    use std::cell::{Cell, RefCell};
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    thread_local! {
        /// The proof slot of this test thread.
        pub(super) static SLOT_HOME: RefCell<Option<PathBuf>> = const { RefCell::new(None) };
        /// When this test thread's simulated signal arrives.
        pub(super) static INTERRUPT_AT: Cell<Option<Instant>> = const { Cell::new(None) };
    }

    /// A private directory, with a private proof slot for this test thread, so
    /// that unit tests never wait for real proof workers.
    pub(crate) fn workspace() -> PrivateDirectory {
        let directory = PrivateDirectory::create("E_TEST", "test directory").unwrap();
        SLOT_HOME.with(|current| *current.borrow_mut() = Some(directory.0.clone()));
        directory
    }

    /// Simulate a signal to the compiler at `at` on this test thread.
    pub(crate) fn interrupt_at(at: Option<Instant>) {
        INTERRUPT_AT.with(|current| current.set(at));
    }

    /// Install an executable script. A copying child writes it, so this
    /// multithreaded process never holds a writable descriptor of a file that
    /// a concurrently forked child could keep open while it is executed
    /// (`ETXTBSY`).
    pub(crate) fn executable(path: &Path, script: &str) {
        let source = path.with_extension("source");
        fs::write(&source, script).unwrap();
        assert!(
            Command::new("cp")
                .arg(&source)
                .arg(path)
                .status()
                .unwrap()
                .success()
        );
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
        fs::remove_file(source).unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::testing::{interrupt_at, workspace};
    use super::*;
    use nix::fcntl::FlockArg;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;

    fn command(arguments: &[&str]) -> Vec<OsString> {
        arguments.iter().map(OsString::from).collect()
    }

    fn shell(script: &str) -> Vec<OsString> {
        command(&["/bin/sh", "-c", script])
    }

    fn inherited() -> Environment {
        std::env::vars_os().collect()
    }

    /// Whether the process is gone or a zombie, within a few seconds.
    fn ended(pid: i32) -> bool {
        let deadline = Instant::now() + Duration::from_secs(5);
        while Instant::now() < deadline {
            if nix::sys::signal::kill(Pid::from_raw(pid), None) == Err(Errno::ESRCH) {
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
    fn measure_records_exit_codes_and_output_files() {
        let directory = workspace();
        let work = &directory.0;
        let failed = measure(
            &shell("printf out; printf err >&2; exit 3"),
            work,
            &inherited(),
            "failing",
            Duration::from_secs(30),
            None,
            None,
        )
        .unwrap();
        assert_eq!(failed.phase, "failing");
        assert_eq!((failed.exit_code, failed.timed_out), (3, false));
        assert_eq!(failed.status, Status::Failed);
        assert_eq!(failed.peak_rss_scope, PEAK_RSS_SCOPE);
        assert_eq!(fs::read(work.join("failing.stdout")).unwrap(), b"out");
        assert_eq!(fs::read(work.join("failing.stderr")).unwrap(), b"err");

        let destination = work.join("image.ndjson");
        let elsewhere = work.join("elsewhere");
        fs::create_dir(&elsewhere).unwrap();
        let passed = measure(
            &shell("pwd; printf diagnostics >&2"),
            work,
            &inherited(),
            "passing",
            Duration::from_secs(30),
            Some(&destination),
            Some(&elsewhere),
        )
        .unwrap();
        assert_eq!((passed.exit_code, passed.status), (0, Status::Passed));
        assert!(passed.peak_rss_bytes > 0 && passed.wall_seconds >= 0.0);
        let printed = fs::read_to_string(&destination).unwrap();
        assert_eq!(
            Path::new(printed.trim_end()).canonicalize().unwrap(),
            elsewhere.canonicalize().unwrap()
        );
        assert!(!work.join("passing.stdout").exists());
        assert_eq!(
            fs::read(work.join("passing.stderr")).unwrap(),
            b"diagnostics"
        );

        let signaled = measure(
            &shell("kill -TERM $$"),
            work,
            &inherited(),
            "signaled",
            Duration::from_secs(30),
            None,
            None,
        )
        .unwrap();
        assert_eq!(signaled.exit_code, -libc::SIGTERM);
        assert_eq!(signaled.status, Status::Failed);
        let record = serde_json::to_value(&signaled).unwrap();
        let keys: Vec<_> = record.as_object().unwrap().keys().cloned().collect();
        assert_eq!(keys.len(), 9);
        assert_eq!(record["status"], "failed");
    }

    #[test]
    fn measure_passes_exactly_the_given_environment() {
        let directory = workspace();
        let env = Environment::from([("ONLY".into(), "value".into())]);
        let phase = measure(
            &command(&["/usr/bin/env"]),
            &directory.0,
            &env,
            "env",
            Duration::from_secs(30),
            None,
            None,
        )
        .unwrap();
        assert_eq!(phase.status, Status::Passed);
        assert_eq!(
            fs::read(directory.0.join("env.stdout")).unwrap(),
            b"ONLY=value\n"
        );
    }

    #[test]
    fn measure_timeout_kills_the_worker_group() {
        let directory = workspace();
        let work = &directory.0;
        let start = Instant::now();
        let phase = measure(
            &shell("sleep 30 & echo $! > descendant; wait"),
            work,
            &inherited(),
            "slow",
            Duration::from_millis(300),
            None,
            None,
        )
        .unwrap();
        assert!(start.elapsed() < Duration::from_secs(10));
        assert!(phase.timed_out);
        assert_eq!(phase.exit_code, -libc::SIGKILL);
        assert_eq!(phase.status, Status::Failed);
        assert!(ended(pid_in(&work.join("descendant"))));
    }

    #[test]
    fn signal_kills_and_reaps_the_worker_group() {
        let directory = workspace();
        let work = &directory.0;
        interrupt_at(Some(Instant::now() + Duration::from_millis(300)));
        let start = Instant::now();
        let result = measure(
            &shell("sleep 30 & echo $! > descendant; wait"),
            work,
            &inherited(),
            "interrupted",
            Duration::from_secs(60),
            None,
            None,
        );
        interrupt_at(None);
        assert!(matches!(result, Err(Error::Interrupted)), "{result:?}");
        assert!(start.elapsed() < Duration::from_secs(10));
        assert!(ended(pid_in(&work.join("descendant"))));
        // No worker starts after a signal.
        interrupt_at(Some(Instant::now()));
        let result = measure(
            &shell("touch started"),
            work,
            &inherited(),
            "late",
            Duration::from_secs(60),
            None,
            None,
        );
        interrupt_at(None);
        assert!(matches!(result, Err(Error::Interrupted)), "{result:?}");
        assert!(!work.join("started").exists());
    }

    #[test]
    fn workers_hold_the_inherited_slot() {
        let directory = workspace();
        let work = &directory.0;
        let phase = measure(
            &shell("sleep 30 >/dev/null 2>&1 & echo $! > descendant"),
            work,
            &inherited(),
            "detached",
            Duration::from_secs(30),
            None,
            None,
        )
        .unwrap();
        assert_eq!(phase.status, Status::Passed);
        let descendant = pid_in(&work.join("descendant"));
        // The compiler closed its descriptor; the worker's descendant still
        // holds the lock through the inherited one.
        let probe = File::open(work.join(".vastitas/proof-slot.lock")).unwrap();
        #[allow(deprecated)]
        let busy = nix::fcntl::flock(probe.as_raw_fd(), FlockArg::LockExclusiveNonblock);
        let _ = nix::sys::signal::kill(Pid::from_raw(descendant), Signal::SIGKILL);
        assert_eq!(busy, Err(Errno::EWOULDBLOCK));
        assert!(ended(descendant));
        drop(probe);
        let slot = proof_slot().unwrap();
        drop(slot);
    }

    #[test]
    fn proof_slot_requires_a_private_singly_linked_file() {
        let directory = workspace();
        let lock = directory.0.join(".vastitas/proof-slot.lock");
        drop(proof_slot().unwrap());
        assert_eq!(
            fs::metadata(&lock).unwrap().permissions().mode() & 0o777,
            0o600
        );
        fs::hard_link(&lock, directory.0.join("alias")).unwrap();
        let error = proof_slot().err().unwrap();
        assert_eq!(error.to_string(), "invalid compiler-proof worker lock");
        fs::remove_file(&lock).unwrap();
        std::os::unix::fs::symlink(directory.0.join("alias"), &lock).unwrap();
        assert!(matches!(proof_slot(), Err(Error::Io(..))));
        let error = measure(
            &shell("true"),
            &directory.0,
            &inherited(),
            "unlocked",
            Duration::from_secs(30),
            None,
            None,
        )
        .unwrap_err();
        assert!(matches!(error, Error::Io(..)));
        assert!(!directory.0.join("unlocked.stdout").exists());
    }

    #[test]
    fn proof_slot_rejects_shared_and_redirected_directories() {
        let directory = workspace();
        let slot = directory.0.join(".vastitas");
        let other = directory.0.join("other");
        fs::create_dir(&other).unwrap();
        fs::set_permissions(&other, fs::Permissions::from_mode(0o700)).unwrap();
        std::os::unix::fs::symlink(&other, &slot).unwrap();
        assert!(proof_slot().is_err());
        assert!(!other.join("proof-slot.lock").exists());
        fs::remove_file(&slot).unwrap();
        fs::create_dir(&slot).unwrap();
        fs::set_permissions(&slot, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(proof_slot().is_err());
        assert!(!slot.join("proof-slot.lock").exists());
    }

    /// A read-only account home, as in a container without a user directory
    /// (#1153): the error names the lock once, says what it needs, and creates
    /// no lock in another place.
    #[test]
    fn proof_slot_names_the_lock_of_an_unwritable_home() {
        let directory = workspace();
        // The superuser of a container writes to every directory: use a home
        // that does not exist as well.
        let absent = directory.0.join("absent");
        let sealed = directory.0.join("sealed");
        fs::create_dir(&sealed).unwrap();
        fs::set_permissions(&sealed, fs::Permissions::from_mode(0o500)).unwrap();
        let writable = fs::write(sealed.join("probe"), "").is_ok();
        for home in [&absent, &sealed] {
            if home == &sealed && writable {
                continue;
            }
            super::testing::SLOT_HOME.with(|slot| *slot.borrow_mut() = Some(home.clone()));
            let error = proof_slot().err().unwrap();
            assert!(matches!(error, Error::Io(..)), "{error}");
            let text = error.to_string();
            let start = format!(
                "cannot start a proof worker: cannot open the compiler-proof worker lock {}: ",
                home.join(".vastitas/proof-slot.lock").display()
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

    #[test]
    fn checked_count_requires_the_exact_success_message() {
        let work = workspace();
        let path = work.0.join("nanoda.stderr");
        let check = |output: &str, errors: &str, expected| {
            fs::write(&path, errors).unwrap();
            checked_count(output, &path, expected).unwrap()
        };
        let ok = "Checked 1371 declarations with no errors\n";
        assert_eq!(check(ok, "", 1371), Some(1371));
        assert_eq!(check(ok, " \n\t\u{1c}\u{a0}", 1371), Some(1371));
        assert_eq!(check(ok, "warning\n", 1371), None);
        assert_eq!(check(ok, "\u{fffd}", 1371), None);
        assert_eq!(check(ok, "", 1370), None);
        assert_eq!(
            check("Checked 0 declarations with no errors\n", "", 0),
            None
        );
        assert_eq!(
            check("Checked 01 declarations with no errors\n", "", 1),
            None
        );
        assert_eq!(
            check("Checked 1371 declarations with no errors", "", 1371),
            None
        );
        assert_eq!(
            check("Checked 1371 declarations with no errors\n\n", "", 1371),
            None
        );
        assert_eq!(
            check(" Checked 1371 declarations with no errors\n", "", 1371),
            None
        );
        assert_eq!(
            check("Checked +1 declarations with no errors\n", "", 1),
            None
        );
        assert_eq!(
            check(
                "Checked 99999999999999999999999 declarations with no errors\n",
                "",
                1
            ),
            None
        );
    }

    #[test]
    fn nanoda_checks_the_entire_log_including_split_utf8() {
        let work = workspace();
        let path = work.0.join("nanoda.stderr");
        let check = |bytes: &[u8]| {
            fs::write(&path, bytes).unwrap();
            checked_count("Checked 7 declarations with no errors\n", &path, 7).unwrap()
        };
        for length in [4799, 4800, 8190, 8191, 8192, 65535] {
            let blank = format!("{}\u{3000}\n", " ".repeat(length));
            assert_eq!(check(blank.as_bytes()), Some(7));
            assert_eq!(check(format!("{blank}warning\n").as_bytes()), None);
        }
        assert_eq!(check(b" \xe3\x80"), None);
        assert_eq!(check(b" \xff "), None);
    }

    #[test]
    fn capture_bounds_output_and_time() {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "printf 0123456789; printf ab >&2; exit 4"]);
        let captured = capture(command, "probe", Duration::from_secs(30), 4).unwrap();
        assert_eq!(captured.exit_code, 4);
        assert_eq!(
            (captured.stdout.as_slice(), captured.stdout_truncated),
            (b"0123".as_slice(), true)
        );
        assert_eq!(
            (captured.stderr.as_slice(), captured.stderr_truncated),
            (b"ab".as_slice(), false)
        );

        let mut command = Command::new("/bin/sh");
        command.args(["-c", "sleep 30"]);
        let start = Instant::now();
        let error = capture(command, "sleeper", Duration::from_millis(200), 4).unwrap_err();
        assert_eq!(error.to_string(), "sleeper timed out after 0.2 seconds");
        assert!(start.elapsed() < Duration::from_secs(10));

        let missing = Command::new("/nonexistent/vastitas-probe");
        let error = capture(missing, "missing", Duration::from_secs(1), 4).unwrap_err();
        assert!(
            error.to_string().starts_with("cannot start missing: "),
            "{error}"
        );
    }
}
