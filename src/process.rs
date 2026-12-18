//! Interruptible compiler subprocesses. Signal handlers only publish a number;
//! normal control flow forwards it, reaps children, and unwinds resource guards.
use nix::fcntl::{FcntlArg, OFlag, fcntl};
use nix::libc;
use nix::sys::signal::{Signal, killpg};
use nix::unistd::Pid;
use signal_hook::consts::{SIGHUP, SIGINT, SIGQUIT, SIGTERM};
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::process::CommandExt;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

static SIGNAL: OnceLock<Arc<AtomicUsize>> = OnceLock::new();

pub(crate) fn install() -> io::Result<()> {
    if SIGNAL.get().is_none() {
        let signal = Arc::new(AtomicUsize::new(0));
        for number in [SIGINT, SIGTERM, SIGHUP, SIGQUIT] {
            signal_hook::flag::register_usize(number, signal.clone(), number as usize)?;
        }
        let _ = SIGNAL.set(signal);
    }
    Ok(())
}

fn received() -> usize {
    SIGNAL
        .get()
        .map_or(0, |signal| signal.load(Ordering::Relaxed))
}

pub(crate) fn exit_code() -> i32 {
    match received() {
        0 => 1,
        signal => 128 + signal as i32,
    }
}

pub(crate) fn check() -> io::Result<()> {
    if received() == 0 {
        Ok(())
    } else {
        Err(io::Error::new(
            io::ErrorKind::Interrupted,
            "compilation interrupted",
        ))
    }
}

#[derive(Debug)]
pub(crate) enum CaptureError {
    Interrupted,
    Spawn(io::Error),
    Wait(io::Error),
    Io(io::Error),
    /// Standard output exceeded a `Retention::Complete` limit (in bytes).
    OutputLimit(usize),
}

/// How much of a child's output stream the driver keeps in memory.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Retention {
    /// The caller needs every byte (for example a JSON response). Exceeding the
    /// limit stops the child and fails the capture.
    Complete(usize),
    /// Only diagnostics are needed: keep the last bytes and count the rest.
    Tail(usize),
}

/// Diagnostic streams retain at most this many trailing bytes.
pub(crate) const DIAGNOSTIC_TAIL: usize = 1024 * 1024;

struct Sink {
    bytes: Vec<u8>,
    retention: Retention,
    omitted: u64,
    received: u64,
}

impl Sink {
    fn new(retention: Retention) -> Self {
        Self {
            bytes: Vec::new(),
            retention,
            omitted: 0,
            received: 0,
        }
    }

    fn push(&mut self, chunk: &[u8]) -> Result<(), CaptureError> {
        self.received += chunk.len() as u64;
        match self.retention {
            Retention::Complete(limit) => {
                if chunk.len() > limit - self.bytes.len() {
                    return Err(CaptureError::OutputLimit(limit));
                }
                self.bytes.extend_from_slice(chunk);
            }
            Retention::Tail(limit) => {
                self.bytes.extend_from_slice(chunk);
                // Trim in amortized batches; memory stays below twice the tail.
                if self.bytes.len() > 2 * limit {
                    self.trim(limit);
                }
            }
        }
        Ok(())
    }

    fn trim(&mut self, limit: usize) {
        let excess = self.bytes.len().saturating_sub(limit);
        if excess > 0 {
            self.bytes.drain(..excess);
            self.omitted += excess as u64;
        }
    }

    fn finish(mut self) -> Vec<u8> {
        if let Retention::Tail(limit) = self.retention {
            self.trim(limit);
        }
        if self.omitted == 0 {
            return self.bytes;
        }
        let mut bytes = format!("[{} earlier bytes omitted]\n", self.omitted).into_bytes();
        bytes.extend_from_slice(&self.bytes);
        bytes
    }
}

// Only post-exit cleanup and cancellation have deadlines. A live compiler has
// no wall-clock limit. All pipe operations are nonblocking, including stdin.
const DRAIN_GRACE: Duration = Duration::from_millis(250);
const TERM_GRACE: Duration = Duration::from_secs(1);
const KILL_GRACE: Duration = Duration::from_secs(1);

fn nonblocking(pipe: &impl AsRawFd) -> io::Result<()> {
    let flags = OFlag::from_bits_truncate(fcntl(pipe.as_raw_fd(), FcntlArg::F_GETFL)?);
    fcntl(
        pipe.as_raw_fd(),
        FcntlArg::F_SETFL(flags | OFlag::O_NONBLOCK),
    )?;
    Ok(())
}

fn drain<P: Read>(pipe: &mut Option<P>, sink: &mut Sink) -> Result<(), CaptureError> {
    let Some(reader) = pipe else { return Ok(()) };
    // Bound work per iteration so a continuously writing descendant cannot
    // starve signal handling or cleanup deadlines.
    let mut buffer = [0; 8192];
    for _ in 0..8 {
        match reader.read(&mut buffer) {
            Ok(0) => {
                *pipe = None;
                break;
            }
            Ok(count) => sink.push(&buffer[..count])?,
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => break,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(CaptureError::Io(error)),
        }
    }
    Ok(())
}

#[cfg(test)]
thread_local! {
    static SENT: std::cell::RefCell<Vec<(Pid, Option<Signal>)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Observe termination without releasing the group number. The compiler is the
/// only waiter for each child, and the host restores the default SIGCHLD
/// disposition before spawning. Even an exited leader reserves its PID until
/// the final wait. On ECHILD we no longer own the number.
pub(crate) fn leader_exited(leader: Pid) -> io::Result<bool> {
    loop {
        // SAFETY: waitid writes a siginfo_t, or leaves the zeroed pid on a
        // nonblocking poll with no exit. Only WEXITED reports are requested.
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        let result = unsafe {
            libc::waitid(
                libc::P_PID,
                leader.as_raw() as libc::id_t,
                &mut info,
                libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
            )
        };
        if result == 0 {
            // SAFETY: the initialized child-status record has a pid field.
            return Ok(unsafe { info.si_pid() } == leader.as_raw());
        }
        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
}

// A probe with signal 0 can count the unreaped leader itself. Check whether
// *another* process belongs to the group, even if it closed all its pipes.
#[cfg(target_os = "macos")]
fn other_members(group: Pid) -> io::Result<bool> {
    let mut members = [0 as libc::pid_t; 2];
    // SAFETY: the buffer holds two pids. Any second entry suffices and the
    // kernel returns the number of entries, or -1 on failure.
    let count = unsafe {
        libc::proc_listpgrppids(
            group.as_raw(),
            members.as_mut_ptr().cast(),
            std::mem::size_of_val(&members) as libc::c_int,
        )
    };
    if count < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(members.iter().any(|&pid| pid > 0 && pid != group.as_raw()))
}

#[cfg(not(target_os = "macos"))]
fn other_members(group: Pid) -> io::Result<bool> {
    // Linux has no group-members query. Stream just the numeric directory
    // names and ask for the group, without opening any process's files.
    for entry in std::fs::read_dir("/proc")? {
        let name = entry?.file_name();
        let Some(pid) = name.to_str().and_then(|s| s.parse::<i32>().ok()) else {
            continue;
        };
        let pid = Pid::from_raw(pid);
        if pid != group && nix::unistd::getpgid(Some(pid)) == Ok(group) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn has_descendants(group: Pid) -> io::Result<bool> {
    #[cfg(test)]
    SENT.with(|sent| sent.borrow_mut().push((group, None)));
    other_members(group)
}

/// Only a successful non-reaping wait establishes that this is our group.
/// Once the leader has exited, leave a group without descendants alone (#520).
fn with_reserved_group(group: Pid, send: impl FnOnce(Pid)) {
    match leader_exited(group) {
        Err(_) => return,
        Ok(true) if matches!(has_descendants(group), Ok(false)) => return,
        _ => {}
    }
    send(group)
}

pub(crate) fn signal_group(group: Pid, signal: Signal) {
    with_reserved_group(group, |group| {
        #[cfg(test)]
        SENT.with(|sent| sent.borrow_mut().push((group, Some(signal))));
        let _ = killpg(group, signal);
    });
}

/// Run a compiler subprocess in its own process group. Standard error keeps a
/// bounded tail; `stdout` selects how standard output is retained.
pub(crate) fn capture(
    mut command: Command,
    input: Option<&[u8]>,
    stdout: Retention,
) -> Result<Output, CaptureError> {
    check().map_err(|_| CaptureError::Interrupted)?;
    let mut child = command
        .process_group(0)
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(CaptureError::Spawn)?;
    let group = Pid::from_raw(child.id() as i32);
    let stdout_retention = stdout;
    let result = (|| {
        let mut stdout = child.stdout.take();
        let mut stderr = child.stderr.take();
        let mut stdin = child.stdin.take();
        nonblocking(stdout.as_ref().expect("piped stdout")).map_err(CaptureError::Io)?;
        nonblocking(stderr.as_ref().expect("piped stderr")).map_err(CaptureError::Io)?;
        if let Some(pipe) = &stdin {
            nonblocking(pipe).map_err(CaptureError::Io)?;
        }
        let input = input.unwrap_or_default();
        let mut written = 0;
        let mut output = Sink::new(stdout_retention);
        let mut errors = Sink::new(Retention::Tail(DIAGNOSTIC_TAIL));
        let mut exited = None;
        let mut terminating = None;
        let mut killed = None;
        let mut forced = false;
        loop {
            let transferred = (written, output.received, errors.received);
            let now = Instant::now();
            if terminating.is_none() && received() != 0 {
                let signal = Signal::try_from(received() as i32).unwrap_or(Signal::SIGTERM);
                signal_group(group, signal);
                terminating = Some(now);
            }
            if exited.is_none() && leader_exited(group).map_err(CaptureError::Wait)? {
                exited = Some(now);
            }
            drain(&mut stdout, &mut output)?;
            drain(&mut stderr, &mut errors)?;
            if let Some(pipe) = &mut stdin {
                if written < input.len() {
                    let end = input.len().min(written + 65536);
                    match pipe.write(&input[written..end]) {
                        Ok(count) => written += count,
                        Err(error) if error.kind() == io::ErrorKind::BrokenPipe => {
                            written = input.len()
                        }
                        Err(error)
                            if matches!(
                                error.kind(),
                                io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                            ) => {}
                        Err(error) => return Err(CaptureError::Io(error)),
                    }
                }
                if written == input.len() {
                    stdin = None;
                }
            }
            let io_done = stdout.is_none() && stderr.is_none() && stdin.is_none();
            if exited.is_some()
                && io_done
                && (killed.is_some() || !has_descendants(group).map_err(CaptureError::Io)?)
            {
                break;
            }
            if terminating.is_none()
                && exited.is_some_and(|start| now.duration_since(start) >= DRAIN_GRACE)
            {
                forced = true;
                signal_group(group, Signal::SIGTERM);
                terminating = Some(now);
            }
            if killed.is_none()
                && terminating.is_some_and(|start| now.duration_since(start) >= TERM_GRACE)
            {
                signal_group(group, Signal::SIGKILL);
                killed = Some(now);
            }
            if killed.is_some_and(|start| now.duration_since(start) >= KILL_GRACE) {
                // Dropping our pipe ends also bounds escaped descendants that
                // changed process groups while keeping inherited descriptors.
                forced = true;
                break;
            }
            // Keep servicing ready pipes without imposing a per-chunk delay.
            // Each drain/write remains bounded, so signals and deadlines are
            // checked even when a descendant continuously produces output.
            if (written, output.received, errors.received) == transferred {
                std::thread::sleep(Duration::from_millis(10));
            }
        }
        check().map_err(|_| CaptureError::Interrupted)?;
        if forced {
            return Err(CaptureError::Io(io::Error::other(
                "subprocess exited with surviving descendants or open pipes; forced cleanup was required",
            )));
        }
        Ok((output.finish(), errors.finish()))
    })();
    // Terminal waits below are the last operations on this child. A wait
    // error or an interrupt cannot trigger a signal after either wait.
    match result {
        Ok((stdout, stderr)) => {
            let status = child.wait().map_err(CaptureError::Wait)?;
            Ok(Output {
                status,
                stdout,
                stderr,
            })
        }
        Err(error) => {
            signal_group(group, Signal::SIGKILL);
            // Reap the direct child without an unbounded wait, including I/O/setup
            // errors. No reader or writer threads remain to join.
            let deadline = Instant::now() + KILL_GRACE;
            while Instant::now() < deadline {
                match child.try_wait() {
                    Ok(None) => std::thread::sleep(Duration::from_millis(10)),
                    _ => break,
                }
            }
            Err(error)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capture_preserves_multimegabyte_input_and_output() {
        let bytes = vec![b'x'; 8 * 1024 * 1024];
        let start = Instant::now();
        let output = capture(
            Command::new("cat"),
            Some(&bytes),
            Retention::Complete(bytes.len()),
        )
        .unwrap();
        assert!(output.status.success());
        assert_eq!(output.stdout, bytes);
        assert!(output.stderr.is_empty());
        eprintln!("8 MiB duplex pipe transfer: {:?}", start.elapsed());
    }

    #[test]
    fn cleanup_cannot_follow_a_reused_group_before_its_first_probe() {
        // The fake signal would succeed for the new owner. Never send an
        // actual OS signal, or assume that the number stays unallocated.
        let mut child = Command::new("true").process_group(0).spawn().unwrap();
        let group = Pid::from_raw(child.id() as i32);
        let deadline = Instant::now() + Duration::from_secs(5);
        while !leader_exited(group).unwrap() {
            assert!(Instant::now() < deadline);
            std::thread::yield_now();
        }
        assert!(
            leader_exited(group).unwrap(),
            "the observation must not reap"
        );
        assert!(child.wait().unwrap().success());
        SENT.with(|sent| sent.borrow_mut().clear());
        with_reserved_group(group, |_| panic!("signaled the new owner"));
        SENT.with(|sent| assert!(sent.borrow().is_empty(), "probed the new owner"));
    }

    #[test]
    fn cleanup_never_signals_an_emptied_process_group() {
        // The direct child exits only after a descendant has left its process
        // group (setsid) while keeping the stdout/stderr pipes open. The group ID
        // has no other members, so cleanup must not send SIGTERM/SIGKILL to it.
        let directory = std::env::temp_dir().join(format!(
            "vastitas-process-test-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        std::fs::create_dir_all(&directory).unwrap();
        let marker = directory.join("escaped");
        // The wait for the marker is bounded (#678). If the Python child never
        // writes it, or the directory is gone, the shell gives up after 6000
        // polls, at least 60 s. The test then fails, and a killed run leaves
        // no shell that polls forever.
        let mut command = Command::new("sh");
        command.env("MARKER", &marker).args([
            "-c",
            "python3 -c 'import os, sys, time; os.setsid(); print(os.getpid(), file=open(os.environ[\"MARKER\"] + \".tmp\", \"w\")); os.rename(os.environ[\"MARKER\"] + \".tmp\", os.environ[\"MARKER\"]); time.sleep(4)' &\n\
             polls=0\n\
             while [ ! -f \"$MARKER\" ]; do\n\
             if [ \"$polls\" -ge 6000 ] || [ ! -d \"${MARKER%/*}\" ]; then exit 1; fi\n\
             polls=$((polls + 1))\n\
             sleep 0.01\n\
             done\nexit 0\n",
        ]);
        SENT.with(|sent| sent.borrow_mut().clear());
        let start = Instant::now();
        let error = capture(command, None, Retention::Tail(1024)).unwrap_err();
        let elapsed = start.elapsed();
        let sent = SENT.with(|sent| sent.take());
        if let Ok(pid) = std::fs::read_to_string(&marker) {
            let _ =
                nix::sys::signal::kill(Pid::from_raw(pid.trim().parse().unwrap()), Signal::SIGKILL);
        }
        let _ = std::fs::remove_dir_all(&directory);
        assert!(
            matches!(&error, CaptureError::Io(error) if error.to_string().contains("forced cleanup")),
            "{error:?}"
        );
        assert!(elapsed < Duration::from_secs(4), "{elapsed:?}");
        assert!(!sent.is_empty());
        assert!(
            sent.iter().all(|(_, signal)| signal.is_none()),
            "signals sent to an emptied process group: {sent:?}"
        );
    }

    #[test]
    fn capture_bounds_retained_output() {
        let mut command = Command::new("sh");
        command.args([
            "-c",
            "head -c 3000000 /dev/zero | tr '\\0' a; head -c 3000000 /dev/zero | tr '\\0' b >&2; printf end >&2",
        ]);
        let output = capture(command, None, Retention::Tail(1000)).unwrap();
        assert!(output.status.success());
        assert_eq!(
            output.stdout,
            [
                b"[2999000 earlier bytes omitted]\n".as_slice(),
                &[b'a'; 1000]
            ]
            .concat()
        );
        let omitted = format!("[{} earlier bytes omitted]\n", 3_000_003 - DIAGNOSTIC_TAIL);
        assert!(output.stderr.starts_with(omitted.as_bytes()));
        assert_eq!(output.stderr.len(), omitted.len() + DIAGNOSTIC_TAIL);
        assert!(output.stderr.ends_with(b"bbbend"));

        let mut command = Command::new("sh");
        command.args(["-c", "exec yes"]);
        let start = Instant::now();
        let error = capture(command, None, Retention::Complete(1 << 20)).unwrap_err();
        assert!(matches!(error, CaptureError::OutputLimit(limit) if limit == 1 << 20));
        assert!(start.elapsed() < Duration::from_secs(10));
    }
}
