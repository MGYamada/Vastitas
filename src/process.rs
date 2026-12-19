//! Temporary adapters for the Rust link command and measured proof workers.
//! cli/Process.lean owns process groups, pipes and interrupt handling.
use crate::host;
use nix::sys::signal::Signal;
use nix::unistd::Pid;
use std::io;

pub(crate) fn interrupted() -> bool {
    !host::interrupted().is_ok_and(|reply| reply.first == 0)
}

pub(crate) fn leader_exited(leader: Pid) -> io::Result<bool> {
    host::poll(leader.as_raw() as u64)
        .map(|reply| reply.first != 0)
        .map_err(io::Error::other)
}

pub(crate) fn signal_group(group: Pid, signal: Signal) {
    let _ = host::signal(group.as_raw() as u64, signal as u64);
}

#[cfg(any(test, feature = "llvm-native"))]
pub(crate) use command::*;

#[cfg(any(test, feature = "llvm-native"))]
mod command {
    use crate::host;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{Command, ExitStatus, Output};

    pub(crate) enum Retention {
        Complete(usize),
        Tail(usize),
    }

    pub(crate) const DIAGNOSTIC_TAIL: usize = 1024 * 1024;

    pub(crate) fn capture(
        command: Command,
        label: &str,
        input: Option<&[u8]>,
        stdout: Retention,
    ) -> Result<Output, String> {
        let args: Vec<_> = std::iter::once(command.get_program())
            .chain(command.get_args())
            .map(OsStrExt::as_bytes)
            .collect();
        let updates: Vec<_> = command
            .get_envs()
            .map(|(key, value)| {
                let mut bytes = key.as_bytes().to_vec();
                if let Some(value) = value {
                    bytes.push(b'=');
                    bytes.extend_from_slice(value.as_bytes());
                }
                bytes
            })
            .collect();
        let (limit, tail) = match stdout {
            Retention::Complete(n) => (n, 0),
            Retention::Tail(n) => (n, 1),
        };
        let reply = host::tool(
            label.as_bytes(),
            &args,
            &updates.iter().map(Vec::as_slice).collect::<Vec<_>>(),
            command
                .get_current_dir()
                .map_or(&[], |d| d.as_os_str().as_bytes()),
            input.unwrap_or_default(),
            limit as u64,
            tail,
        )?;
        Ok(Output {
            status: ExitStatus::from_raw(reply.first as i32),
            stdout: reply.data().to_vec(),
            stderr: reply.extra().to_vec(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::process::CommandExt;
    use std::process::Command;
    use std::time::{Duration, Instant};

    fn observations() -> (u32, u32) {
        unsafe extern "C" {
            fn vhost_process_observations() -> u64;
        }
        // The hook reads only this thread's counts. It never sends a signal.
        let counts = unsafe { vhost_process_observations() };
        ((counts >> 32) as u32, counts as u32)
    }

    #[test]
    #[cfg(vastitas_test_probes)]
    fn capture_when_group_listing_fails() {
        unsafe extern "C" {
            fn vhost_deny_group_listing(deny: i32);
        }
        let mut command = Command::new("sh");
        command.args(["-c", "printf answer; printf diagnostic >&2; exit 17"]);
        let before = observations();
        // SAFETY: the probe override is local to this test thread.
        unsafe { vhost_deny_group_listing(1) };
        let result = capture(command, "test", None, Retention::Complete(64));
        unsafe { vhost_deny_group_listing(0) };
        let after = observations();
        assert!(after.0 > before.0);
        if cfg!(target_os = "linux") {
            let output = result.unwrap();
            assert_eq!(output.status.code(), Some(17));
            assert_eq!(output.stdout, b"answer");
            assert_eq!(output.stderr, b"diagnostic");
            assert_eq!(after.1 - before.1, 2, "expected TERM and KILL");
        } else {
            let error = result.unwrap_err();
            assert!(error.contains("I/O failed"), "{error}");
            assert!(after.1 > before.1, "a failed probe must not skip cleanup");
        }
    }

    #[test]
    fn capture_preserves_multimegabyte_input_and_output() {
        // Distinct, unaligned bands expose dropped or duplicated bytes at
        // both capacity changes and at the partial final read.
        let mut bytes = vec![0; 16 * 1024 * 1024 + 137];
        for (i, band) in bytes.chunks_mut(4093).enumerate() {
            band.fill((i % 251) as u8);
        }
        let output = capture(
            Command::new("cat"),
            "cat",
            Some(&bytes),
            Retention::Complete(bytes.len()),
        )
        .unwrap();
        assert!(output.status.success());
        assert_eq!(output.stdout, bytes);
        assert!(output.stderr.is_empty());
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
        let before = observations();
        // A zero signal is safe even if the OS has already reused the number.
        host::signal(group.as_raw() as u64, 0).unwrap();
        assert_eq!(before, observations(), "probed or signaled the new owner");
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
        let before = observations();
        let start = Instant::now();
        let error = capture(command, "test", None, Retention::Tail(1024)).unwrap_err();
        let elapsed = start.elapsed();
        let after = observations();
        if let Ok(pid) = std::fs::read_to_string(&marker) {
            let _ =
                nix::sys::signal::kill(Pid::from_raw(pid.trim().parse().unwrap()), Signal::SIGKILL);
        }
        let _ = std::fs::remove_dir_all(&directory);
        assert!(error.contains("forced cleanup"), "{error:?}");
        assert!(elapsed < Duration::from_secs(4), "{elapsed:?}");
        assert!(after.0 > before.0, "must probe for remaining members");
        assert_eq!(after.1, before.1, "signaled an emptied process group");
    }

    #[test]
    fn capture_bounds_retained_output() {
        let mut command = Command::new("sh");
        command.args([
            "-c",
            "head -c 3000000 /dev/zero | tr '\\0' a; head -c 3000000 /dev/zero | tr '\\0' b >&2; printf end >&2",
        ]);
        let output = capture(command, "test", None, Retention::Tail(1000)).unwrap();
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
        let error = capture(command, "test", None, Retention::Complete(1 << 20)).unwrap_err();
        assert_eq!(
            error,
            "E_BUILD: test wrote more than 1 MiB to standard output"
        );
        assert!(start.elapsed() < Duration::from_secs(10));
    }
}
