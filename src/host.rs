//! Temporary native ABI for the remaining host operations. The executable's
//! entry point and command-line semantics belong to cli/Main.lean.
#![cfg_attr(not(test), no_main)]

use nix::libc;
use std::ffi::{CStr, OsStr, c_char};
use std::io::Write;
use std::os::unix::ffi::OsStrExt;

/// Our C entry point bypasses Rust's standard descriptor initialization.
/// Reserve missing descriptors before Lean or a compiler file can claim them.
#[unsafe(no_mangle)]
extern "C" fn vastitas_prepare_stdio() -> i32 {
    // SAFETY: called once before any thread starts. open allocates the lowest
    // free descriptor. SIG_IGN makes a closed pipe a fallible write.
    unsafe {
        for fd in 0..=2 {
            if libc::fcntl(fd, libc::F_GETFD) == -1
                && libc::open(c"/dev/null".as_ptr(), libc::O_RDWR) != fd
            {
                return 1;
            }
        }
        // Inherited SIGCHLD=SIG_IGN would auto-reap children and allow reuse
        // of a subprocess group number before cleanup has finished.
        i32::from(
            libc::signal(libc::SIGPIPE, libc::SIG_IGN) == libc::SIG_ERR
                || libc::signal(libc::SIGCHLD, libc::SIG_DFL) == libc::SIG_ERR,
        )
    }
}

// SAFETY: cli/argv.c calls this synchronously with Lean's NUL-terminated
// request and the original argc - 1 initialized, NUL-terminated Unix strings.
// No pointer or borrowed slice survives this call.
#[unsafe(no_mangle)]
unsafe extern "C" fn vastitas_run(
    request: *const c_char,
    count: i32,
    argv: *const *const c_char,
) -> u32 {
    host_status(|| {
        let request = unsafe { CStr::from_ptr(request) }.to_bytes();
        let args: Vec<_> = unsafe { std::slice::from_raw_parts(argv, count as usize) }
            .iter()
            .map(|p| OsStr::from_bytes(unsafe { CStr::from_ptr(*p) }.to_bytes()))
            .collect();
        vastitas::driver::execute(request, &args)?;
        std::io::stdout()
            .flush()
            .map_err(|error| format!("E_OUTPUT: cannot flush standard output: {error}"))
    })
}

fn host_status(run: impl FnOnce() -> Result<(), String> + std::panic::UnwindSafe) -> u32 {
    match std::panic::catch_unwind(|| {
        if let Err(error) = run() {
            let _ = writeln!(std::io::stderr().lock(), "{error}");
            return vastitas::driver::failure_exit_code() as u32;
        }
        0
    }) {
        Ok(status) => status,
        Err(payload) => {
            // An arbitrary panic payload can panic on drop. The CLI exits now.
            std::mem::forget(payload);
            1
        }
    }
}

#[test]
fn a_host_panic_is_an_exit_status_at_the_abi_boundary() {
    assert_eq!(host_status(|| panic!("simulated host panic")), 1);
}
