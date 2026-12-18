//! Temporary native ABI for the remaining host operations. The executable's
//! entry point and command-line semantics belong to cli/Main.lean.
#![cfg_attr(not(test), no_main)]

use std::ffi::{CStr, OsStr, c_char};
use std::io::Write;
use std::os::unix::ffi::OsStrExt;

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
            return 1;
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
