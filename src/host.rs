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
    let request = unsafe { CStr::from_ptr(request) }.to_bytes();
    let args: Vec<_> = unsafe { std::slice::from_raw_parts(argv, count as usize) }
        .iter()
        .map(|p| OsStr::from_bytes(unsafe { CStr::from_ptr(*p) }.to_bytes()))
        .collect();
    let result = vastitas::driver::execute(request, &args);
    let _ = std::io::stdout().flush();
    if let Err(error) = result {
        eprintln!("{error}");
        return vastitas::driver::failure_exit_code() as u32;
    }
    0
}
