# `std::ffi`

The checker supplies `OsStr::new` and `OsString::from`. `as_os_str()` borrows an owned string, and `to_os_string()` makes a copy. `to_str()` checks UTF-8 before returning a view. See the [Unix extensions](os/unix/ffi.md).
