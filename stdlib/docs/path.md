# `std::path`

The checker supplies `Path::new` for a borrowed path and `PathBuf::from` for an owner. Use `as_path()` to borrow an owned path and `to_path_buf()` to copy a view. `as_os_str()` retains the same owner. `to_str()` returns `None` when a name is not UTF-8. See [OS strings](ffi.md).
