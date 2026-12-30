# `std::os::unix::ffi`

The checker recognizes `OsStrExt` and `OsStringExt` on the Unix targets. `OsStr::from_bytes` and `as_bytes()` borrow the same data. `OsString::from_vec` and `into_vec()` transfer ownership of a `Vec<U8>`. Invalid UTF-8 bytes survive a round trip.
