# `monad::fs`

The path operations require `!{io.fs}`. They accept text, a `Path`,
a `PathBuf`, an `OsStr` or an `OsString`. Passing an owned `PathBuf` or
`OsString` moves it. Use `File::open(&path)` to reuse the name later.
On Unix a path retains its original bytes. An embedded zero byte yields
`ErrorKind::InvalidInput`.

| Name | Kind | Contract |
| --- | --- | --- |
| `read` | function | Read the entire file into a new `Vec<U8>`. |
| `read_to_string` | function | Read the entire file and reject invalid UTF-8 with `InvalidData`. |
| `write` | function | Create or truncate the file and write all bytes. |

Each function returns a `Result` with error type `IOError`. Use
[`monad::io`](io.md) to transfer data through an open file.

## Open files

Import `monad::fs::File` and bind a mutable owner with
`let mut f = File::open("input")?;`. The path is needed only while opening.
The handle then works with [Read, Write and Seek](io.md#open-files).
The [copy example](../../examples/packages/file-io/src/main.vast) separates
opening paths from operating on borrowed handles.

| Associated function | Mode |
| --- | --- |
| `File::open(path)` | Read an existing file. |
| `File::create(path)` | Write a file, creating it if missing and truncating it if present. |
| `File::create_new(path)` | Atomically create a new file for reading and writing. An existing entry yields `AlreadyExists`. |
| `File::options()`, `OpenOptions::new()` | Start with every option disabled. |

Each setter takes a Boolean. Use a chain such as
`OpenOptions::new().append(true).create(true).open(path)?` or a mutable
`OpenOptions` variable. The last setting for each option wins.

- `read` and `write` enable the respective operations. At least one of
  `read`, `write` and `append` must be enabled.
- `append` enables writes at the end even after seeking. A successful
  call may still write only a prefix.
- `create` and `truncate` require write access. Combining `append` and
  `truncate` fails unless `create_new` is enabled.
- `create_new` requires write access and takes precedence over `create`
  and `truncate`. The OS performs the existence check and creation in
  one operation.

`fs::write` accepts a byte slice, a byte vector or text. Pass `&v` to
retain ownership of a vector. For an invalid path or a failed transfer,
use `e.kind()` and `e.raw_os_error()` on the returned `IOError`.
