# `monad::io`

The [example program](../../examples/packages/stdio/src/main.vast) imports
both macros. Each expansion reborrows the stream named by the enclosing
effect declaration and propagates failure with `?`.

| Name | Kind | Contract |
| --- | --- | --- |
| `show` | macro | Evaluate one expression once, write its label and value to standard error, and return the value. |
| `println` | macro | Write the formatted arguments and LF to standard output. With no arguments write just LF. Return `Unit`. |
| `next_token` | function | Borrow the next token or return `None` at the end. |
| `read_token` | function | Borrow one required token. |
| `next_token_into` | function | Store the next token if present. |
| `read_token_into` | function | Replace an owned string with one required token. |
| `flush` | function | Deliver buffered standard output. |
| `final_status` | function | Given a status already reduced modulo 256, turn zero into 1 on a final flush failure. Preserve any other status. |

The checker binds the private stream primitives in this module. Construct a
delayed action with `StdIO::from_fn(program)`. Pass each `&mut StdIn`,
`&mut StdOut` or `&mut StdErr` explicitly when calling a helper. A call
to `bind(action, next)` consumes the action and passes its result, including
any error, to the named continuation.

A public function that returns an action declares its runtime effects.
For example, `!{result(effects(m), io.stdout)}` includes the bound of the
action parameter `m` and adds standard output. The checker infers these
bounds inside functions. See the [effect contracts](../../docs/language/macros-and-io.md#functions-and-effects)
for borrowing and composition.

| Operation | Success |
| --- | --- |
| `next_token(input)` | A borrowed `Some(token)`, or `None` at end of file. |
| `read_token(input)` | A borrowed token. End of file yields `IOError::UnexpectedEOF`. |
| `next_token_into(input, &mut dst)`, `read_token_into(input, &mut dst)` | Replace `dst` on success. Return `Some(())` or `()` respectively, with the same end-of-file policy as the borrowing forms. |
| `read::<Int>(input)`, `read::<I64>(input)` | One decimal integer. |
| `read_vec::<Int>(input, n)`, `read_vec::<I64>(input, n)` | Exactly `n` integers. The first failure ends the operation. |
| `flush(out)` | Deliver pending bytes or report a write fault. |

Every operation in this table returns a `Result` with error type `IOError`.
A zero count consumes no input. A malformed token yields
`IOError::InvalidUTF8(detail)` and leaves the next token available.
A host read fault persists on the same stream.

## Open files

Import [File and OpenOptions](fs.md) from `monad::fs`. This module supplies
the operations on `File`, `BufReader<File>` and `BufWriter<File>`. Each
adapter consumes one file. User-defined streams have no dispatch here.

| Receiver | Operations |
| --- | --- |
| `File` | `Read`, `Write`, `Seek` |
| `BufReader<File>` | `Read`, `BufRead`, `Seek` |
| `BufWriter<File>` | `Write`, `Seek` |

A helper taking `f: &mut File` declares `!{io.file(f)}`. Borrow an owned
file with `&mut f`. A caller can lend two different files to
`io::copy(&mut src, &mut dst)?`. This copies to EOF with bounded scratch
space and returns a `U64` byte count. Use `dst.flush()?` to deliver any
pending bytes. Acquiring an open handle does not authorize another open.

If `f` carries a file inside `Option`, `Result` or `IntoInnerError`, the
parameter still requires `io.file(f)`. A callback can take ownership of
such a value. Declare the effect of running that callback in the returned
action's `result(io.file)` bound. The separate `io.fs` effect covers
opening paths.

### Transfers

- `read(&mut slice)?` and `write(slice)?` return a `USize` byte count.
  Both can return a short count. Reading a nonempty destination at EOF
  gives zero. Use `let mut v: Vec<U8> = [0; 4096];` for initialized space.
- `read_exact(&mut slice)?` fills the entire destination. A premature end
  gives `UnexpectedEof`. After failure, the destination contents are
  unspecified. `write_all(slice)?` writes every byte or returns an error.
  Zero progress on a nonempty write gives `WriteZero`. Both compound
  operations retry `Interrupted` and succeed on empty slices.
- `read_to_end(&mut v)?` appends bytes to a `Vec<U8>`.
  `read_to_string(&mut s)?` appends valid UTF-8 to a `String`. Both
  report the number of bytes added. Invalid UTF-8 gives `InvalidData`
  and leaves the string unchanged. Use `Vec::new()` or
  `Vec::with_capacity(n)` for an empty byte vector.
- `flush()?` reports write errors. Closing a writer tries to deliver
  pending bytes and discards the error. Flushing gives no durability
  guarantee.

### Position and buffering

`seek(SeekFrom::Start(n))?` takes a `U64` offset. `End(delta)` and
`Current(delta)` take signed `I64` displacements. The result and
`stream_position()?` give the logical byte offset as a `U64`.
`rewind()?` moves to the start and `seek_relative(delta)?` moves by a
signed offset. A seek before the start fails. An offset is a literal or a
value that already has the type, such as a position or an `I64` that the
program read. No conversion turns a computed `Int` into a `U64` or an `I64`.

Use `BufReader::new(f)` or `BufWriter::new(f)` for the default capacity,
or `with_capacity(n, f)` on either type. `capacity()` reports the requested
buffer space and `buffer()` borrows the pending bytes. On a reader,
`fill_buf()?` returns a borrowed byte slice, refilling an empty buffer.
After the last use of the slice, `consume(n)` advances by at most the
available length. `read_until(byte, &mut v)?` includes the delimiter if
found. `read_line(&mut s)?` includes the line ending. Both append and
return the number of bytes added.

A successful reader seek discards the unread suffix. Use
`seek(SeekFrom::Current(0))?` before `into_inner()` to align the underlying
file with the logical position. A writer flushes before seeking and when
`into_inner()` returns the file. On failure the latter returns an
`IntoInnerError<BufWriter<File>>`. The method `e.error()` borrows the
cause as `&IOError`. After its last use, recover the writer with
`e.into_inner()` or take the cause with `e.into_error()` or `IOError::from(e)`.
In a function returning `Result<T, IOError>`, `writer.into_inner()?`
propagates the cause.

### Errors

Both files and standard streams use `IOError`. Its `Os(I32)` and
`Kind(ErrorKind)` alternatives extend the earlier six cases. Add arms
for them or a wildcard to an existing exhaustive match. Use `e.kind()`
to classify an error and `e.raw_os_error()` to obtain `Option<I32>`.
A library-defined failure has no OS number. A manually constructed
`ReadFault` or `WriteFault` with a code outside the `I32` range also
returns `None`. A match on `ErrorKind`
requires a wildcard because the set can grow.
