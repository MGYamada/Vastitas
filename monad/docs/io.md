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
