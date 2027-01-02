# Macros, IO and UTF-8

A **macro** turns input tokens into an expression before type checking.
An **IO action** of type `StdIO<T>` describes a computation that receives
its streams when the host runs it. The two features work together in
[Reading and writing](programs.md#reading-and-writing). A macro can also
compute a pure expression in a program with no dependencies.

## Macro declarations

> **Syntax**
>
> ```text
> EffectItem -> `pub`? ( MacroDeclaration | EffectFunction | OrdinaryFunction | UseDeclaration
>     | `mod` IDENTIFIER `;` )
> MacroDeclaration -> `macro` IDENTIFIER `(` MacroParameters? `)` `->` `expr`
>     `{` `quote` `{` TokenTree+ `}` `}`
> MacroParameters -> MacroParameter ( `,` MacroParameter )* ( `,` MacroRepeat? | MacroAppend )?
>     | MacroRepeat | `$` `(` `$` IDENTIFIER `:` `tt` `)` ( `*` | `+` )
> MacroParameter -> `$` IDENTIFIER `:` Fragment
> Fragment -> `expr` | `ident` | `literal` | `string_literal` | `tt`
> MacroRepeat -> `$` `(` MacroParameter `)` `,` ( `*` | `+` )
> MacroAppend -> `$` `(` `,` MacroParameter `)` ( `*` | `+` )
> MacroCall -> Path `!` `(` TokenTree* `)`
> TokenTree -> IDENTIFIER_OR_KEYWORD | INTEGER_LITERAL | FLOAT_LITERAL | TEXT_LITERAL
>     | PUNCTUATION except ( `(` | `)` | `[` | `]` | `{` | `}` )
>     | `(` TokenTree* `)` | `[` TokenTree* `]` | `{` TokenTree* `}`
> ```

Declare one `macro` per input pattern. The result of `quote` must be one
expression. In the template, `$x` inserts the fragment matched by `$x`.
For example, a temporary named `value` in `twice!` can coexist with a
binding named `value` in the caller.

```vast
{{#include ../../examples/book/programs/macros.vast}}
```

The program exits with status 0. The first invocation of `kind!` selects
the literal pattern even though the expression pattern was declared first.

- A `tt` is one token or a balanced group. An `expr` may contain several
  tokens. A literal and an identifier each match one token. A
  `string_literal` also matches `literal`. The token `+` is a `tt`, and
  `x + y` is an `expr`. For `(42)` both match. With only these two patterns
  the call is ambiguous (`E_MACRO`).
- A final `$($x:expr),*` accepts comma-separated expressions. The form
  `$(, $x:expr)*` adds arguments after a fixed prefix. Use one separator,
  and write `+` for one or more. A sole `$($t:tt)*` matches an arbitrary
  token sequence, including an empty sequence. In the quote,
  `$( + $x )*` inserts one addition per match.
- The compiler compares whole patterns, including every arity. The
  winning pattern accepts a strict subset of the inputs accepted by every
  other matching declaration. A tie, incomparable winners or no match is
  an error. Types, expected results and declaration order play no part.
- Names in a splice keep their original bindings. Names introduced in
  a quote have a fresh identity, and names of helpers resolve in the
  defining module. A macro cannot capture a caller's locals by guessing
  their spelling. Imports, aliases and visibility apply to the group.
- The compiler audits the parameters, substitutions and template syntax
  of each declaration. It type checks each expansion in its calling
  function, including those in unused functions. Expansion, token counts
  and nesting have finite budgets (`E_LIMIT`).

### Stringifying tokens

`stringify!(tokens)` returns a `String`. It accepts balanced token trees
before any nested expansion. An argument need not denote a value.
`stringify!(twice!(x))` gives `"twice!(x)"`. It drops comments and edge
whitespace, reduces each gap between tokens to one space and preserves
the spelling of string literals. Parentheses inserted by the expander to
preserve precedence are invisible. If two adjacent splices would form
a single token or start a comment, the result includes a separating space.
For example, splicing `left` next to `right` gives `"left right"`.

## Functions and effects

> **Syntax**
>
> ```text
> EffectFunction -> `fn` IDENTIFIER EffectSignature EffectBlock
> EffectSignature -> `(` ( EffectParameter ( `,` EffectParameter )* `,`? )? `)`
>     `->` EffectType EffectContract?
> EffectParameter -> IDENTIFIER `:` EffectType
> EffectType -> ScalarType | PairType | RepresentedType | `I64` | `I32` | `U8` | `USize` | `U64`
>     | `String` | `IOError` | `UTF8Error` | `ErrorKind` | `OpenOptions` | `SeekFrom`
>     | `PathBuf` | `OsString` | `&` ( `Path` | `OsStr` | `IOError` )
>     | ( `&` `mut` )? FileHandle | `IntoInnerError` `<` `BufWriter` `<` `File` `>` `>`
>     | `&` `String` | `&` `mut` ( `String` | `StdIn` | `StdOut` | `StdErr` )
>     | ( `Option` | `StdIO` ) `<` EffectType `>`
>     | `Vec` `<` ( `Int` | `I64` | `U8` ) `>`
>     | `&` `mut`? `[` `U8` `]` | `&` `mut` `Vec` `<` `U8` `>`
>     | `Result` `<` EffectType `,` EffectType `>`
> FileHandle -> `File` | ( `BufReader` | `BufWriter` ) `<` `File` `>`
> EffectContract -> `!` `{` ( EffectClause ( `,` EffectClause )* `,`? )? `}`
> EffectClause -> EffectStream `(` IDENTIFIER `)`
>     | `io` `.` `fs` | `io` `.` `file` `(` IDENTIFIER `)`
>     | `result` `(` ( ResultEffect ( `,` ResultEffect )* `,`? )? `)`
>     | `borrow` `(` IDENTIFIER `)`
>     | `mutation` `::` `write` `(` IDENTIFIER `)`
> ResultEffect -> EffectStream | `io` `.` ( `fs` | `file` ) | `effects` `(` IDENTIFIER `)`
> EffectStream -> `io` `.` ( `stdin` | `stdout` | `stderr` )
> ```

A function can perform IO when it takes a stream parameter and declares
the matching effect. For a function `report` with parameter
`log: &mut StdErr`, write `!{io.stderr(log)}`. A caller can lend its
own parameter with `report(&mut err, 42)`. Each capability must occur
once, with its own name. It cannot escape the call or be borrowed twice
during one operation. The binding determines the target of a macro.

- `StdIO::from_fn(program)` delays a named or closed inline callback.
  Stream parameters are optional. The host lends each declared stream.
  With or without streams, `StdIO::from_fn(program, value)` supplies one
  final data argument.
- `bind(m, k)` consumes the computation. Its continuation takes the
  precise result type of `m` and returns another action. It receives an
  `Err` in the same way as an `Ok`. Handle failures through `Result`,
  `match` or a continuation such as `monad::error::exit_status`. The last
  maps `Ok(code)` to `pure(code)` and `Err(_)` to `pure(1)`.
- A public function returning an action declares an upper bound on the
  effects of running the action, for example `!{result(io.stdin, io.fs)}`.
  Write `result()` for an empty bound. The compiler infers the bound for
  private functions and the entry point. It combines the effects of both
  stages of a bind. The type stays `StdIO<T>`.
- Use `result(io.file)` for an action that operates on an already open
  file passed to a callback or continuation. If the action also opens a
  path, declare `result(io.fs, io.file)`. The action owns any file it
  captures. It cannot capture a mutable reference to a file.
- The clause `result(effects(m), io.stderr)` allows the effects of the
  action parameter `m` and standard error. For example, passing `pure(5)`
  leaves only standard error in this bound. Passing an action that reads
  a token adds standard input. Each call substitutes its own arguments,
  including when another helper forwards the action. Naming an effect
  here grants no permission to write while constructing the action.
- A public result that borrows data names the source in a `borrow(input)`
  clause. Borrowing across `bind` requires a traceable source and an
  unexpired loan. A local string cannot outlive its owner. A function
  that updates a caller's string, vector or mutable byte slice declares
  `mutation::write(dst)`. So does a function that passes the parameter to
  a callee with that clause. A function that only reads the parameter, or
  passes it to a callee without the clause, declares nothing.
- Equality of actions means agreement on the returned value, observable
  IO in order and the final stream states of the contract. Rearranging
  binds cannot reorder writes or skip a call after an `Err`.

## Expressions and failure

> **Syntax**
>
> ```text
> EffectBlock -> `{` EffectStatement* EffectExpression? `}`
> EffectStatement -> ( `let` `mut`? IDENTIFIER ( `:` EffectType )? `=` )? EffectExpression `;`
>     | IDENTIFIER `=` EffectExpression `;` | ( `break` | `continue` ) `;`
>     | EffectConditional | EffectFloat
>     | `for` IDENTIFIER `in` EffectExpression ( `..` | `..=` ) EffectExpression EffectBlock
> EffectFloat -> `float` `NativeFast` EffectBlock
> EffectExpression -> EffectOperand ( BinaryOperator EffectOperand )*
> EffectOperand -> ( `-` | `!` | `&` `mut`? )* EffectPrimary EffectSuffix*
> EffectPrimary -> INTEGER_LITERAL | FLOAT_LITERAL | TEXT_LITERAL | `true` | `false` | Path | MacroCall
>     | `(` EffectExpression? `)` | `[` EffectArguments? `]` | EffectBlock
>     | `[` EffectExpression `;` EffectExpression `]`
>     | Path ( `::` `<` EffectType `>` )? `(` EffectArguments? `)`
>     | `fn` EffectSignature EffectBlock | EffectConditional | EffectFloat
>     | `match` EffectExpression `{` MatchArm ( `,` MatchArm )* `,`? `}`
> EffectArguments -> EffectExpression ( `,` EffectExpression )* `,`?
> EffectConditional -> `if` EffectExpression `{` EffectStatement* `}`
>     | `if` EffectExpression EffectBlock `else` ( EffectBlock | EffectConditional )
> EffectSuffix -> `?` | `[` EffectExpression `]` | `.` IDENTIFIER ( `(` EffectArguments? `)` )?
>     | `[` EffectExpression? `..` EffectExpression? `]`
> MatchArm -> EffectPattern `=>` EffectExpression
> EffectPattern -> `true` | `false` | Path ( `(` EffectPattern `)` )?
> ```

The block result is the last expression without a semicolon, or `()`.
Operators follow the [expression precedence](expressions.md#operator-expressions).
Use `match` with exhaustive, reachable arms for `Bool`, `Option`,
`Result` and `IOError`. For example, `Ok(Some(token))` binds the token
on a successful read.

- `let mut` permits reassignment of integer, Boolean and represented real
  or complex variables. A mutable string is a destination for the input functions.
  Import `monad::float` to do arithmetic on `F32<RR>` and `F64<RR>` inside a
  [floating-point block](expressions.md#floating-point-blocks-with-float).
- A range evaluates both bounds once, in order. The index has their
  common type, `Int` or `Nat`. An integer literal takes the type of the
  other bound, so `0..n` counts in `Nat` for `n: Nat`. An `if` without
  `else` has type `Unit`. When no branch of an `if` has a value, the
  statement ends at its last brace, and `-x` after it is another statement.
- A function with macros or IO has no `while` and no `loop`
  (`E_UNSUPPORTED`). Write `for _ in 0..bound { if done { break; } … }`
  with a bound on the number of steps, or put the loop into an
  [ordinary function](#calls-of-ordinary-functions) and call it.
  A pattern cannot be a number or a string.
  Compare with `==` in an `if`.
  `break;` and `continue;` affect the nearest loop. Both preserve
  outstanding outer obligations, and each iteration must consume its own
  results and actions. A repeated read must not invalidate an outer loan.
- A vector literal such as `[1, 2]` or `[]` has type `Vec<Int>` by
  default. When the context expects `Vec<I64>`, the compiler checks
  each element as an `I64`. Both integer vectors have a `Nat` length.
  A function takes an integer vector by value, as in `xs: Vec<Int>`, and
  the caller can use the vector after the call.
  Use `let mut xs: Vec<U8> = [0; 4096];` for a packed byte buffer.
  After a conditional or floating-point block, `[i]` indexes the block
  result. To start a vector there, write `[i,]`, `[]` or a list with
  several elements. A `for` loop is a statement, so `[i]` after it
  starts a vector.
- A statement can stand alone when it returns `Unit` or a temporary
  reference from an `OpenOptions` setter. Use
  `let _ = show!(x);` to discard an ordinary displayed value.
- `expr?` extracts an `Ok` value and returns an `Err` immediately from
  the enclosing function. The error types must agree, except for the
  `IntoInnerError` conversion described below. No path, including
  this early return, may silently discard a whole `Result` or an unrun
  action (`E_UNUSED`). Reusing a consumed action is an error (`E_MOVE`).
- The host accepts `main() -> Int` for a pure entry and
  `main() -> StdIO<Int>` to run an action. A fallible callback returns
  `Result<Int, IOError>`. Resolve the error before returning the final status.

## Output macros

Import `monad::io::show` and `monad::io::println` or use their qualified
names. They expand an internal `?`. Both therefore require a matching
`Result` return type.

- `show!(e)` evaluates `e` once, stores the result in `value` and takes
  `label` from `stringify!(e)`. For `io.stderr(err)` the final expression
  is `_show(&mut err, value, &label)?`. The borrow starts after evaluation.
  Success writes `label = value` and a line feed to standard error and
  returns the value. For `show!(show!(x))` the inner line comes first.
- `println!()` writes a line feed. Otherwise the first argument is a
  literal format string, including in a single-argument call. Use
  `println!("{}", 42);` or `println!("{x}");`. Escape braces as `{{` and
  `}}`. Each `{}` consumes one supplied argument in order. Evaluate the
  arguments once, left to right. Unknown names, extra arguments and
  invalid formats are errors.
- Integers support decimal, binary (`{:b}`) and zero padding
  (`{:05}` or `{x:08b}`). The width includes the sign. For example, −5
  with `{:08b}` gives `-0000101`. The maximum width is 1,000,000.
  Strings, booleans, `Unit` and integer pairs use their default display.
  A represented real prints its bits as `0x` and 8 or 16 lowercase
  hexadecimal digits. For example, a binary64 `-0.0` prints as
  `0x8000000000000000`. The sign and payload of a computed NaN can
  depend on the host.
- The host buffers up to 64 KiB of standard output and flushes a terminal
  at each line. Before writing standard error it tries to flush standard
  output. The host keeps any failure on standard output until the next
  write there, `flush(out)` or exit. A final flush failure changes status
  0 to 1 and preserves a nonzero status after reduction modulo 256.

## UTF-8 and input

`std::utf8` defines well-formed bytes as the image of UTF-8 encoding of
finite sequences of Unicode scalar values. A scalar lies in U+0000 through
U+D7FF or U+E000 through U+10FFFF. This excludes surrogate code points.
`is_scalar` checks this predicate. `encoded_width` gives the byte count
or zero for an invalid scalar.

Use `s.as_bytes()` or `std::utf8::as_bytes(&s)` to borrow the UTF-8
representation as `&[U8]`. Use `.to_vec()` on that view for an independent
`Vec<U8>`. The original owner must outlive the view. Replacing or reusing
the owner invalidates every view, including an empty subslice.

`from_bytes` checks a `&[U8]` and returns `Result<String, UTF8Error>`.
The result owns the decoded string. An error's `offset` counts bytes
from zero at the start of the view. For example, `from_bytes(&[65, 255])`
reports offset 1. A byte has type `U8` and lies in 0 through 255.

Borrow all the bytes of a vector with `&v` or a half-open interval with
`&v[start..end]`. An omitted bound selects zero or the length. Byte
boundaries may fall inside a scalar. A mutable destination takes
`&mut [U8]` and requires a mutable owner. The length of a byte sequence
has type `USize`. Use `int` to convert it to an exact integer.

A range with `start > end` or an `end` beyond the length stops the program.
So does a negative length in `[0; n]`. The host delivers the buffered
standard output, writes `E_RUNTIME_RANGE` or `E_RUNTIME_EXTENT` to standard
error and exits with status 1. It flushes no `BufWriter`. Compare the bounds
with `len()` first to handle an invalid range in the program. A vector or a
string for which the host has no memory stops the program in the same way,
with `E_RUNTIME_MEMORY`.

`s.byte_len()` counts bytes, `s.scalar_len()` counts scalars
and `s.is_boundary(i)` checks the start of a scalar or the end of the
string. A scalar count need not equal the number of visible characters.

Use `s.slice(i, j)` or `std::utf8::slice(&s, i, j)` for the half-open
byte interval `[i, j)` of a named string or a loan. The result has type
`Option<&String>`. It is `Some` exactly when both offsets are in bounds,
both are scalar boundaries and `i ≤ j`. For `"Aあ"` the boundaries are
0, 1 and 4. The interval from 1 to 4 gives `"あ"`, from 1 to 1 gives the
empty string and from 1 to 3 gives `None`. A view keeps the original
loan, even through a second slice. No bytes are copied. Counting the
scalars in a partial view scans its bytes.

The following program uses `--dep monad=./monad --dep std=./stdlib`.
Generate the [standard package](../guide/installation.md) first with
`python3 scripts/build_stdlib_package.py`.

```vast
{{#include ../../examples/book/programs/tokens.vast}}
```

With input `λ あ🌱` the program writes `λ あ🌱 2 true` on standard output
and exits with status 0. The first token survives the second read because
the caller supplied storage.

| Operation | Success | End of input |
| --- | --- | --- |
| `next_token(input)` | `Ok(Some(t))` | `Ok(None)` |
| `read_token(input)` | `Ok(t)` | `Err(UnexpectedEOF)` |
| `next_token_into(input, &mut dst)` | `Ok(Some(()))` | `Ok(None)` |
| `read_token_into(input, &mut dst)` | `Ok(())` | `Err(UnexpectedEOF)` |

Tokens are nonempty sequences separated by Unicode `White_Space`.
A borrowed `t: &String` must have its last use before the next read from
that input. Only success replaces the destination of an `_into` call.
End of input, malformed bytes and read faults preserve the old contents.

An invalid token yields `IOError::InvalidUTF8(e)` after consuming that
token. The next read begins at the next token. A host read failure yields
`ReadFault(code)` and persists for later reads. `WriteFault(code)`
reports a failed write.

`read::<Int>(input)` accepts a signed decimal integer with unbounded
precision. `read::<I64>(input)` checks the signed 64-bit range. Use
`int(x)` before arithmetic on an `I64`. The argument of `int` is a `Nat` or
a fixed-width integer. As in [`int(n)`](expressions.md#built-in-functions)
elsewhere, an integer literal expression in it is a `Nat`, so `int(3 - 7)`
is 0. `read_vec::<Int>(input, n)` and
`read_vec::<I64>(input, n)` read exactly `n` integers. Zero consumes no
input. A negative or unrepresentable count fails with `OutOfRange`.
The first invalid integer, range error, malformed token, read fault or
premature end stops a batch. No partial vector is returned. Indexing
`xs[i]` and `xs.get(i)` return `Option`.

## Files and buffers

The [file copy example](https://github.com/MGYamada/Vastitas/blob/main/examples/packages/file-io/src/main.vast)
reads two path tokens from standard input. To build it, run
`vastitas build --manifest-path examples/packages/file-io/Vastitas.toml -o copy`.
Run `printf 'input output\n' | ./copy` with an existing `input` file.
The program prints the number of bytes copied. If `output` already exists,
it reports failure through the exit status and leaves the file intact.

- Import `monad::fs` for `fs::read`, `fs::read_to_string` and `fs::write`.
  Import `monad::fs::File` to open a file. Opening a path requires
  `!{io.fs}`. A function that returns a delayed action includes this effect
  in its `result(...)` bound when the action opens a path. Declaring all
  three standard streams still leaves a path operation unauthorized.
- A function that takes `src: &mut File` and `dst: &mut File` declares
  `!{io.file(src), io.file(dst)}`. The caller can lend two distinct
  files. The same rule applies to `BufReader<File>` and `BufWriter<File>`.
  An open file gives its holder access only to that handle. Moving it
  into a buffer or result transfers responsibility for closing it.
  A parameter `item` carrying an owner inside `Option`, `Result` or
  `IntoInnerError` also requires `io.file(item)`. A public helper that
  borrows buffered bytes from `w: &mut BufWriter<File>` declares
  `!{io.file(w), borrow(w)}`. Writing to `w` ends the loan.
- The [file operations](https://github.com/MGYamada/Vastitas/blob/main/monad/docs/fs.md) accept text and Unix
  paths. `std::path::Path` and `std::ffi::OsStr` name borrowed views.
  `PathBuf` and `OsString` own their bytes. Pass `&path` to keep an owner
  after a call such as `fs::read(&path)`. Non-UTF-8 names can reach the
  OS unchanged. A zero byte inside a path yields `InvalidInput`.
- [Stream operations](https://github.com/MGYamada/Vastitas/blob/main/monad/docs/io.md) return a `Result` for
  fallible transfers. Check `e.kind()` and include a wildcard arm when
  matching `ErrorKind`. Use `e.raw_os_error()` for the optional `I32`
  host code. An error from `BufWriter::into_inner` retains the writer
  and its unsent bytes. A `match` can borrow the cause as `&IOError`
  with `e.error()` before recovering the writer with `e.into_inner()`. Applying
  `?` in a function returning `Result<T, IOError>` instead propagates
  the underlying cause.
- The scope of an open file extends through its last owner. A normal
  exit, a branch, `break`, `continue` or an early `?` releases local
  owners. Call `flush()?` to observe a buffered write failure. Errors
  during automatic cleanup are discarded.
- A file, a reader, a writer or a byte vector that moves in one branch of
  an `if` or in one arm of a `match` must move in every other one
  (`E_MOVE`). The message names the value. To keep the other branches
  short, move it there too, as in `else { let _unused = v; }`. The same
  rule holds for the body of a loop, which may run no times.

## Checking boundary

The compiler accepts these items in single files, with `--lib` and in a
manifest project using external modules. The names of the library modules
and types, such as `io`, `fs` and `File`, select this grammar only when they
can come from a library. A module or type of the same name in another package
stays in the [indexed language](../indexed-source.md). A module using this grammar
cannot also declare indexed families or resource functions. Use
[indexed callbacks](programs.md#indexed-callbacks) for those programs, or
declare them in another module.

The [compiler limits](limits.md) also apply to unused declarations. A
file can contain at most 65,536 tokens. The program has a budget of
1,000,000 tokens and 4,096 declarations, counting each import, function
and macro overload separately. The imports and the functions of the
modules without macros and IO count too. The delimiter stack admits 64 levels.
Expression and pattern parsing each start with a depth budget of 128.
Expansion and body checking also charge work, so a program within the
source limits can still fail with `E_LIMIT`.

The kernel replays byte positions and tokens, resolves definitions and
checks all function bodies before generating LLVM from the checked
module. The [verification chapter](../verification.md) distinguishes
these checks from the proofs about action composition and UTF-8.

### Calls of ordinary functions

The compiler has two checkers for functions. The checker of the
[indexed language](../indexed-source.md) reads each **ordinary function**.
The checker of this chapter reads each **function with macros or IO**. An
**ordinary module** is a module without macros and IO, and each of its
functions is an ordinary function.

A function of a file with macros or IO is an ordinary function when all of
these conditions hold:

- The text of the function has no macro call, no IO and no other form of
  this chapter. The compiler decides that from the text of the function.
  A macro call in a function with a `while`, a `loop`, a finite binder or
  an `Fn` type is no such form:
  [Macro calls in ordinary functions](#macro-calls-in-ordinary-functions)
  gives its rules.
- The signature has no effect contract `!{…}`.
- The function has the form `OrdinaryFunction` of
  [Functions](functions.md). A function with a result `StdIO<…>` is a
  function of this chapter.
- The function names no macro outside such a macro call, no function with
  macros or IO and no operation that this chapter alone has, such as `Ok`,
  `Some`, `len` and `bind`.

Every other function of the file is a function with macros or IO. By the
last condition, a function that names a function with macros or IO is one
too, and so is each function that names that one.

`match`, `Option<T>`, `Some` and `None` are forms of this chapter and of the
indexed language. So are `Result<T, E>`, `Ok` and `Err`, and so are
`Vec<Int>`, a vector in brackets, an index in
brackets, `len` and `get`, and so is `?`, and so are the types `I64`, `I32`, `U8`, `USize`
and `U64` with their literals, their comparisons and `int`, and the types
`ErrorKind`, `UTF8Error` and `IOError` with the constants `ErrorKind::Name`,
the equality of two kinds and the constructors and the patterns
`IOError::Name`, and so is the type `String` with its literal, the equality
of two strings and the methods `byte_len`, `scalar_len` and `is_boundary`.
A function with
a `while`, a `loop`, a finite binder or an `Fn` type is a function that this
chapter cannot read. In such a function they are the forms of the indexed
language:
[option types](types.md#option-types), [option values](expressions.md#option-values),
[result types](types.md#result-types), [result values](expressions.md#result-values),
[`match` expressions](expressions.md#match-expressions),
[propagation expressions](expressions.md#propagation-expressions),
[vector types](types.md#vector-types),
[vector expressions](expressions.md#vector-expressions),
[integer types of a fixed width](types.md#integer-types-of-a-fixed-width),
[error types](types.md#error-types),
[IO error values](expressions.md#io-error-values),
[the string type](types.md#the-string-type) and
[string expressions](expressions.md#string-expressions).
They do not keep the function from being ordinary. In every other function
of the file they are the forms of this chapter.

The two sets of forms differ. The indexed language has `Vec<Int>` alone, and
a function with a `while` and a `Vec<I64>` has no checker (`E_UNSUPPORTED`).
A result of the indexed language has a value and an error of the types that
[Result types](types.md#result-types) lists, so a function with a `while`
and a `Result<Bool, Int>` has none either. In
the indexed language `Ok(e)` and `Err(e)` take both types from the expected
type. The `?` of the indexed language converts no error: the error types
must be the same (`E_RESULT`).
A `match` of the indexed language has no pattern `ErrorKind::Name`
(`E_UNSUPPORTED`), and a `UTF8Error` of the indexed language has no
`offset` (`E_PARSE`). An `IOError` of the indexed language has no `kind()`
and no `raw_os_error()`, and the indexed language has no `&IOError`
(`E_PARSE`). In a pattern of this chapter a name alone that begins with a
capital letter is a constructor of the type of its place, as `NotFound` is
for a kind. In the indexed language a name alone binds the value, and a
name of a constructor of an IO error or of a kind in such a place is an
error there (`E_MATCH`).
A string of the indexed language has the three methods above alone: it has
no `slice` and no `as_bytes` (`E_PARSE`), and the indexed language has no
`&String` (`E_PARSE`). `String::new()` and `from_bytes` are forms of this
chapter, so a function with a `while` and one of them has no checker
(`E_UNSUPPORTED`).
Both read the brackets after a conditional or a floating-point block
[in the same way](statements.md#if-statements).

An ordinary function can use every form that the indexed language has for
a function, such as `while`, `loop` and `Fn` parameters. The checker of the
indexed language checks every ordinary function, also one that the program
does not call. So an ordinary function has the rules of the indexed
language, also where a function with macros or IO has other rules:

- The short names `add`, `sub`, `mul`, `neg` and `div` mean the
  [operator families](expressions.md#operator-expressions) (`E_NAME`).
- An [assignment](statements.md#assignments) must stand in the block that
  declares the variable, or in an `if` statement or a loop of that block
  (`E_UNSUPPORTED`).
- [`break` and `continue`](statements.md#break-and-continue) are
  statements of a loop body, and a statement that no path reaches is an
  error (`E_UNSUPPORTED`).
- The limits of the indexed language hold: the checking budget of a
  function and, for a program with an ordinary `main`, the limit of the
  LLVM build (`E_LIMIT`).

The entry `main` is a function like the others. The
following program uses `--dep monad=./monad`. Its function `ceil_sqrt` is
ordinary, and `program` and `main` have IO.

```vast
{{#include ../../examples/book/programs/loops-beside-io.vast}}
```

The program writes `5 1000` on standard output.

A function with macros or IO can call an ordinary function of its file, of
another module of its package or of a dependency. For example, with
`--dep answers=examples/packages/core/dependency/answers`, the import
`use answers::answer;` makes `answer()` available to `println!("{}", answer())`.
The call runs the code that the compiler generates for the ordinary
function.

For such a call the ordinary function must be a direct function without
static parameters. Its parameters and its result must have one of these
types: `Int`, `Nat`, `Bool`, `Unit`, `Pair<Int>`, `Pair<Nat>`, `F32<RR>`,
`F64<RR>`, `F32<CC>`, `F64<CC>`, `Vec<Int>`, `I64`, `I32`, `U8`, `USize`,
`U64`, `ErrorKind`, `UTF8Error`, `IOError`, `String` and each
[option type](types.md#option-types) and each
[result type](types.md#result-types) of the indexed language. A vector, an
option, a result, a value of an integer type of a fixed width, a value of
an [error type](types.md#error-types) and a
[string](types.md#the-string-type) pass in both directions: an ordinary
function takes one as an argument and returns one. A kind that
`e.kind()` gives is the kind that `ErrorKind::Name` names in an ordinary
function, and an IO error of a library is the error of the same constructor
and the same part in an ordinary function. A string passes as an owned
value: a literal, a string that `read_token_into` fills and the string of
`from_bytes` are arguments of a parameter of type `String`. A reference is
none: `&s`, the token of `read_token` and the string of `slice` are errors
there (`E_TYPE`). Naming another
declaration that the checker of the indexed language reads is an error
(`E_NAME`) that shows the declaration. A private function stays in its module. A `pub use` can
forward a public function, also through a private `use` of the same module.

A function with macros or IO has no `while`, no `loop`, no finite binder
and no `Fn` parameter. When a function with `while` or `loop` names a
function with macros or IO, the loop is an error (`E_UNSUPPORTED`), and
a note shows the name. Every error in a function that is a function with
macros or IO because of a name has that note. A macro call with an
expansion that the indexed language cannot read gives the same error, with
a note that shows the call. An error of the grammar of
the indexed language in a function with one of these four forms is the
error of the file. A binding
of a function cannot have the name of a macro, a function or an import of
its module, whichever checker reads the function (`E_DUPLICATE` or
`E_SHADOW`).

An ordinary module cannot name a macro, a function with macros or IO or an
import that leads to one (`E_NAME`). A file that names one through a path,
as in `super::helper` or `use tools::helper;`, is read as a file with
macros or IO, and so is a file that names such a declaration of that file.
Each function of the file then has its own checker by the conditions
above. The compiler follows a path through `super`, `package` and `self`,
the names of the dependencies, the modules along the path and the `use`
items that name a module, in the file and in the modules on the way. For
example, with `pub use super::helper as h;` in the module `bridge`, the
path `super::bridge::h::f` leads to `f` of `helper`. One path follows at
most 64 names, and `use` items inside `use` items to a depth of 8. A file
with an inline module or a declaration that is no function stays an
ordinary module, and the name is unknown in it. When the path at the
diagnostic leads to a macro or to a function with macros or IO, a note
shows that declaration. A private one is an error (`E_VISIBILITY`).

A path to an ordinary function changes nothing when the text of that
function shows that it is ordinary. The text shows it when each name in
the function, and in the ordinary functions of the file that it names, is
none of these:

- a macro, a function with macros or IO or an import of the file,
- an operation that this chapter alone has, unless the function binds the
  name as a parameter, with `let` or with `for`,
- part of a path with `::` other than `self::name`.

A file that names another ordinary function of a file with macros or IO
is read as a file with macros or IO.

A program without a manifest has these limits. In this list, a form of
the indexed language alone is `while`, `loop`, a finite binder or an `Fn`
type:

- With `--dep`, the entry `main` of a file with macros or IO is a function
  with macros or IO.
- With `--dep`, a function with a path from `package` or `super` in a file
  with macros or IO is a function with macros or IO.
- With `--dep` and `--lib`, every function of a program with macros or IO
  is a function with macros or IO.
- Without `--dep`, each of these functions in a program with macros or IO
  is a function with macros or IO: a `pub` function, a function with a
  path, and every function when a file has a `use` or a `mod` item.

In each of these cases, a form of the indexed language alone in the
function is an error (`E_UNSUPPORTED`) that names the case.

A package with a manifest has none of these limits. The files of a
single-file program, with or without `--lib`, share one scope. They are
read as files with macros or IO where the text of a file selects it. They
are also read so where a file names a macro or a function with macros or
IO of a dependency and no file has an inline module or a declaration that
is no function.

The rules of [`use`](modules.md#use-declarations) and of
[paths](names-and-paths.md) hold in a module with macros or IO too:

- `use tools as t;` names a whole dependency, `use self as m;` the module
  and `use super as m;` its parent.
- A `pub use` must pass on a public declaration (`E_VISIBILITY`). The
  path to it may go through private imports and modules that the module
  can see.
- The name of a dependency counts as a declaration of each module of the
  package (`E_DUPLICATE`).

A module with macros or IO follows at most 64 imports of ordinary modules
one after another. A path through a longer chain is an error (`E_CYCLE`).

### Macro calls in ordinary functions

A function with a `while`, a `loop`, a finite binder or an `Fn` type is a
function that this chapter cannot read. A macro call in such a function is
a [macro call expression](expressions.md#macro-call-expressions) of the
indexed language. The compiler expands the call as
[Macro declarations](#macro-declarations) describes: the same declaration
wins, and each name has the same identity. The checker of the indexed
language then reads the expansion in the place of the call. The following
program uses `--dep monad=./monad`.

```vast
{{#include ../../examples/book/programs/macros-in-loops.vast}}
```

The program writes `240` on standard output. `capped_squares` has a
`while`, so it is an ordinary function, and the checker of the indexed
language reads the expansions of `at_most!` and `square!` in it.

The tokens between the parentheses of a call and the tokens of a quote
have the grammar of this chapter, in every function. A `while`, a `loop`
or another form that the indexed language alone has is an error there
(`E_UNSUPPORTED`), and an argument with such a form matches no `expr`
pattern (`E_MACRO`).

The expansion must have the forms that both checkers have:

- a literal, `()`, a name, a call of a function, `ErrorKind::Name` and
  `IOError::Name`,
- the operators `||`, `&&`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `+`, `-`,
  `*` and `/`, and the prefixes `-` and `!`,
- `if` with `else`, a block, `let`, `let mut`, an assignment, an `if`
  statement and a `for` over a range,
- `match` with a name and with the patterns `true`, `false`, `Some`,
  `None`, `Ok`, `Err` and `IOError::Name`; `Option::Some`, `Option::None`,
  `Result::Ok` and `Result::Err` are the same constructors in a quote,
- `?`, which returns from the function of the call,
- a vector in brackets, an index in brackets and the methods `len`, `get`,
  `byte_len`, `scalar_len` and `is_boundary`,
- `stringify!`, whose value is a string literal.

A binding of a quote with a type has one of the types that
[pass between the two checkers](#calls-of-ordinary-functions).

An expansion with another form of this chapter makes the function a
function with macros or IO. Such forms are `&`, an
[output macro](#output-macros), an inline function, `break`, `continue`,
a `float` block, a vector `[x; n]`, a range of bytes, explicit type
arguments, another method and another pattern. The function has a form
that this chapter cannot read, so its loop is an error (`E_UNSUPPORTED`).
A note shows the call and names the form.

Rules:

- The rules of the indexed language hold for the expansion in the place of
  the call. An expansion with a statement is a block there, so an
  [assignment](statements.md#assignments) in it changes a variable of the
  function only where the call is the result of the body, or of a block or
  a branch of an `if` at that result. In every other place it is an error
  (`E_UNSUPPORTED`).
- A statement of a quote that is a value must have type `Unit`
  (`E_TYPE`), as in a function with macros or IO (`E_STATEMENT`).
- A macro call is an expression, and the indexed language has no
  expression statement. Write `let _ = m!(…);` for a call whose value the
  function does not use.
- A name in a splice keeps the binding of the caller, and a name that a
  quote binds has a fresh identity. A name of a quote that the quote does
  not bind is a declaration of the module of the macro or a name of the
  language, such as `len`, `Some` and `IOError::Os`. The head of a call of
  a quote is such a name too, also where the quote binds its spelling, and
  the entry `main` is no function of a quote (`E_MAIN`).
- A quote names what a function with macros or IO can name. A function
  with an `Fn` type in its signature is an error in a quote (`E_NAME`), in
  every function, and so is a function outside the head of a call: a
  function is no value of a quote.
- The function must be able to name each declaration of the module of the
  macro. The module of the function gives the name the same declaration,
  or the declaration is a function that a path from the root of the
  package, or from a dependency of the package of the function, leads to.
  A private function of another module and a function of a package that is
  no dependency make the function a function with macros or IO, with a
  note.
- A name of the language in a quote means the language. The indexed
  language reads a declaration, an import and a dependency of a module
  before such a name, so a function whose module has one of them with the
  name, such as a dependency `IOError` beside a quote with `IOError::Os`,
  is a function with macros or IO, with a note. The same holds for the
  types `String`, `IOError`, `ErrorKind` and `UTF8Error` and the integer
  types of a fixed width of a binding, and for a pattern `IOError::Name`.
  An import of such a type from its library under its own name, such as
  `use std::utf8::String;`, gives the name no other meaning. A name that a
  function with macros or IO alone has, such as `pure`, makes the function
  one too.
- A binding of the function cannot have the name of a declaration or of a
  name of the language that an expansion of one of its calls uses
  (`E_DUPLICATE`). For example, a function with `let len = 2;` cannot call
  a macro whose quote has `len($v)`.
- The names of an expansion count as names of the function. An expansion
  that names a function with macros or IO makes the function one too.
- A macro call in a function without a `while`, a `loop`, a finite binder
  and an `Fn` type makes the function a function with macros or IO.
- A diagnostic in an expansion has the place of the macro call for a token
  of the quote, and the place of the token for a token of an argument.

The macro calls of the ordinary functions of a program share one budget of
expansion work. A function with its expansions has the checking budget of
the indexed language (`E_LIMIT`).
