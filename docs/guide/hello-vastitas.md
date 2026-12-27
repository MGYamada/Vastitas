# Hello, Vastitas

This section writes the smallest program, checks it, builds it and runs it.
It then shows what the compiler prints for a program that it rejects.

## The smallest program

A program that you can run has an
[*entry point*](../appendix/glossary.md#entry-point): the function `main`,
which takes no arguments. This program returns an `Int`. Running it computes
that integer, and the executable exits with it: the integer becomes its
[*exit status*](../appendix/glossary.md#exit-status).
The [example file](https://github.com/MGYamada/Vastitas/blob/main/tests/fixtures/llvm-cli/main.vast) holds the program
`fn main() -> Int { 40 + 2 }`.

The empty parentheses mean that `main` takes no arguments. The expression
between the braces gives the integer result.

## `check` and `build`

Run these commands from the repository root after [installation](installation.md).

```sh
target/lake/release/vastitas check tests/fixtures/llvm-cli/main.vast
target/lake/release/vastitas build tests/fixtures/llvm-cli/main.vast -o target/hello
./target/hello
echo $?
```

```text
checked tests/fixtures/llvm-cli/main.vast
built target/hello
42
```

The shell prints the exit status. The executable writes nothing.
The kernel checks every function. A file without `main` can pass `check`,
but `build` needs an entry point.
A failed build leaves an existing output in place.

## Printing a value

The next program returns `StdIO<Int>`. The host runs the action once.
`program` names its two streams, `out` and `log`, and declares which one
each output effect can use. `--dep monad=./monad` gives the compiler the
package that defines the two macros and the function `exit_status`.

```vast
{{#include ../../examples/book/programs/hello.vast}}
```

```sh
target/lake/release/vastitas build examples/book/programs/hello.vast --dep monad=./monad -o target/show
./target/show
```

The executable writes `40 + 2 = 42` to standard error and `42` to standard
output. It exits with status 0.

`show!` prints the expression and its value, then returns that value.
`println!` reads `{answer}` from the literal format and prints the value on
its own line. The macros propagate a failed write through `Result`.
`bind` passes that result to `exit_status`, which returns an action with
the integer from `Ok` or 1 for `Err`. See the
[output rules](../language/programs.md#showing-values-with-show) and
[reading a token](../language/macros-and-io.md).

## When the compiler says no

In
[`examples/reject/types/bool-result.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/reject/types/bool-result.vast)
`main` promises an `Int`, and its body is the Boolean `true`:

```vast
{{#include ../../examples/reject/types/bool-result.vast}}
```

```sh
target/lake/release/vastitas check examples/reject/types/bool-result.vast
```

The compiler prints one
[*diagnostic*](../appendix/glossary.md#diagnostic) and exits with status 1:

```text
{{#include ../../examples/reject/types/bool-result.stderr}}
```

A diagnostic names the file, the line and the column of the mistake, and
then gives a code and a message. Here the mistake is at line 1, column 20,
where `true` begins. The code `E_TYPE` names the kind of rule that the
program breaks, and the message says what the rule expects there. `build`
reports the same diagnostic and writes no executable.
[Chapter 13](diagnostics-and-cli.md) explains how to read diagnostics.

## A program with geometry

Integers alone do not show what Vastitas is for.
[`examples/book/geometry/pointed.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/geometry/pointed.vast)
is a preview of the geometry that later chapters teach:

```vast
{{#include ../../examples/book/geometry/pointed.vast}}
```

```sh
target/lake/release/vastitas build examples/book/geometry/pointed.vast -o target/pointed
./target/pointed
```

The executable writes no line and exits with status 0. The program builds an
affine space of dimension 3 with its origin and passes the two around as one
value. `main` returns 0 when the object that comes back has dimension 3, and
1 otherwise. The type `Point<X, Base(QQ)>` of a point names the object `X`
that the point lies on. The compiler follows that object through every call.
It accepts `preserve(X, x)` because `x` is a point of `X`, and it rejects a
point of another object, even an object of the same dimension.

You do not need to read this program yet.
[Chapter 7](indexed-geometry.md) explains objects, points and the constructs
`pack` and `unpack`.

> **What is checked.** No command accepts a program on the word of the
> frontend alone: a missing kernel, a rejected program and a failed native
> build are each an error. The kernel checks every function before it
> generates code, including a function that `main` never calls.
> [Guarantees](../language/guarantees.md#check-before-generating) states
> these rules and says what backs them.

## See also

- [Programs](../language/programs.md): source files, the two ways to give
  the compiler a program,
  [the entry point](../language/programs.md#the-entry-point) with its exit
  status, and [`show!`](../language/programs.md#showing-values-with-show).
- [Functions](../language/functions.md) and
  [Block expressions](../language/expressions.md#block-expressions): the
  form of `main` and of its body.
- [Diagnostics](../language/diagnostics.md): the form of a diagnostic, and
  [the exit status](../language/diagnostics.md#exit-status) of the compiler.
- [Appendix A](cli.md): the commands in full.
