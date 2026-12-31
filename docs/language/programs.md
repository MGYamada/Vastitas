# Programs

A **program** is the set of source files that the compiler checks together, its
compilation unit. A program comes from one of two inputs:

- **Flat mode**: an entry file and the library files that `--lib` names, as in
  `vastitas check app.vast --lib lib.vast`.
- **Manifest mode**: a package manifest, as in
  `vastitas check --manifest-path Vastitas.toml`. The manifest names the root
  source file and the packages it depends on. [Packages](../packages.md)
  describes manifests and modules.

`vastitas check` checks a program. `vastitas build` checks it and then builds a
native executable from its entry point. [Appendix A](../guide/cli.md) describes
the commands.

## Source files

> **Syntax**
>
> ```text
> SourceFile -> Item* | EffectItem+
> ```

A source file is a sequence of [items](items.md). A file that declares
macros or uses the [IO and text language](macros-and-io.md) uses
`EffectItem`. Each form has its own block and expression grammar. A
function of such a file is an `EffectFunction` or a `Function`, as
[Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
decides.

Rules:

- The compiler parses each file on its own. An item must end in the file where
  it begins. An item that reaches the end of its file is an error (`E_PARSE`).
- Items are declared at the top level of a file or of a
  [module](modules.md). A `let` binding outside a function is an error
  (`E_PARSE`).

## Flat mode

In flat mode the entry file and its libraries form one namespace. Every
function of every file is visible in every other file, in both directions.
A flat program can name path dependencies explicitly. For example,
`vastitas check app.vast --lib lib.vast --dep monad=./monad` makes
`monad::io` available to both files. The package keeps its own namespace
and visibility. [Items](items.md#kinds-of-items) lists the other items
of a flat program.

Rules:

- Each input must name a file whose name ends in `.vast`. Another input is an
  error (`E_INPUT`). The compiler does not expand a directory.
- A library path is relative to the working directory of the command.
- Each file must be supplied once. A file supplied twice, even as both the
  entry file and a library, is an error (`E_INPUT`).
- The items of all files share one namespace, so the rule of
  [Names of items](items.md#names-of-items) on equal names applies across
  files.
- A library must not define `main`. A function `main` in a library is an
  error (`E_LIBRARY`) when no other file defines one.
- When two files define a function `main`, such as the entry file and a
  library, the rule on equal names reports the second one
  (`E_DUPLICATE`), and the compiler reports no `E_LIBRARY`.
- Each `--dep alias=directory` names one package directory containing
  `Vastitas.toml`. Repeat the option for distinct aliases. Paths are
  relative to the working directory. The compiler follows the named
  packages' dependencies. There is no automatic import of a package.
- An ordinary flat program can use `use` for its named dependencies and
  its own macro definitions. Declaring a module requires a manifest.
- Flat mode and `--manifest-path` must not be combined. Both together are an
  error (`E_USAGE`).

The standard library supplies flat libraries for exact arithmetic, such as
`stdlib/src/arithmetic/int.vast`, which its
[README](https://github.com/MGYamada/Vastitas/blob/main/stdlib/README.md)
lists. This program calls `int_add` from that library:

```vast
{{#include ../../examples/book/stdlib/stdlib-arithmetic.vast}}
```

```sh
target/lake/release/vastitas build examples/book/stdlib/stdlib-arithmetic.vast \
  --lib stdlib/src/arithmetic/int.vast \
  --lib stdlib/src/arithmetic/nat.vast -o target/stdlib-arithmetic
./target/stdlib-arithmetic
```

The executable writes `int_abs(int_neg(answer)) = 42` and
`nat_sub(nat_add(2, 3), 8) = 0`, and exits with status 0.

## Manifest mode

In manifest mode the manifest names a root source file, and the
[modules](modules.md) of each package form a tree under it. The **root
package** is the package of the manifest that the command names. Names are
visible across modules through `use` imports and `pub` visibility.
[Packages](../packages.md) gives the rules of manifests and of the package
graph.

Rules:

- A program contains only the packages that its manifests name.
- Both modes bind the five arithmetic names of the
  [operator prelude](expressions.md#operator-expressions). Libraries and
  imports are explicit.

## The entry point

The **entry point** of a program is the function `main` of its entry file in
flat mode, or of the root module of its root package in manifest mode. An
executable evaluates `main`. If it returns a standard IO action, the host runs
that action once. The **exit status** is the resulting `Int` modulo 256,
which is never negative, as in C and POSIX. The
executable writes nothing for the result. A program returns 0 on success. The
entry point `fn main() -> Int` is pure. To write a line, return
`StdIO<Int>` and perform the write in a callback that borrows a stream.
See [`println!` and `show!`](#showing-values-with-show).
The compiler checks every function of a
program, whether or not `main` calls it, before it generates any code.

Rules:

- The entry point must have the signature `fn main() -> Int` or
  [`fn main() -> StdIO<Int>`](#standard-io). Another
  signature is an error (`E_MAIN`). In manifest mode, a function named `main`
  in another module can be an ordinary function. The `StdIO` entry must
  be in the root module of the root package.
- A [generic](../stage1a.md#generic-declarations) named `main` is an error (`E_MAIN`)
  in flat mode and in the root module of the root package.
- `vastitas build` requires an entry point. A program without one is an error
  (`E_MAIN`). `vastitas check` accepts a program without an entry point, such
  as a library.
- In manifest mode the entry point may also be a resource function
  `resource fn main() -> Int`, under the rules of
  [Resource functions](../storage/resource-programs.md#resource-functions).
  Its `Int` result is the exit status in the same way.
- The exit status of the result `r` is the remainder of `r` divided by 256
  that lies in 0 to 255: 300 gives 44, and −1 gives 255.
- An error at run time, such as a failed `expect`, stops the executable with
  a message on standard error and a nonzero exit status.

In this program `main` returns `0` when the subtraction stops at zero, after
it shows the difference:

```vast
{{#include ../../examples/book/expressions/saturating-subtraction.vast}}
```

The executable writes `n - 5 = 0` and exits with status 0.

## Standard IO

An action of type `StdIO<T>` describes a computation that will produce a
`T`. The host runs the action returned by `main` once. `pure(x)` returns an
action that delivers `x`. `StdIO::from_fn(program)` delays a callback.
`bind(m, finish)` consumes `m` and returns an action that runs `m`, gives
its result to `finish` once and runs the resulting action. A program cannot
call `main`, take it as a function value or execute actions itself.

### Reading and writing

This program reads a decimal integer, shows it on standard error and
writes its binary representation on standard output. The
[macro and IO rules](macros-and-io.md) explain the declarations and `?`.

```vast
{{#include ../../examples/packages/stdio/src/main.vast}}
```

Build the example with
`vastitas build --manifest-path examples/packages/stdio/Vastitas.toml -o target/stdio-demo`.
With input `5`, the executable writes `x = 5` on standard error and
`00000101` on standard output and exits with status 0. End of input or
a malformed integer gives status 1 through the `Err` arm. The same file
works with `--dep monad=./monad` in place of its manifest.

### Indexed callbacks

Programs using indexed declarations, generic dispatch, geometric objects
or loops can write scalar values through the following stream methods.
Their callbacks use the existing [expression](expressions.md) language.

> **Syntax**
>
> ```text
> StdIOFunction -> `fn` IDENTIFIER `(` ( StdIOParameter `,`? )? `)` `->` `StdIO` `<` StdIOType `>`
>     ResultEffects? `{` Statement* StdIOBinding* StdIOAction `}`
> StdIOParameter -> IDENTIFIER `:` StdIOType
> StdIOType -> ScalarType | PairType
> ResultEffects -> `!` `{` `result` `(` ( OutputEffect ( `,` OutputEffect )* )? `)` `}`
> StdIOBinding -> `let` IDENTIFIER `=` StdIOAction `;`
> StdIOAction -> ( `StdIO` `::` )? `pure` `(` Expression `)`
>     | `StdIO` `::` `from_fn` `(` `fn` `(` StreamParameters? `)` `->` StdIOType
>       `!` `{` StreamEffects? `}` BlockExpression `)`
>     | `StdIO` `::` `from_fn` `(` Path ( `,` Expression )? `)`
>     | ( `StdIO` `::` )? `bind` `(` StdIOAction `,` Path `)`
>     | Path `(` Expression? `)`
>     | IDENTIFIER
> StreamCallback -> `fn` IDENTIFIER `(` StreamParameters ( `,` StdIOParameter )? `)`
>     `->` StdIOType `!` `{` StreamEffects `}` BlockExpression
> StreamParameters -> StreamParameter ( `,` StreamParameter )*
> StreamParameter -> IDENTIFIER `:` `&` `mut` ( `StdOut` | `StdErr` )
> StreamEffects -> StreamEffect ( `,` StreamEffect )*
> StreamEffect -> OutputEffect `(` IDENTIFIER `)`
> OutputEffect -> `io` `.` ( `stdout` | `stderr` )
> ```

A callback in this grammar computes an `Int`, `Nat`, `Bool`, `Unit`,
`Pair<Int>` or `Pair<Nat>`. A bare value in place of an action is an
error (`E_TYPE`). In this example `program` writes `40 + 2 = 42` to
standard error. Its result becomes the argument of `finish`. The action
returned by `finish` writes `42` to standard output and returns `0`.

```vast
{{#include ../../examples/book/programs/stdio-bind.vast}}
```

- Each stream may appear once. Its parameter needs a distinct name and
  exactly one matching effect. The order of the effects is free.
  `io.stdout(out)` binds `out: &mut StdOut`, and `io.stderr(err)` binds
  `err: &mut StdErr`. A missing or
  mismatched binding is an error (`E_EFFECT`). The names cannot be rebound
  or used as data.
- `StdIO::from_fn(write, answer)` supplies one data argument after the
  streams. A named function with no streams can also supply the result.
  Both forms require a concrete function returning data. A callback
  borrowing a stream cannot be called directly or taken as a `Fn` value.
- `bind` and `StdIO::bind` take a named continuation with one data
  parameter of the preceding result type. It must return an action.
  The built-in continuation `pure` or `StdIO::pure` carries the value
  forward unchanged, with the same effects. For example,
  `bind(bind(start(), step), finish)` runs the three actions
  in order. All names in each function resolve in its defining module.
  A callback or action builder cannot be a method or a finite template.
- To name an action, write `let m = StdIO::from_fn(program);` followed
  by `bind(m, finish)`. Each such binding moves the preceding action into
  the next binding or the final result. A move consumes the action.
  Reusing it or dropping it, including through `let _ =`, is an error.
  Data statements precede the chain of action bindings. Actions cannot
  be stored in data or passed to ordinary calls.
- A public function in a package returning an action with output effects
  must declare an upper bound, for example `!{result(io.stdout, io.stderr)}`.
  The checker combines the effects of successive actions and checks the
  bound. Private functions, flat files and the entry point may omit the
  bound and use the inferred effects.

`StdIO::from_fn` also accepts a closed inline function. It can return
any of the intermediate types above. It cannot capture a surrounding
binding. Place any data statements it needs inside its body. This example
has the same output and exit status as the named version.

```vast
{{#include ../../examples/book/programs/stdio.vast}}
```

## Showing values with `show!`

For the [library macros](macros-and-io.md#output-macros), import
`monad::io::show` and `monad::io::println`. In a callback returning
`Result<Int, IOError>`, write `let x = show!(40 + 2);` and
`println!("{x}");`. The first writes `40 + 2 = 42` to standard error,
then the second writes `42` to standard output. Both propagate failure.
To migrate an old `println!(42);`, use `println!("{}", 42);`. An old
direct output statement in a pure entry is an error (`E_EFFECT`).

The indexed callback grammar above provides two explicit methods.

> **Syntax**
>
> ```text
> PrintlnStatement -> IDENTIFIER `.` `write_line_or_exit` `(` Expression `)` `;`
> ShowStatement -> `let` IDENTIFIER ( `:` Type )? `=` IDENTIFIER `.` `show_or_exit` `(` Expression `)` `;`
> ```

Rules:

- `out.write_line_or_exit(e);` writes the value and a line feed. It can
  stand at the top level of the callback, inside a loop or on a branch
  of an `if` statement or the final conditional.
- `let x = err.show_or_exit(e);` binds the evaluated value of `e`.
  It writes the expression label, ` = `, the value and a line feed to
  standard error. Use it as a whole immutable initializer at the top
  level of a callback. Each method requires its declared receiver.
- An explicit write failure exits with status 1. The host preserves a
  prior nonzero status on a failed final flush. These methods accept
  the six data types of indexed callbacks and the represented reals
  `F32<RR>` and `F64<RR>`. To handle write errors in
  source code, use the fallible [output macros](macros-and-io.md#output-macros).
- A display evaluates its expression once. Decimal integers, `true`,
  `false`, `()` and pairs such as `(1, 2)` have the same spelling on both
  streams. A represented real prints as `0x` and 8 or 16 lowercase
  hexadecimal digits, most significant first. Checking and building never
  run the program.

```vast
{{#include ../../examples/book/functions/calls.vast}}
```

The executable writes `add_twice(2, 20) = 42` and exits with status 0.

The `write_line_or_exit` in the loop of this program writes one line for each prime:

```vast
{{#include ../../examples/book/programs/lines-in-loops.vast}}
```

The executable writes the eight primes from `2` to `19` to standard output and
`count = 8` to standard error, and it exits with status 0.

> **Implementation note.** The [wire protocol](../protocol.md#observations-of-show)
> carries `observations` on the declaration containing each indexed callback
> body. Each label must agree with the source tokens of its initializer. A flat program becomes the root module of one package.
> The kernel checks that each observation names a top-level statement in
> order and that each value has a displayable type. It associates each use
> of a callback in the entry with its own bindings. Core stays pure and
> code generation sequences the writes.
> The value of an output enters a block of its own, so the program writes it
> each time that control reaches this block.
>
> Standard output has a buffer of 64 KiB. The executable writes the buffer when
> it is full, before it writes to standard error, and when it ends. On a
> terminal it writes each line at once.
