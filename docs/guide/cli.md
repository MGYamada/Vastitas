# Appendix A: CLI reference

This appendix describes the command `vastitas`: its commands and options,
what each command reads and writes, its environment, and the checks that it
makes on the kernel before it builds. [Chapter 13](diagnostics-and-cli.md)
teaches the two commands that a program needs.
[Programs](../language/programs.md) defines flat mode, manifest mode and the
entry point, and [Diagnostics](../language/diagnostics.md) gives the form of a
diagnostic and the exit status. This appendix repeats none of their rules.

## Synopsis

```text
SOURCE = INPUT.vast [--lib LIBRARY.vast]... [--dep NAME=PATH]... | --manifest-path Vastitas.toml
TARGET = --target-triple TRIPLE --data-layout LAYOUT
MODE   = --mode=fast | --mode=official

vastitas check SOURCE [--print-function-revision | --expect-function-revision FILE]
vastitas check SOURCE --native [--expect-function-revision FILE]
vastitas check SOURCE --llvm-preview TARGET [--expect-function-revision FILE]
vastitas check SOURCE --llvm-proof-input TARGET
vastitas check SOURCE MODE TARGET
vastitas build SOURCE -o OUTPUT [--llvm-preview] [--openblas-prefix PREFIX] [--native-cc COMPILER] [MODE | --expect-function-revision FILE]
vastitas audit-lean LEAN4EXPORT.ndjson
vastitas --help
vastitas --version
```

## Commands

| Command | What it does | What it writes on success |
| --- | --- | --- |
| `check` | Checks a program. The program need not have an entry point | The line `checked INPUT`, the line `checked INPUT for TRIPLE` with `--native`, the JSON receipt with `--print-function-revision`, the complete LLVM assembly with `--llvm-preview`, proof input JSON with `--llvm-proof-input`, or the [verification receipt](#verification-modes) with `--mode`, on standard output |
| `build` | Checks a program in the same way and then builds an executable from its entry point | The file `OUTPUT`, and the line `built OUTPUT` on standard output |
| `audit-lean` | Rechecks an exported Lean proof with a second checker. It checks no program. [`audit-lean`](#audit-lean) describes it | A report of four lines on standard output |
| `--help`, `-h` | Prints the usage. `vastitas` without arguments does the same, and so do `check`, `build` and `audit-lean` with `--help` or `-h` as their only argument | The usage on standard output |
| `--version` | Prints the version of the compiler and the one version of the [wire protocol](../appendix/glossary.md#wire-protocol) that it speaks, its [schema epoch](../appendix/glossary.md#schema-epoch) | One line, such as `vastitas 0.1.8 (wire protocol 10)` |

`--help` and `--version` read no file and start no kernel.

Rules:

- No command runs the program that it checks or builds.
- `check` and `build` accept a program only when the kernel accepts it.
  A missing kernel, a kernel that does not match the compiler and a failed
  native build are errors. No command falls back to the checks of the
  frontend alone, as [Check before generating](../language/guarantees.md#check-before-generating)
  says.
- A command that fails writes its diagnostics to standard error and nothing
  to standard output.

## Options

| Option | Commands | Meaning |
| --- | --- | --- |
| `INPUT.vast` | `check`, `build` | The entry file of [flat mode](../language/programs.md#flat-mode) |
| `--lib LIBRARY.vast` | `check`, `build` | A library of flat mode. The option may repeat |
| `--dep NAME=PATH` | `check`, `build` | A local package directory with a `Vastitas.toml` manifest. Repeat for distinct dependency names. A manifest with the same dependencies accepts the same source files |
| `--manifest-path Vastitas.toml` | `check`, `build` | The root manifest of [manifest mode](../language/programs.md#manifest-mode) |
| `-o OUTPUT` | `build` | The file of the executable. `build` requires it |
| `--openblas-prefix PREFIX` | `build` | The directory of the OpenBLAS library for a [numerical build](#numerical-builds) |
| `--print-function-revision` | `check` | Print the independently checked function revision as one JSON object on standard output |
| `--expect-function-revision FILE` | `check`, `build` | Require the current kernel to reconstruct the revision in this file |
| `--native` | `check` | Also check the LLVM module that `build` makes for this computer. [Checking the native module](#checking-the-native-module) describes it |
| `--llvm-preview` | `check`, `build` | Print the checked LLVM module on `check`. Accepted for compatibility on `build` |
| `--llvm-proof-input` | `check` | Write the LLVM report and full function revision for one emission as JSON |
| `--mode=fast`, `--mode=official` | `check`, `build` | Prove the LLVM module of the program and replay the proof with the checker of the mode. [Verification modes](#verification-modes) describes them. `--mode fast` and `--mode official` are the same options |
| `--target-triple TRIPLE`, `--data-layout LAYOUT` | `check --llvm-preview`, `check --llvm-proof-input`, `check --mode` | Supply both fields of the LLVM module header |
| `--native-cc COMPILER` | `build` | The compiler and linker of a numerical build, or the host linker of an LLVM build |

For example, capture the revision of an assembly and require it when building:

```sh
vastitas check --manifest-path Vastitas.toml --print-function-revision > functions.json
vastitas build --manifest-path Vastitas.toml --expect-function-revision functions.json -o program
```

The receipt contains the protocol input, including source locations and package
paths, as well as the resolved functions and method selections. A change to an
unselected body or to a recorded path can invalidate it. Checking or building
with the receipt rechecks the program; a stale or altered receipt is an error
(`E_FUNCTION_REVISION`). The two revision options cannot be combined. The CLI
limits a receipt file to 16 MiB including its final newline; the complete
request must also fit the ordinary protocol bound. The receipt covers function
selection on the current Core route. It is not a native or LLVM certificate.

Rules:

- The options and the entry file may stand in any order after the command.
- A command names either one entry file or one manifest. Both, neither or a
  second entry file is an error (`E_USAGE`), and so is `--lib` or `--dep` with a
  manifest.
- Use `--dep monad=./monad` to import `monad::io` in a single file. The
  path starts at the working directory. A dependency does not import its
  names or grant access to any stream. `--lib` still adds a source file to
  the entry namespace.
- `--manifest-path`, `-o`, `--openblas-prefix` and `--native-cc` may each
  appear once. A second one is an error (`E_USAGE`).
- The argument of an option must not begin with `-`. Write a path with such a
  name as `./-name`. The arguments of `--openblas-prefix` and `--native-cc`
  must not be empty. Otherwise it is an error (`E_USAGE`).
- A `--native-cc` path that contains `/` is relative to the directory where
  `vastitas` runs, like the other paths. A bare name such as `cc` is looked
  up on `PATH`.
- `-o`, `--openblas-prefix` and `--native-cc` with `check` are errors
  (`E_USAGE`), and so are `build` without `-o`, an unknown command and an
  unknown option.
- The usage follows the `E_USAGE` of an invalid command line of `check` or
  `build`. No usage follows the `E_USAGE` of `audit-lean`, or that of a
  numerical option for a program that needs none.
- [Building a numerical program](../linalg/maps-and-gemm.md#building-a-numerical-program)
  says which programs need `--openblas-prefix` and which must not have it.

## Checking the native module

`check` reads a program without the [limits of LLVM
builds](../language/limits.md#limits-of-llvm-builds). `check --native` also
translates it for this computer, with the target that `build` selects, and
checks the LLVM module. It refuses a program with the diagnostics of `build`:

```sh
vastitas check main.vast --native
```

```text
checked main.vast for arm64-apple-macosx14.0.0
```

The command prints no module, starts no linker and writes no file. Success
therefore says nothing about the linker, about OpenBLAS or about a run of the
program. A library without `main` is accepted too. Like `build`, the option
needs a compiler built with LLVM (`E_BUILD`).

## LLVM preview

From v0.1.1, `build` always generates LLVM. The preview flag remains
available for inspecting assembly. No failure of a build triggers another
backend.

Every program that passes `check` has a translation, with a `fn main` or a
`resource fn main`, and so has every library. The functions can hold numbers, finite values, objects, packages and values of
indexed families, such as morphisms and covectors, in any combination. A
differential or a cotangent pullback calls the reverse function that the kernel
generates for it. Each call of an
[indexed primitive](../development/primitives.md) is a call of the runtime
library, which holds the compiled Lean definitions that the kernel evaluates.

Only the preview translates a library. The module of a library holds its pure
functions, and a `resource fn` adds no code to it.

A `resource fn` can take its extents from values of the running program. The
entry tests each such extent, and each condition on it that the checker left
open, before the statement that needs it. A false test ends the program with an
`E_RUNTIME_EXTENT` or `E_RUNTIME_GUARD` message and status 1.
[Runtime extents](../storage/resource-programs.md#runtime-extents) gives the
conditions.

The kernel runs the program once within a budget before it accepts the build,
and the work of each primitive counts toward that budget. A program beyond it,
or beyond the size limits of a module, is an error (`E_LIMIT`).

A native executable carries a JSON build record. On Linux x86-64,
the LLVM SDK can extract the record into a file.

```sh
llvm-objcopy --dump-section .vastitas.build=build.json ./program ./program-copy
```

On macOS arm64, use `__TEXT,__vastitas` for the section name.
The `llvm.ir` field holds every byte of the checked assembly. The record also
gives the native target, code generation settings and the ordered linker
arguments for the program. It identifies private inputs by SHA-256.
When the [generated runtime](../internals/driver.md#the-generated-runtime)
is present, the record identifies its LLVM text and object separately.
The `runtime.parts` field lists the components used for this build.
Boxed integer programs include the Lean runtime archive. Programs that call an
indexed primitive also include the archive of the compiled primitives and the
archive of Lean's core library. Numerical
programs include the OpenBLAS headers and archive. The record describes
the build under the host linker and system library assumptions.
[Native generation](../spec/compiler-ir.md#compiler-ir.backend)

With `--llvm-preview`, a library gives a module without `main`. The module
contains every function of the library that has an instance, and every function
that they call. A public function of the root module is an external function
`@vq_f<n>`. The comment line `; public <name>` before it gives the source name.
A function with several methods has one symbol for each method, and the kinds of
the arguments tell them apart. A public function that takes static arguments has
no symbol, and the command names it in a note. The comments `; flow -> …` and
`; block (…)` give the kinds of the result and the arguments. The number of a
symbol can change with the source, and the preview promises no stable ABI.

| Kind | Argument | Result |
| --- | --- | --- |
| `Bool` | `i32`, 0 or 1 | `i32`, 0 or 1 |
| Finite value | `i32`, its ordinal in the declaration | `i32`, the ordinal |
| `F32<RR>`, `F64<RR>` | `float`, `double` | `float`, `double` |
| `Nat`, `Int`, a pair, an object, a package or an indexed value | A borrowed Lean object | An owned Lean object |

For example, `pub fn difference(a: Nat, b: Nat) -> Nat { a - b }`
generates a call to the saturating subtraction routine. A finite lookup reads a
constant array. An ordinal outside its axis gives `UINT32_MAX`, so a caller of
another language can pass every word. A foreign caller initializes the Lean
runtime and links the runtime objects of the calls that the module declares.

One emitter writes the module of every program whose `main` is an ordinary
function and of every library. The functions can call other checked functions.
The module keeps each direct call, borrows the callee's arguments, and returns
one owned object per call that gives a `Nat`, an `Int` or a pair. The hosted
`main` initializes the pinned Lean runtime and consumes the returned `Int`
to obtain the exit status. The entry uses the residue modulo 256 for the
process exit status. The checker evaluates the entry at build time with a size
bound on intermediate integers. The preview checks the closed entry at Core, both
MidIR phases and the parsed module. It also validates each function without a
branch, a loop or a finite value against its Core body, with each call matched
to its callee. Its evaluation budget
allows up to 4,096 bits per intermediate and 32,768 units across calls,
parameters and operations.
A source build of this form needs the pinned Lean toolchain to link the generated integer operations.

When `main` returns only integer literals and the program computes with no other
`Nat` or `Int`, the module holds each literal as its exit status. Such a
program calls no Lean runtime, and the build links none. A `main` that calls
the selected method of an assembled Boolean family and returns a literal on
each path has this form. The checker retains the other specializations of the
family and checks the selected contribution against the current revision.

An executable can also call functions on finite tags and Booleans
across packages. It can look up tables with zero to six ordered inputs, compare
tags, combine Boolean values with `!`, `&&` and `||`, take branches and return
an integer exit status. The compiler folds `==` and `!=` between two integer
literals of the same type using their full values. For example, `0 == 256`
is false even though both integers give exit status zero.
A nullary table has one row. For two or more inputs,
each coordinate must be in range before the helper computes a row-major index. For example, the closure Monad
program calls all four functions in the optional `monad::kleisli` module.
The checker checks every body. The linker starts at `main` or the calls of
a resource schedule. It follows calls and static function arguments, keeping
all emitted specializations of each family it reaches. A library keeps all
root functions and the families that the root edits or seals with `assemble`.
For each retained reverse site the linker keeps the generated backward
function and checks its address after linking against that of its caller.
Repeated calls each count toward the entry's table lookup work limit.
[Source fixtures and retained LLVM assembly](https://github.com/MGYamada/Vastitas/tree/main/llvm/docs)

`check --llvm-preview` checks the source and prints the complete canonical
LLVM assembly for the supplied header. This command works with the default
compiler build. It ends after the compiled Lean checker has recovered the
modeled module from those bytes. A saved function revision can be required
with `--expect-function-revision`. The revision and the assembly each occupy
standard output, so `--print-function-revision` and `--llvm-preview` cannot
be combined.

A program with macros or IO that calls functions of
[ordinary modules](../language/macros-and-io.md#calls-of-ordinary-functions)
has two LLVM modules. The preview prints the module of the entry, which
declares the called functions, and writes a note about the second module to
standard error. `build` compiles both modules, and the build record of the
executable holds the text of the second one in `llvm.callees`.

`check --llvm-proof-input` takes the same target arguments and writes one JSON
object. Its `llvm.ir` string contains the complete assembly and its `revision`
object includes the original protocol-10 input and the checked function
selections from that emission. The stage verifier reconstructs both from the
input before checking its certificate. This output form is exclusive with
`--llvm-preview`, `--print-function-revision` and `--expect-function-revision`.
The compiled checker reports `official_kernel_checked: false` in this output.

The root Lake build enables LLVM. When
compiling the driver, set `LLVM_SYS_231_PREFIX` to the installation of LLVM
23.1.4. The driver obtains the host triple and data layout from libLLVM,
checks the program, compares the complete assembly read back from its private
directory with the checked output, and passes that buffer to libLLVM to
produce an object. For a boxed integer program, the pinned `leanc` links the
object with the generated runtime object and the Lean runtime. A program that
calls an indexed primitive also links the embedded archive of the compiled
primitives. Other supported
entries link with the host `cc`, and so does a boxed program with a GEMM,
whose ABI checks need the headers of the host. Both accept `--native-cc` and install the
executable under the ordinary [output rules](#the-output-of-build).
A NativeFast GEMM uses `--openblas-prefix PREFIX`. The driver
stages the two provider headers and the static OpenBLAS archive from that prefix.
It generates the numerical adapter with the storage runtime. The host compiler
checks the ABI declarations against the headers and links the archive with
the program and runtime objects.
Other LLVM entries reject the prefix. The host determines the build target.

## Verification modes

The [macro and IO language](../language/macros-and-io.md#checking-boundary)
supports ordinary `check`, `check --native`, LLVM preview and `build`.
It has no proof input for the verification modes or MidIR census.
Requests for those operations fail with `E_UNSUPPORTED`.

`check --mode=fast` and `check --mode=official` prove that the LLVM module of
a program is the module of its checked model. Then they replay that proof
with an independent checker. Both modes take `--target-triple` and
`--data-layout`. Neither combines with `--llvm-preview`, `--llvm-proof-input`,
`--print-function-revision` or `--expect-function-revision`. The modes are
opt-in: without `--mode`, `check` and `build` prove nothing beyond their
ordinary checks.

`build --mode=fast` and `build --mode=official`
prove the LLVM module that the build links, for the target of the host, in
the same way. The build links and installs `OUTPUT` only after the replay
succeeds. A verification failure leaves an existing `OUTPUT` as it was. `build --mode`
does not combine with `--expect-function-revision`.

The two modes prove the same obligations. They cover the protocol input, the
function revision, the typed instruction graph, the integer result and every
byte of the LLVM module. For a program with output statements, this
includes the calls and label bytes. Formatting in the runtime and writes
to the two streams are covered by native tests. For a program whose `main` is
an ordinary function, the Lean kernel checks the complete module, runs its
entry to the integer result and prints every byte. The receipt then names the
endpoint `execution model and complete LLVM bytes`. Its field `runtime_abi`
names the runtime interfaces that the module calls: `boxed integer shim v1`,
`hosted storage runtime calls`, or both. For a module without such a call it is
`hosted i32 exit status`, or `no runtime calls` for a library. A library without
`main` has no integer result, and its receipt gives `integer_result` as `null`. The proof also covers the source files and manifests,
which the command reads again from disk: the public decoder of the wire
program accepts them, and a Lean proof checks every step of the manifest
reader. Before the proof the command loads and parses the program a second time
from the files and requires the same request, byte for byte. The request names
a file by its [label](../appendix/glossary.md#package-label) and not by its
place on the disk, so a package gives the same certificate in any directory.
The modes differ only in the checker that replays the sealed export of the proof:

| Mode | Checker | `official_kernel_checked` |
| --- | --- | --- |
| `fast` | `nanoda_bin` 0.4.19 of the pinned Lean 4.35.0 toolchain | `false` |
| `official` | `leanchecker --from-export` of the pinned Lean 4.35.0 toolchain, the official Lean kernel | `true` |

Rules:

- A mode certifies a program and a library without `main`. The rules below name
  the modules of the preview that no mode certifies. The declarations of one
  module, such as its types and finite tables but not its functions, may have
  at most 524,288 bytes in the text that the kernel decodes. A table of
  25 × 25 rows fits: on an Apple-silicon Mac its declarations took the kernel
  6.0 GiB, close to the limit of a worker, and a host that needs more memory
  can fail there with `E_VERIFY`. So can a host with less memory: on a macOS
  runner with 7 GB, a table of 22 × 22 rows exceeded the time limit
  ([#1050](https://github.com/MGYamada/Vastitas/issues/1050)). The kernel
  checks the lines of a program or a library in parts, and one function is in
  one part. The entry of a `resource fn main` is one such function, with every
  call of a storage, numerical or tensor operation. A module beyond this bound is an
  error (`E_VERIFY`) before any proof starts. A program or a library that calls an indexed
  primitive also fails before the driver locates the proof oracle
  ([#1176](https://github.com/MGYamada/Vastitas/issues/1176)).
  Both modes reject a module with a backward edge
  ([#1200](https://github.com/MGYamada/Vastitas/issues/1200)). A
  [loop](control-flow-and-pairs.md#loops) that can repeat makes one in every
  function that the module keeps. A loop in a function outside the entry's
  reach therefore need not prevent verification of a program. A program whose run stops at
  a test of a [runtime extent](../storage/resource-programs.md#runtime-extents)
  is an error (`E_VERIFY`) too, because no certificate covers such a run.
  A [cell read](../storage/resource-programs.md#cells-and-expressions)
  that needs a numerical runtime result can run natively. It has no closed
  result certificate, so both modes give `E_VERIFY`. A program beyond a limit of the LLVM preview is an error (`E_LIMIT`) before any
  proof starts.
- Both modes read the versioned Fast coverage ledger
  `config/fast-coverage.json`, which is compiled into `vastitas`. Version 1
  names the pinned Lean 4.35.0 and `nanoda_bin` 0.4.19, the SHA-256 of the
  `nanoda_bin` configuration and of the standard axioms `propext`,
  `Classical.choice` and `Quot.sound`, the record forms of a Lean export that
  the checks admit, and the certificate of each kind of LLVM module. A proof
  export with another record form, an axiom other than the three standard
  ones, even an unused one, or a standard axiom with another statement is an
  error (`E_VERIFY`). So is an LLVM module whose kind the ledger does not
  name, before any proof starts.
- The words `resource` and `indexed`, in code, names or comments alike, make
  the decoder scan a source file for exact declarations and realizations. For
  a source file that contains either word, the proof runs that scan in the
  Lean kernel, in segments. The source files of a program that contain either
  word may have at most 24,576 bytes in all, those of its dependencies
  included, and the standard library's take about 11 KiB of that. More is an
  error (`E_VERIFY`) before any proof starts. A segment may span at most 8,192
  bytes, counting the names of the module path at its start. One step of the
  scan cannot be split: it reads one token with the comments and whitespace
  before it, and a string or a `resource` function is one step. So 8,192
  bytes of consecutive comment lines, or a longer string or `resource`
  function, is an error (`E_VERIFY`) before any proof module is checked
  ([#1062](https://github.com/MGYamada/Vastitas/issues/1062)). The text of a
  manifest may contain either word without a scan.
- The proof decodes groups of functions once and uses those results when
  assembling the module. The proof of the LLVM text compares consecutive
  functions of at most 16,384 bytes together in one proof module, and
  consecutive tables likewise. A longer function or table has a module of its
  own. Each mode
  still replays the whole sealed export in a single process
  ([#1061](https://github.com/MGYamada/Vastitas/issues/1061)).
- The [capacity tests](../development/validation.md) cover flat programs
  with 520 and 780 one-line functions (19,572 and 29,472 source bytes),
  22 functions with 48 consecutive additions each (20,448 bytes), and one
  function with 256 additions. A separate `main` calls all the functions
  directly or transitively so the proof covers the whole module. The
  780-function case runs 390 calls on success. The other 390 belong to
  the error path. The reference target on a 24 GiB Apple silicon Mac is
  120 seconds and 6 GiB per worker in both modes. These measurements depend
  on program shape. A different mix of expressions and calls can reach a
  limit sooner
  ([#1068](https://github.com/MGYamada/Vastitas/issues/1068),
  [#1069](https://github.com/MGYamada/Vastitas/issues/1069)).
- A failure in either mode is an error (`E_VERIFY`). The command never retries
  in the other mode.
- The proof axioms must be among `propext`, `Classical.choice` and
  `Quot.sound`. The export must contain the standard Lean environment of
  those axioms, byte for byte.

A mode needs three things that `check` alone does not:

- the pinned Lean 4.35.0 toolchain under `ELAN_HOME` (default `~/.elan`),
  with `lean` and `leanexport`, and `leanchecker` for `official` or
  `nanoda_bin` for `fast`. The command checks
  that `lean --version` names the pinned release and commit;
  [`audit-lean`](#audit-lean) also checks the platform;
- the built proof oracle, the directory `lean/` next to the sources of the
  compiler or the directory in `VASTITAS_ORACLE_ROOT`. Build it with
  `lake -d lean build VastitasOracle.Capture`. It must be compiled from the
  same sources as this version, so build it again after each update;
- the kernel library `lean-kernel/` beside the oracle, whose definitions the
  proof is about. The same command builds it. Its sources must be those of the
  compiler's own [kernel](#the-kernel-and-its-build-identity).

The release archives, the standalone source archive and the v0.1.0 crate omit
the oracle and its library. With one of them, build the oracle in a full
checkout of the same version, and set `VASTITAS_ORACLE_ROOT` to the directory
`lean/` of that checkout. The checkout needs no kernel executable. When the
oracle or its library is missing or belongs to another version, the error names
it and the command starts no proof. Only the first process, which recovers the
program, can tell from which sources the oracle was compiled.

The user also needs a writable account home, which holds the
[lock](#concurrent-builds) of the proof workers.
The `fast` replay runs with a stack limit of 48 MiB, so the hard limit
(`ulimit -H -s`) must be at least that.

The proof runs in a private [temporary directory](#temporary-files). Every
step is a separate Lean process, and one user runs one such process at a time.
One process recovers the program and traces up to 1,024 package manifests
of up to 1 MiB in all. Each further process traces as many, or a single
larger manifest. One process elaborates up to four consecutive generated
proof modules, each of bounded size. Each process may run for 120 seconds of wall
time, the Official replay by `leanchecker` for 240 seconds
([#1073](https://github.com/MGYamada/Vastitas/issues/1073)), and each Lean elaboration may use 6144 MiB of memory. A proof export beyond 1 GiB is
an error (`E_VERIFY`). A small program needs about 160 MB of temporary files
and about 40 seconds. A finite program with the standard library, such as the
S3 opposite program, needs about 320 MB and about two minutes. A storage
program of 9 KB, such as the real rank-three packing, needs about 200 MB and
about two minutes on a 16 GiB Apple-silicon Mac.

On success, `check` writes the receipt as one JSON object, and `build` writes
it before its line `built OUTPUT`. It names the mode, the checker
(`verifier`), `official_kernel_checked` and `public_source_program_checked`,
and gives the SHA-256 of the LLVM bytes, of the revision and of the sealed
certificate. It also gives the number of exported declarations, the version
and SHA-256 of the Fast coverage ledger (`fast_coverage`), and the time and
peak memory of each Lean process. A repeated command proves the program
again: it reuses no earlier result.

## Inputs

`check` and `build` read the entry file and the libraries of the command, or
the manifests and the source files of the packages.
[Flat mode](../language/programs.md#flat-mode),
[Manifests](../packages.md#manifests) and
[Module declarations](../language/modules.md#module-declarations) give the
rules on these files, and [Source text](../language/lexical-structure.md#source-text)
those on their text.

Rules:

- An input must be a regular file. A directory, a FIFO or a device is an
  error (`E_INPUT`). The compiler rejects such a file without reading it, so
  a FIFO does not block the command.
- The sizes and the number of the inputs have limits, which
  [Appendix D](../appendix/limits.md#inputs) gives (`E_LIMIT`). The compiler
  checks them while it reads, before it parses a file.
- The compiler reads its inputs before it starts the kernel. A file that
  changes later does not change the result of the command.

## The output of `build`

`build` writes one file, the executable `OUTPUT`. An executable exits with
the exit status of its
[entry point](../language/programs.md#the-entry-point).

A `StdIO<Int>` entry can use the
[output macros](../language/macros-and-io.md#output-macros).
`println!("{}", x)` writes a line to standard output. `show!(x)` writes
`x = value` to standard error and yields the value. Both require stream
parameters. A failed write propagates through `Result`. A failed final
flush changes a successful exit to status 1 and preserves a nonzero
status.

For [indexed callbacks](../language/programs.md#indexed-callbacks),
`write_line_or_exit` and `show_or_exit` accept scalar values, including
the results of finite category composition and Kleisli calls.
Each such output statement adds one control-flow block. The
[LLVM build limits](../language/limits.md#limits-of-llvm-builds) include
20,482 blocks per function and 4096 bits per executed integer. A program
outside these limits can still pass source checking. For an integer beyond
the limit, the diagnostic points to the operation that computes it, gives its
length in bits and lists the calls that led there.

Rules:

- `OUTPUT` must name a file. A path whose last component is empty, `.` or
  `..` is an error (`E_OUTPUT`), as in `dir/` and `dir/..`. A name that ends
  in a dot, such as `prog.`, names a file.
- The directory of `OUTPUT` must exist (`E_OUTPUT`). The compiler creates no
  directory.
- An existing `OUTPUT` must be a regular file or a symbolic link to one.
  A directory, a FIFO or a device is an error (`E_OUTPUT`), and the compiler
  leaves it as it is.
- `OUTPUT` must not be an input of the command: the entry file, a library, a
  manifest or a source file of a package. The rule holds for another name of
  such a file too, such as a symbolic link or a hard link to it. Otherwise it
  is an error (`E_OUTPUT`).
- The compiler checks the first three rules before it reads an input. It
  compares each input with `OUTPUT` when it reads the input, before it
  parses that input, and all inputs once more before it writes `OUTPUT`.
- Before it reads an input, the compiler also tests that the directory of
  `OUTPUT` accepts a file (`E_OUTPUT`). Where `OUTPUT` is a symbolic link,
  the directory is that of the file that the link names.
- A `build` that fails leaves an existing `OUTPUT` as it was. A `build` that
  succeeds replaces it in one step: no reader sees a file that is partly
  written.
- Where `OUTPUT` is a symbolic link to a regular file, `build` replaces that
  file and keeps the link. The rule on inputs then holds for the file that
  the link names.
- The file has the permissions of the executable that the native build
  produces, whatever the permissions of the file that it replaces.

> **Implementation note.** The compiler copies the executable to a
> [staging file](../appendix/glossary.md#staging-file) next to its final
> place and renames that file onto `OUTPUT`. The staging file has the name
> `.vastitas-PID-N.tmp`, where `PID` is the process number of the compiler
> and `N` a number that the compiler counts up. The compiler removes the
> staging file when the command fails. A symbolic link that changes during
> the build is an error (`E_OUTPUT`).

## Exit status

[Exit status](../language/diagnostics.md#exit-status) gives the statuses of
`check` and `build`. `audit-lean` has the same three: 0 when the audit
completes, 1 when it fails, and 128 plus the number of the signal when a
signal interrupts it.

## Environment

| Variable | Commands | Meaning |
| --- | --- | --- |
| `VASTITAS_KERNEL_ROOT` | `check`, `build` | The [kernel root](#the-kernel-and-its-build-identity) |
| `VASTITAS_KERNEL` | `check`, `build` | The kernel executable. The variable serves work on the compiler |
| `VASTITAS_BUNDLED_OPENBLAS` | `build` | The installed launcher sets this default prefix for a checked GEMM. An explicit `--openblas-prefix` takes precedence |
| `VASTITAS_BUNDLED_OPENBLAS_SHA256` | `build` | The launcher supplies the SHA-256 digests of `include/cblas.h`, `include/openblas_config.h` and `lib/libopenblas.a` as JSON. The compiler checks them when the selected prefix is the bundled installation |
| `PATH` | `build` | Where `build` finds the host linker and Lean tools for boxed values |
| `TMPDIR` | `build`, `check --mode`, `audit-lean` | The directory in which the command makes its [temporary directory](#temporary-files) |
| `ELAN_HOME`, `HOME` | `check --mode`, `build --mode`, `audit-lean` | Where the command finds the pinned Lean toolchain |
| `VASTITAS_ORACLE_ROOT` | `check --mode`, `build --mode` | The built proof oracle of the [verification modes](#verification-modes) |

Use `--native-cc` to select the host tool for a build.
[Native builds](#what-check-and-build-start) describes runtime selection.

## The kernel and its build identity

The **kernel root** is the directory of the kernel package. It holds the
sources of the [kernel](../appendix/glossary.md#kernel) and its built
executable. Its `native` and `numerical` directories hold the storage and
numerical interfaces and their tests. The compiler generates both
[runtime components](../internals/driver.md#the-generated-runtime) from Lean.
[What `check` and `build` start](#what-check-and-build-start) says which
programs need them, and [Installation](installation.md) shows how to build
the kernel.

Rules:

- `VASTITAS_KERNEL_ROOT` names the kernel root. Without the variable, the
  kernel root is the directory `lean-kernel` of the sources from which the
  compiler was built. In a checkout, that is the `lean-kernel` of the
  checkout.
- The kernel executable is the file `.lake/build/bin/vastitas-kernel` in the
  kernel root, unless `VASTITAS_KERNEL` names another file.
- With an explicit `VASTITAS_KERNEL`, `check` and `build` use the executable
  alone and resolve no kernel root. The [verification
  modes](#verification-modes) read the kernel library beside the proof oracle.
- A required kernel root that does not exist, a kernel executable that is not built
  and a kernel that does not start are errors (`E_BACKEND`). So are an answer
  that neither accepts nor rejects the program, and a kernel that fails after
  it accepts the program. The diagnostic for a kernel that is not built gives
  the `lake` command that builds it.
- The v0.1.0 compiler installed by `cargo install` has no built kernel of its own.
  Set `VASTITAS_KERNEL_ROOT` to the kernel root of the unpacked crate, as
  [Install the release crate](installation.md#install-the-release-crate) shows.

The **build identity** of a kernel executable names what it was built from: a
digest of its Lean sources and of the file of
[limits](../appendix/limits.md#sources-of-the-values), and the version of
Lean.

Rules:

- Every answer of the kernel states its build identity. `check` and `build`
  accept an answer only from a kernel whose build identity is the one that
  the compiler expects. Another kernel is an error (`E_BACKEND`), even when
  it accepts the program. The diagnostic says `incompatible kernel` and gives
  both identities. For a kernel that states no build identity, it says so
  and gives none.
- When a kernel of another build identity rejects a program, the compiler
  shows its diagnostics and adds a note. The note says that they may come
  from a stale or foreign kernel.
- Build the kernel again after a change of the compiler or of its sources:
  `lake -d ROOT build vastitas-kernel`, where `ROOT` is the kernel root.
- An answer that the compiler cannot read is an error (`E_PROTOCOL`). So are
  a kernel that writes no answer, a rejection without a diagnostic, and an
  answer of another version of the wire protocol that does not reject the
  program. When a kernel rejects a program with an answer of another version,
  the compiler shows its diagnostics and adds a note.

> **Implementation note.** The digest is a 64-bit FNV-1a hash of `Main.lean`,
> of the kernel modules that it imports and of `compiler-limits.json`. The
> compiler computes the expected identity from its own copy of these files
> when it is built. The digest detects a stale or mixed tree. It is not a
> cryptographic hash and does not authenticate a kernel.

## What `check` and `build` start

Both commands start the compiled Lean kernel. Ordinary `check` ends with
the language checks. For `build` the kernel also validates the LLVM module
for the host. Optional proof replay precedes object generation.
The driver passes the exact checked bytes to libLLVM, then links the object
with the runtime inputs selected by the module. Boxed integer programs use
`leanc` with the Lean runtime. No build generates a Lean project.

## Checks on the kernel root

The driver checks the [kernel identity](#the-kernel-and-its-build-identity)
on the response. The executable record identifies the object, link settings
and private inputs. Runtime selection comes from the checked module kind.

## Temporary files

The compiler creates its private directories under `TMPDIR` when it names
a nonempty path. With an empty or absent `TMPDIR`, macOS supplies the
user's temporary directory. If that lookup fails, or on Linux with no
nonempty `TMPDIR`, the compiler uses `/tmp`. The same rule applies to
the working directory of `audit-lean`. The command removes that directory
and its contents when the checker finishes.

The driver creates a private directory for the LLVM file, object, runtime
inputs and executable. It compares every byte of the LLVM file with the
checked assembly before generating the object. It removes the directory on
normal exit and on handled errors. Installation uses a separate staging
file beside the requested destination.

## Signals

On macOS and Linux, the signals `SIGINT`, `SIGTERM`, `SIGHUP` and `SIGQUIT`
interrupt a command.

Rules:

- A command that fails after a signal arrived exits with status 128 plus
  the number of the signal: 130 for `SIGINT`, 143 for `SIGTERM`, 129 for
  `SIGHUP` and 131 for `SIGQUIT`.
- An interrupted `check` or `build` reports `E_INTERRUPTED`. A command that
  finds another error before it notices the signal reports that error, with
  the exit status of the signal.
- The compiler passes the signal to the programs that it started and waits
  for them to end. It ends a program that does not end within a second.
  The proof processes of a verification mode are the exception: the compiler ends
  them at once, because their files are temporary.
- The compiler removes its temporary directory and its staging file. An
  existing `OUTPUT` stays as it was.
- `SIGKILL` and a crash of the machine leave no time for this. A temporary
  directory or a staging file can then remain.
- Suspending the command from the terminal, with Ctrl-Z, suspends the
  compiler only. The programs that it started can continue.

> **Implementation note.** Each program that the compiler starts runs in a
> process group of its own, and the compiler signals that group. Once the
> program has ended and its group is empty, the compiler does not signal the
> number of the group again, because another group can have it by then.
> If the compiler detects a descendant still running in the group after a
> quarter of a second, it ends the descendant and reports an error. On Linux
> without `/proc`, the compiler still signals the group. Once the program
> exits and all pipes close, the missing listing alone leaves the status
> and output intact. The compiler then waits out both grace periods, because
> it cannot see whether a descendant remains. Each program that it starts
> takes about 1.25 seconds longer, and one `build` starts several. Mount
> `/proc` to avoid the delay.

## Concurrent builds

Each invocation stages the inputs it needs in a separate directory. Native
builds share no generated Lake project. When two successful builds name the
same output, the last rename determines which complete executable remains.

The [verification modes](#verification-modes) run one proof worker per user
at a time. They share a [lock](../internals/driver.md#locks) with the proof
scripts in `.vastitas/proof-slot.lock` under the account home directory.
The compiler creates `.vastitas` with mode 0700. Changing `HOME` or `TMPDIR`
does not move the lock. The modes and the proof scripts therefore need an
account home in which the user can create this private directory. With a
read-only home, as in some CI sandboxes, they start no proof worker and
report the path of the lock and the error of the file system. A user without an
account entry, as under `docker run --user 54321`, has no account home either.
The error then names the user ID. `check` and
`build` without `--mode` do not use the lock.

## Output of the tools

The compiler bounds what it keeps of the output of the programs that it
starts. A mebibyte, MiB, is 1,048,576 bytes, and a kibibyte, KiB, is 1024
bytes.

| Output | Bound | Beyond it |
| --- | --- | --- |
| The answer of the kernel | 256 MiB | An error (`E_BACKEND`) |
| The answer of `lean --version` and of `lean --print-prefix` | 64 KiB | An error (`E_BUILD`) |
| Standard error of each program, and the output of `lake` | The last 1 MiB | The compiler shows the last 1 MiB after a line that gives the number of bytes that it left out |
| The answers of the toolchain to `audit-lean`: the version of `lean`, the help text of `nanoda_bin` and the report of a success | 64 KiB | An error (`E_LEAN_AUDIT`) |
| The report of the checker of `audit-lean` for a failure | 2000 characters | The compiler shows the first 2000 characters |

The compiler writes the output of `lake` after `E_BUILD` as `lake` gives it.
[Names and text in diagnostics](../language/diagnostics.md#names-and-text-in-diagnostics)
says how the compiler writes paths and names.

## Numerical builds

A checked NativeFast GEMM needs OpenBLAS. See [LLVM preview](#llvm-preview)
for the accepted module forms.

The library is OpenBLAS 0.3.34, built as a static library without threads,
with locking and with 32-bit integers in its interface: the sequential,
locked LP64 build. Build it
once into an empty directory, the prefix, with Python 3.12 or later, Make and
the C compiler of the machine:

```sh
python3 scripts/build_openblas.py --prefix "$PWD/target/openblas-0.3.34" --jobs 4
```

The script downloads the release of OpenBLAS 0.3.34 and compares its SHA-256
with the pinned value. It builds the library, checks the profile of the
library that it installed and then writes a record of the build into the
prefix. Its options:

| Option | Meaning |
| --- | --- |
| `--prefix PREFIX` | The directory of the installation. The script refuses a directory that is not empty |
| `--jobs N` | The number of parallel jobs of Make. Without the option, 2 |
| `--archive PATH` | A release archive that is already downloaded. The script checks its SHA-256 too |
| `--target HASWELL` or `--target ARMV8` | The processor profile of the library. Without the option, the script takes the profile of the machine |

Pass `--openblas-prefix PREFIX` to `build` for the supported GEMM operation.
The driver copies the two provider headers and `lib/libopenblas.a` into
its private directory. A missing input fails the build. Use `--native-cc cc`
to select the host tool explicitly. Ordinary `check` needs no OpenBLAS.

The crates of the releases `0.1.0-beta` and `0.1.0` hold the script, and the
[README](https://github.com/MGYamada/Vastitas/blob/main/README.md#install-the-release)
shows how to run it from the unpacked crate. The crate of `0.1.0-alpha` does
not hold the script, and the script at the tag `v0.1.0-alpha` does not check
the installed profile.
[Native GEMM adapter](../internals/numerical-backend.md#native-gemm-adapter)
describes the build profile and the checks of the adapter.

## `audit-lean`

`vastitas audit-lean LEAN4EXPORT.ndjson` rechecks the proof terms of a Lean
export with `nanoda_bin`, a checker that is independent of the Lean kernel.
The command serves the review of the proofs of this repository. It checks no
Vastitas program, and its result is no acceptance of one.

```sh
target/lake/release/vastitas audit-lean path/to/lean4export.ndjson
```

The export is a file in the format of `lean4export`. The checker is the
`nanoda_bin` 0.4.19 that the official Lean 4.35.0 toolchain holds. Install
that toolchain with elan:

```sh
elan toolchain install leanprover/lean4:v4.35.0
```

Rules:

- The command takes one argument, the export. Another number of arguments is
  an error (`E_USAGE`), and so is a path of the export that is not valid
  UTF-8.
- The command finds the toolchain in the directory of elan, which `ELAN_HOME`
  names and which is `.elan` in the home directory without the variable. It
  never uses a `nanoda_bin` or a `lean` from `PATH`.
- Before it checks, the command requires that `lean --version` of the
  toolchain reports the official 4.35.0 release for the platform, with the
  commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. It requires that
  `nanoda_bin` of the toolchain reports version 0.4.19. A missing toolchain,
  a missing checker or another version is an error
  (`E_LEAN_AUDIT_CHECKER`). The command downloads nothing and has no other
  checker.
- The command gives the checker a configuration from the
  [policy file](https://github.com/MGYamada/Vastitas/blob/main/config/nanoda-internal-audit.json)
  of the repository. The policy permits the axiom names `propext`,
  `Classical.choice` and `Quot.sound`. Any other axiom name in the export
  makes the checker fail, including `sorryAx` and `Lean.trustCompiler`. A
  policy that the command cannot use is an error (`E_LEAN_AUDIT_POLICY`).
- An export that the command cannot read, that the checker rejects or that
  holds no declaration is an error (`E_LEAN_AUDIT`). So is a checker that
  crashes or that writes to standard error. The diagnostic shows the exit
  status of the checker and the first 2000 characters of its report, with
  control characters written as escapes.
- The checker runs as a separate program. A signal stops it, and the command
  then reports `E_LEAN_AUDIT` and exits with 128 plus the number of the
  signal.

A completed audit states the limits of its result on standard output. The
result holds for the environment of the export only. The checker admits the
three axioms by their names: it does not compare their statements with the
axioms of Lean, so an assumption with one of these names passes. `nanoda_bin`
is not the Lean kernel. The Lean kernel remains the authority for the proofs
of the repository, for the build of the kernel and for every claim of this
book. The command does not elaborate Lean sources, finds no proof and
authorizes no `.vast` source.
[Verification boundaries](../verification.md#independent-internal-lean-export-audit)
states the boundary of this audit, and
[issue #282](https://github.com/MGYamada/Vastitas/issues/282) records its
purpose.
