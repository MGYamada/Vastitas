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
vastitas check INPUT.vast [--lib LIBRARY.vast]...
vastitas build INPUT.vast [--lib LIBRARY.vast]... -o OUTPUT
vastitas check --manifest-path Vastitas.toml
vastitas build --manifest-path Vastitas.toml -o OUTPUT [--openblas-prefix PREFIX] [--native-cc COMPILER]
vastitas check --manifest-path Vastitas.toml --llvm-preview --target-triple TRIPLE --data-layout LAYOUT
vastitas check --manifest-path Vastitas.toml --llvm-proof-input --target-triple TRIPLE --data-layout LAYOUT
vastitas check --manifest-path Vastitas.toml --mode=fast|official --target-triple TRIPLE --data-layout LAYOUT
vastitas build --manifest-path Vastitas.toml --llvm-preview -o OUTPUT [--native-cc COMPILER] [--mode=fast|official]
vastitas audit-lean LEAN4EXPORT.ndjson
vastitas --help
vastitas --version
```

## Commands

| Command | What it does | What it writes on success |
| --- | --- | --- |
| `check` | Checks a program. The program need not have an entry point | The line `checked INPUT`, the JSON receipt with `--print-function-revision`, the complete LLVM assembly with `--llvm-preview`, proof input JSON with `--llvm-proof-input`, or the [verification receipt](#verification-modes) with `--mode`, on standard output |
| `build` | Checks a program in the same way and then builds an executable from its entry point | The file `OUTPUT`, and the line `built OUTPUT` on standard output |
| `audit-lean` | Rechecks an exported Lean proof with a second checker. It checks no program. [`audit-lean`](#audit-lean) describes it | A report of four lines on standard output |
| `--help`, `-h` | Prints the usage. `vastitas` without arguments does the same, and so do `check`, `build` and `audit-lean` with `--help` or `-h` as their only argument | The usage on standard output |
| `--version` | Prints the version of the compiler and the one version of the [wire protocol](../appendix/glossary.md#wire-protocol) that it speaks, its [schema epoch](../appendix/glossary.md#schema-epoch) | One line, such as `vastitas 0.1.0 (wire protocol 10)` |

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
| `--manifest-path Vastitas.toml` | `check`, `build` | The root manifest of [manifest mode](../language/programs.md#manifest-mode) |
| `-o OUTPUT` | `build` | The file of the executable. `build` requires it |
| `--openblas-prefix PREFIX` | `build` | The directory of the OpenBLAS library for a [numerical build](#numerical-builds) |
| `--print-function-revision` | `check` | Print the independently checked function revision as one JSON object on standard output |
| `--expect-function-revision FILE` | `check`, `build` | Require the current kernel to reconstruct the revision in this file |
| `--llvm-preview` | `check`, `build` | Select the finite LLVM backend described below |
| `--llvm-proof-input` | `check` | Write the LLVM report and full function revision for one emission as JSON |
| `--mode=fast`, `--mode=official` | `check`, `build --llvm-preview` | Prove the LLVM module of the program and replay the proof with the checker of the mode. [Verification modes](#verification-modes) describes them. `--mode fast` and `--mode official` are the same options |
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
  second entry file is an error (`E_USAGE`), and so is `--lib` with a
  manifest.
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

## LLVM preview

A native preview executable carries a JSON build record. On Linux x86-64,
the LLVM SDK can extract the record into a file.

```sh
llvm-objcopy --dump-section .vastitas.build=build.json ./program ./program-copy
```

On macOS arm64, use `__TEXT,__vastitas` for the section name.
The `llvm.ir` field holds every byte of the checked assembly. The record also
gives the native target, code generation settings and the ordered linker
arguments for the program. It identifies private inputs by SHA-256.
Boxed integer programs include the Lean runtime archive, and numerical
programs include the OpenBLAS headers and archive. The record describes
the build under the host linker and system library assumptions.
[Native generation](../spec/compiler-ir.md#compiler-ir.backend)

With `--llvm-preview`, a library
can export one unary finite table lookup, optionally followed by one static
forwarding function. It can also export one binary finite lookup, including
the composition of two arrows of a selected category. Both arguments keep
their nominal fibers during checking. The foreign function `vq_lookup2`
accepts two unsigned 32-bit ordinals and returns the output ordinal, or
`UINT32_MAX` if either argument is out of range. An executable can define a single `main` returning an
`Int` literal or a closed expression over `Nat` and `Int`. The checker can
fold exact addition, subtraction, multiplication, division, signed negation,
local bindings and explicit `int` conversion. It checks the selected
operator and operand types against the compilation revision. Constant folding
has a size bound on intermediate integers. The entry uses the residue modulo
256 for the process exit status.

A library may also export one straight-line function over `Nat` and `Int`.
For example, `pub fn difference(a: Nat, b: Nat) -> Nat { a - b }`
generates a call to the saturating subtraction routine. The exported symbol
is `vq_exact`. Pass integers and pairs as borrowed Lean objects. A returned
object carries one owned reference. For a Boolean parameter or result, the
foreign ABI uses a C `uint32_t` with value 0 or 1. A straight-line export
can forward a Boolean parameter. All six comparisons on
two `Nat` or two `Int` values call the runtime on the complete integers.
The signature comment gives the argument and result kinds.
The checker ties every arithmetic site to its selected method, reconstructs
the SSA operands from the printed module and checks the retain/release calls.
This library form supports expressions, local bindings and explicit `int`
conversion. It requires an initialized Lean runtime and the boxed integer shim
when a foreign caller links the resulting module.

A straight-line integer executable can call other checked functions with
`Nat` and `Int` arguments. Its LLVM module keeps each direct call, borrows
the callee's arguments, and returns one owned object per call. The hosted
`main` initializes the pinned Lean runtime and consumes the returned `Int`
to obtain the exit status. The preview checks the closed entry at Core, both
MidIR phases and the parsed module. It also validates each function against
its Core body, with each call matched to its callee. Its evaluation budget
allows up to 4,096 bits per intermediate and 32,768 units across calls,
parameters and operations.
A source build of this form needs the pinned Lean toolchain to link the shim.

Another executable form calls a selected method of one assembled Boolean
family on a Boolean literal. Its `main` branches on the result and returns
an integer literal on each path. Each method returns its argument or a
Boolean literal. The checker retains the other specializations and checks
the selected contribution against the current revision.

A closed executable can also call functions on finite tags and Booleans
across packages. It can look up tables with zero to six ordered inputs, compare
tags, combine Boolean values with `!`, `&&` and `||`, take branches and return
an integer exit status. The compiler folds `==` and `!=` between two integer
literals of the same type using their full values. For example, `0 == 256`
is false even though both integers give exit status zero.
A nullary table has one row. For two or more inputs,
each coordinate must be in range before the helper computes a row-major index. For example, the closure Monad
program calls all four functions in the optional `monad::kleisli` module.
The checker retains every concrete root function, all callees and all emitted
specializations of a retained family. The linker also keeps an otherwise unused
family explicitly sealed with `assemble` and its applied implementations,
including methods written in a dependency.
Repeated calls each count toward the entry's table lookup work limit.
Unsupported root bodies, missing
concrete root functions and observable operations outside this profile
produce `E_UNSUPPORTED`.
[Source fixtures and retained LLVM assembly](https://github.com/MGYamada/Vastitas/tree/main/llvm/docs)

`check --llvm-preview` checks the source and prints the complete canonical
LLVM assembly for the supplied header. This command works with the default
compiler build. It ends after the compiled Lean checker has recovered the
modeled module from those bytes. A saved function revision can be required
with `--expect-function-revision`. The revision and the assembly each occupy
standard output, so `--print-function-revision` and `--llvm-preview` cannot
be combined.

`check --llvm-proof-input` takes the same target arguments and writes one JSON
object. Its `llvm.ir` string contains the complete assembly and its `revision`
object includes the original protocol-10 input and the checked function
selections from that emission. The stage verifier reconstructs both from the
input before checking its certificate. This output form is exclusive with
`--llvm-preview`, `--print-function-revision` and `--expect-function-revision`.
The compiled checker reports `official_kernel_checked: false` in this output.

`build --llvm-preview` requires the Cargo feature `llvm-native`. When
compiling the driver, set `LLVM_SYS_231_PREFIX` to the installation of LLVM
23.1.4. The driver obtains the host triple and data layout from libLLVM,
checks the program, compares the complete assembly read back from its private
directory with the checked output, and passes that buffer to libLLVM to
produce an object. For a boxed integer program, the pinned `leanc` links the
object with the embedded integer shim and the Lean runtime. Other supported
entries link with the host `cc`. Both accept `--native-cc` and install the
executable under the ordinary [output rules](#the-output-of-build).
A fixed-layout NativeFast GEMM uses `--openblas-prefix PREFIX`. The driver
reads the two provider headers and the static OpenBLAS archive from that prefix,
compiles the fixed numerical adapter, and links it with the checked object.
Other LLVM entries reject the prefix. The host determines the build target.

## Verification modes

`check --mode=fast` and `check --mode=official` prove that the LLVM module of
a program is the module of its checked model. Then they replay that proof
with an independent checker. Both modes take `--target-triple` and
`--data-layout`. Neither combines with `--llvm-preview`, `--llvm-proof-input`,
`--print-function-revision` or `--expect-function-revision`. The modes are
opt-in: without `--mode`, `check` and `build` prove nothing beyond their
ordinary checks.

`build --llvm-preview --mode=fast` and `build --llvm-preview --mode=official`
prove the LLVM module that the build links, for the target of the host, in
the same way. The build links and installs `OUTPUT` only after the replay
succeeds. A failure leaves an existing `OUTPUT` as it was. `build --mode`
requires `--llvm-preview` and does not combine with
`--expect-function-revision`. Like every LLVM build, it needs a compiler built
with the `llvm-native` feature.

The two modes prove the same obligations. They cover the protocol input, the
function revision, the typed instruction graph, the integer result and every
byte of the LLVM module. For a finite program, the Lean kernel checks the
complete module, runs its entry to the exit status of the integer result and
prints every byte. The receipt then names the endpoint `finite execution
model and complete LLVM bytes`. For a storage program, the Lean kernel checks
the graph of its storage calls and prints every byte of the module from that
graph; the receipt names the endpoint `checked storage call schedule and
complete LLVM bytes`. For an entry that returns one constant exit status,
and for an assembled Bool method that selects the status, the Lean kernel
compares the status with the integer result and prints every byte of the
module. The receipt names the endpoint `exit-status entry model and complete
LLVM bytes`. A library without `main` has no integer result, and its receipt
gives `integer_result` as `null`. For a library of one boxed integer function,
the Lean kernel compares the printed lines of the module with the lines of its
bytes, and the receipt names the endpoint `boxed execution model and complete
LLVM bytes`. For a library of one unary table lookup, or of a static call
that forwards to one, and for a library of one binary table lookup, the Lean
kernel prints every byte of the table module. The receipt names the endpoint
`unary table lookup model and complete LLVM bytes` or `binary table lookup
model and complete LLVM bytes`. The proof also covers the source files and manifests,
which the command reads again from disk: the public decoder of the wire
program accepts them, and a Lean proof checks every step of the manifest
reader. The command follows the dependency paths of the manifests from the
root manifest and requires each file it reaches to match the text that the
request gives under the file's [label](../appendix/glossary.md#package-label).
A package therefore gives the same certificate in any directory. The modes
differ only in the checker that replays the sealed export of the proof:

| Mode | Checker | `official_kernel_checked` |
| --- | --- | --- |
| `fast` | `nanoda_bin` 0.4.19 of the pinned Lean 4.35.0 toolchain | `false` |
| `official` | `leanchecker --from-export` of the pinned Lean 4.35.0 toolchain, the official Lean kernel | `true` |

Rules:

- A mode certifies a program whose LLVM module is a boxed integer program, a
  boxed control-flow program, a finite program, a storage program, a constant
  exit-status entry or an assembled Bool method, and a library without `main`.
  That is every LLVM module of the preview. An assembled Bool module may have
  at most 8,192 bytes. A library module may have at most 16,384 bytes: on a
  16 GiB Apple-silicon Mac, the lines of a 15 KB boxed library took the kernel
  9 seconds and 3.3 GB, and a binary table of 14.5 KB took 9 seconds and
  2.2 GB ([#1077](https://github.com/MGYamada/Vastitas/issues/1077)). A finite program computes with finite carriers and tables, and its
  module may have at most 8,192 bytes
  ([#1050](https://github.com/MGYamada/Vastitas/issues/1050)). A storage
  program allocates, borrows and fills storage, and calls numerical and
  tensor operations on it. Its module may have at most 10,240 bytes
  ([#1071](https://github.com/MGYamada/Vastitas/issues/1071)), and the
  proof covers no realization statement or exact declaration in its source
  yet. A longer finite, storage, assembled Bool or library module is an
  error (`E_VERIFY`) before any proof starts. A program outside the LLVM
  preview is an error (`E_UNSUPPORTED`) before any proof starts.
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
- The proof checks a program in pieces of bounded size, function by
  function ([#1061](https://github.com/MGYamada/Vastitas/issues/1061)).
  One function is one piece, and the checker of each mode replays the whole
  proof in one process. So the code that fits the limits below has a size,
  which is measured, not proved. On a 16 GiB Apple-silicon Mac, both modes
  proved 650 one-line functions, 25 KB of code. They also proved one function
  of 128 `let` bindings of one addition each. Eleven functions of 48 such
  bindings, 10 KB of code, took `leanchecker` 86 seconds. Twice as many
  took `leanchecker` more than 120 seconds, and one function of 192 bindings
  exceeds a limit in either mode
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
  `nanoda_bin` for `fast`. The command checks their identity as
  [`audit-lean`](#audit-lean) does;
- the built proof oracle, the directory `lean/` next to the sources of the
  compiler or the directory in `VASTITAS_ORACLE_ROOT`. Build it with
  `lake -d lean build VastitasOracle.BoxedCertificate VastitasOracle.FlowCertificate VastitasOracle.FiniteCertificate VastitasOracle.StorageCertificate VastitasOracle.EntryCertificate VastitasOracle.DispatchCertificate VastitasOracle.LibraryCertificate VastitasOracle.ForwardCertificate VastitasOracle.LookupCertificate VastitasOracle.BinaryCertificate VastitasOracle.CertificatePublicSource VastitasOracle.ManifestCursor`.
  The package on crates.io does not contain it;
- the built [kernel root](#the-kernel-and-its-build-identity), whose library
  the proof imports.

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
[entry point](../language/programs.md#the-entry-point). It writes nothing to
standard output, and only the lines of
[`show!`](../language/programs.md#showing-values-with-show) to standard
error, as those sections say.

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
| `PATH` | `build` | Where `build` finds `lean`, `lake` and, for a runtime, `cc` |
| `TMPDIR` | `build`, `check --mode`, `audit-lean` | The directory in which the command makes its [temporary directory](#temporary-files) |
| `ELAN_HOME`, `HOME` | `check --mode`, `build --mode`, `audit-lean` | Where the command finds the pinned Lean toolchain |
| `VASTITAS_ORACLE_ROOT` | `check --mode`, `build --mode` | The built proof oracle of the [verification modes](#verification-modes) |

The default `build` starts `lean` and `lake` with the environment of the command. A
variable that selects another Lean toolchain, such as `ELAN_TOOLCHAIN`,
therefore changes which `lean` they find, and `build` rejects a `lean` of
another version, as [What `check` and `build` start](#what-check-and-build-start)
says. `--native-cc` sets `LEAN_CC` for `lake`. The compiler reads no
configuration file.

## The kernel and its build identity

The **kernel root** is the directory of the kernel package. It holds the
sources of the [kernel](../appendix/glossary.md#kernel) and its built
executable. It also holds two packages that an executable can need: the
**storage runtime**, in the directory `native`, and the **numerical
runtime**, in the directory `numerical`.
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
- `check` with `VASTITAS_KERNEL` needs no kernel root. `build` needs one in
  every case.
- A kernel root that does not exist, a kernel executable that is not built
  and a kernel that does not start are errors (`E_BACKEND`). So are an answer
  that neither accepts nor rejects the program, and a kernel that fails after
  it accepts the program. The diagnostic for a kernel that is not built gives
  the `lake` command that builds it.
- A compiler that `cargo install` installed has no built kernel of its own.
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

`check` starts one program, the kernel executable. The default `build` starts the kernel
executable and then the Lean toolchain, which compiles the program that the
kernel generates.

| Command | Programs that it starts | Where it finds them |
| --- | --- | --- |
| `check` | The kernel executable | The kernel root, or `VASTITAS_KERNEL` |
| Default `build` | The kernel executable, `lean` and `lake` | The kernel root or `VASTITAS_KERNEL`, and `PATH` |
| `build` of a program that needs a runtime, when the runtime is not yet compiled | Also `cc`, the C compiler of the machine | `PATH` |
| `build --llvm-preview` for boxed integer calls | The kernel executable, `lean` to locate the pinned runtime, and its `leanc` linker driver | The kernel root or `VASTITAS_KERNEL`, `lean` on `PATH`, and optionally `--native-cc` |
| Other supported `build --llvm-preview` entries | The kernel executable and host linker | The kernel root or `VASTITAS_KERNEL`, and `--native-cc` or `cc` on `PATH` |

Rules:

- `check` needs no Lean toolchain and no C compiler. With an empty `PATH`,
  `check` succeeds.
- The default `build` needs `lean` and `lake` on `PATH`. With an empty `PATH`, it is
  an error (`E_BUILD`), even for a program that `check` accepts.
- The Lean toolchain compiles and links the generated program with the C
  compiler that it holds. For a program that needs no runtime, `build`
  starts no other compiler from `PATH`.
- A generated program depends on the kernel package. It needs the storage
  runtime when its entry point is a resource function with an operation on
  an allocation or on
  [runtime extents](../storage/resource-programs.md#runtime-extents). A
  resource entry point that computes scalars alone does not need it.
- A generated program needs the numerical runtime when its entry point
  reaches a [product statement](../appendix/glossary.md#product-statement).
  It then needs the storage runtime too.
- The first `build` that needs a runtime compiles it inside the kernel root,
  so that directory must be writable. This build compiles the C sources of
  the runtime with the command `cc`, apart from the file `ffi.c` of each
  runtime, which the C compiler of the Lean toolchain compiles. Later builds
  use the compiled runtime.
- `build` requires the file `lean-toolchain` of the kernel root to name the
  toolchain that the compiler was built for. It then asks `lean --version`,
  found as `lake` finds it, and requires the version of that toolchain. A
  missing or empty file, another toolchain or another version is an error
  (`E_BUILD`), which `build` reports before `lake` runs.
- A failed native build is an error (`E_BUILD`). The output of `lake` follows
  the diagnostic.
- `build` produces an executable for the machine on which it runs. The
  compiler has no cross-compilation and no installation that is independent
  of a kernel root.

## Checks on the kernel root

The build identity covers the kernel executable. `lake` compiles the
generated program against the files of the kernel root, and these can differ
from the files that the kernel executable was built from. `build` therefore
compares the files that `lake` reads there with the files that the compiler
was built from:

- in the kernel package, the runtime modules that a generated program
  imports and the modules that those import, `lakefile.toml`,
  `lake-manifest.json` and `compiler-limits.json`;
- in the storage runtime and in the numerical runtime, when the program
  needs them, the Lake configuration, `lake-manifest.json`,
  `lean-toolchain`, the Lean modules and the C sources and headers.

Rules:

- A kernel root whose files differ from those of the compiler is an error
  (`E_BUILD`). `build` reports it before `lake` runs and before it writes
  `OUTPUT`. The diagnostic names up to six files that differ, says for each
  whether it is changed, missing or unexpected, and gives a digest of each
  side.
- Each of the three packages has one Lake configuration file. The other name
  of that file must not exist in a package that `build` compares:
  `lakefile.lean` in the kernel package, and `lakefile.toml` in the two
  runtimes. Such a file is an error (`E_BUILD`). In the kernel package,
  `lake` prefers `lakefile.lean`, so such a file would replace the
  configuration that `build` compares. In the two runtimes, the rule keeps
  the configuration of each package in one file.
- `build` compares the kernel package for every program. It compares the
  storage runtime only for a program that needs it, and the numerical
  runtime only for a numerical build. A file of the other name in a runtime
  that the build does not compare is no error of that build.
- A generated program that imports another module than a runtime module of
  the packages that the build compares is an error (`E_PROTOCOL`).
- The path of the kernel root must be valid UTF-8 (`E_BUILD`), and so must
  the paths of the Lean installation and of the OpenBLAS directory.

The comparison rejects a kernel root whose runtime files changed after its
kernel executable was built. It also rejects a `VASTITAS_KERNEL` executable
with the kernel root of another source tree. Both pass the check of the build
identity. The comparison reads source files. It does not cover the build
products under `.lake`, the OpenBLAS directory or a file that changes while
`lake` runs.

> **Implementation note.** Building the compiler fails when its own sources
> lack one of the compared files or hold a file with a forbidden name. The
> compiler compares the name of a forbidden file by rule, not with a recorded
> value, so building the compiler again does not make such a file acceptable.

## Temporary files

`build` writes the generated program and its Lake project to a temporary
directory. `audit-lean` writes the configuration of its checker to one, and
`check --mode` and `build --mode` write the files of their proof to one.

Rules:

- The command makes the directory in the temporary directory of the system,
  which `TMPDIR` names, with the name `vastitas-PID-N`. `PID` and `N` are
  the two numbers of the name of the staging file. Only the user of the
  command can enter it, whatever the file mode mask of the process.
- The command removes the directory when it ends, also when it fails or a
  signal interrupts it.

> **Implementation note.** The generated project holds the program that the
> kernel generated, a copy of the file `lean-toolchain` of the kernel root
> and a Lake configuration that names the kernel root. No identifier of the
> source program becomes code in the generated program. The compiler writes
> each path into the configuration as a string of TOML or of Lean and
> escapes the characters that the syntax requires.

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
> number of the group again, because another group can have it by then. A
> program that ends while a process that it started still runs in its group,
> with or without the output of the program, is an error of the command: the
> compiler ends that process after a quarter of a second.

## Concurrent builds

Several `build` commands can run at once, also with one kernel root.

Rules:

- Builds of programs that need no runtime run side by side. They read the
  built kernel package and write only their own temporary directories.
- A build that needs the storage runtime takes a lock on that package for the
  time of its native build, and a build that needs the numerical runtime
  takes one on both packages. A second such build waits. A signal interrupts
  the wait (`E_INTERRUPTED`).
- The locks follow the files, not the names: two paths to one package share a
  lock, and two kernel roots have separate locks.
- The lock adds nothing to a generated program.
- Keep a direct `lake` build in the kernel root, and an edit of its packages,
  apart from a `build` that uses the same kernel root. The lock covers the
  commands of the compiler only.

> **Implementation note.** The lock is an advisory lock on the directory of
> the package. On a file system that cannot lock a directory, the compiler
> locks the file `.vastitas-build.lock` in it. `lake` and the processes that
> it starts inherit the lock, so the lock holds as long as one of them runs,
> even after the compiler itself is killed.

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

A **numerical build** is a `build` of a program whose entry point reaches a
[product statement](../appendix/glossary.md#product-statement). Such a
program needs the numerical runtime and the library OpenBLAS.
[Building a numerical program](../linalg/maps-and-gemm.md#building-a-numerical-program)
lists the product statements and gives the rules on `--openblas-prefix` and
`--native-cc`. This section describes the library and the two options.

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

Pass the prefix to `build`:

```sh
target/debug/vastitas build --manifest-path examples/packages/numerical/numerical/Vastitas.toml \
  --openblas-prefix "$PWD/target/openblas-0.3.34" -o target/numerical-example
```

Rules:

- `--openblas-prefix` must name a directory that exists (`E_BUILD`). `build`
  links the file `lib/libopenblas.a` of the prefix and reads the headers in
  its directory `include`. If the headers identify a different OpenBLAS
  release or select 64-bit BLAS integers, the build fails and preserves any
  executable already at the output path.
- `--native-cc COMPILER` makes `lake` compile and link the generated program
  with `COMPILER`. On Linux, pass `--native-cc cc`, so that the program links
  with the C library that built OpenBLAS.
- A numerical executable checks the library when it runs. A library of
  another version, with threads, without locking or with 64-bit integers
  stops the executable
  with a [run-time diagnostic](../language/diagnostics.md#run-time-diagnostics)
  (`E_NATIVE_ABI`).
- `check` needs neither the library nor the numerical runtime.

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
cargo run --locked -- audit-lean path/to/lean4export.ndjson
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
