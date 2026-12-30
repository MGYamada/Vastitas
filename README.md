# Vastitas

Vastitas compiles mathematical programs written in `.vast` to native executables.
Its finite Stage 1 compiler supports static functions and dispatch, nominal
affine geometry, scoped edit authority, checked storage ownership, real and
complex GEMM, and finite contraction trees. An independent Lean kernel
checks the program before generation. [Delivery record](https://github.com/MGYamada/Vastitas/blob/main/docs/stage1-completion.md)
Historical Stage 2 adds a checked finite profile of presented affine geometry
over QQ. [Guide](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/affine-geometry.md) · [Reference](https://github.com/MGYamada/Vastitas/blob/main/docs/affine-geometry.md) · [Acceptance map](https://github.com/MGYamada/Vastitas/blob/main/docs/stage2-acceptance.md)
Historical Stage 3 adds a checked finite profile of smooth real affine geometry
over QQ: polynomial smooth maps, covectors and vectors at rational points, the
metric-free reverse cotangent pullback, and named metrics with checked evidence. [Guide](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/smooth-geometry.md) · [Reference](https://github.com/MGYamada/Vastitas/blob/main/docs/language/smooth-declarations.md) · [Acceptance map](https://github.com/MGYamada/Vastitas/blob/main/docs/stage3-acceptance.md)
The kernel compiles each of these reverse passes that it can read into Core and checks that Core again. [Acceptance map](https://github.com/MGYamada/Vastitas/blob/main/docs/reverse-core-acceptance.md)
Historical Stage 4 adds a checked finite profile of ordered frames, change of
frame and physical dimensions over QQ: constant and polynomial frames of
smooth affine objects, arrays and map arrays that keep their frames, and a
minimal `nature::dimension` that rejects dx² + dt² under a length and a time
coordinate. [Guide](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/frames-and-dimensions.md) · [Reference: frames](https://github.com/MGYamada/Vastitas/blob/main/docs/language/frames.md) · [physical dimensions](https://github.com/MGYamada/Vastitas/blob/main/docs/language/physical-dimensions.md) · [Acceptance map](https://github.com/MGYamada/Vastitas/blob/main/docs/stage4-acceptance.md)
Historical Stage 5 adds a checked finite profile of exact spectral observations
over QQ: polynomial matrix fields of free modules on smooth affine objects, their
characteristic polynomials with the module action, trace powers and coefficients
as smooth maps with their gradients, and simple eigenvalue branches on a chart
certified by a gap witness; the bridge proves that the compiled reverse pass of a
trace power computes the Daleckii–Krein cotangent. [Guide](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/spectral-observations.md) · [Reference](https://github.com/MGYamada/Vastitas/blob/main/docs/language/spectral-observations.md) · [Acceptance map](https://github.com/MGYamada/Vastitas/blob/main/docs/stage5-acceptance.md)
Historical Stage 6 adds a checked finite profile of one physical
model over QQ: a two-level field whose dephased transition average is a closed
form that the kernel checks against the trace form of its branch, a model that
records the meaning of the field and its regime, a calibration, a dataset and a
recorded comparison whose verdict the kernel computes again exactly and which is
stale once the calibration changes; the oracle proves what accepted averages, models and comparisons satisfy,
and the bridge proves that an accepted average is the sum of the squared eigenprojector entries. [Guide](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/physical-models.md) · [Reference](https://github.com/MGYamada/Vastitas/blob/main/docs/language/physical-models.md) · [Acceptance map](https://github.com/MGYamada/Vastitas/blob/main/docs/stage6-acceptance.md)
Historical Stage 7 adds a checked finite profile of gluing two charts, over QQ
in the Zariski site and over ℝ in the smooth site: certified covers, and claims
about the glued object that the kernel checks with exact witnesses. It accepts
ℙ¹ as separated and rejects the line with a doubled origin, accepts ℝP¹ as a
manifold, and checks that the glued line is the projective line Proj QQ[s, t].
The declarations add nothing to the generated code. [Guide](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/gluing.md) · [Reference](https://github.com/MGYamada/Vastitas/blob/main/docs/language/gluing.md) · [Acceptance map](https://github.com/MGYamada/Vastitas/blob/main/docs/stage7-acceptance.md)

## Build and use

Use Rust 1.99.1, Lean 4.35.0, LLVM 23.1.4 and a host C toolchain.
Follow the [SDK setup](docs/guide/installation.md#build-from-a-checkout) first.

```sh
lake build
target/lake/release/vastitas --version
target/lake/release/vastitas check tests/fixtures/llvm-cli/main.vast
target/lake/release/vastitas build tests/fixtures/llvm-cli/main.vast -o target/answer
./target/answer
echo $?
```

The executable returns 42 without writing to a stream.

For input and output, return `StdIO<Int>` and name the `monad` dependency.
The following example uses the compiler and libraries from the checkout. It
reads an integer, shows its value on standard error and writes its binary
representation to standard output.

```sh
target/lake/release/vastitas check examples/packages/stdio/src/main.vast --dep monad=./monad
target/lake/release/vastitas build examples/packages/stdio/src/main.vast --dep monad=./monad -o target/stdio-demo
printf '5\n' | ./target/stdio-demo
```

The executable writes `x = 5` to standard error and `00000101` to standard
output. It exits with status 0. Invalid input gives status 1.

For Unix files, use [`monad::fs`](monad/docs/fs.md) to open paths and
[`monad::io`](monad/docs/io.md#open-files) to operate on open files. The
[file copy example](examples/packages/file-io/src/main.vast) declares
`io.fs` in the function that opens the two paths. Its helper borrows the
reader and writer and declares `io.file` for each. The example uses
`File::create_new` to preserve any existing output.

**Migrating byte and error handling.** `as_bytes()` now returns `&[U8]`.
Pass the view to `from_bytes` or call `.to_vec()` for an owned `Vec<U8>`.
Replace old `Vec<Int>` arguments with byte slices. Exhaustive matches
on `IOError` need arms for `Os` and `Kind` or a wildcard.

**Migrating from v0.1.6.** `main() -> Int` now requires a pure body.
To move a program that prints from `main`, put its IO in a callback,
declare the effects on the stream parameters and import `show` and
`println`. Write `println!("{}", value)` to print an expression.
[Example](examples/packages/stdio/src/main.vast) · [IO](monad/docs/io.md) ·
[UTF-8](stdlib/docs/utf8.md) · [Language reference](https://github.com/MGYamada/Vastitas/blob/main/docs/language/macros-and-io.md)

Every native build uses LLVM. Checking accepts a wider language. A build
beyond a compiler limit fails with `E_LIMIT` and preserves any previous output.

[Getting started](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/getting-started.md) ·
[CLI reference](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/cli.md) · [Creating a package](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/creating-a-package.md)

Lake builds both the native CLI and the matching kernel. Lean protects the
inputs, parses the source files and manifests, runs the kernel and installs the
executable. Cargo builds the pinned `llvm-sys` only. If you previously installed v0.1.0, unset
`VASTITAS_KERNEL_ROOT` and `VASTITAS_KERNEL` and use the path above.
[Upgrade instructions](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/installation.md#upgrading-from-v010)

The [v0.1.7 release](https://github.com/MGYamada/Vastitas/releases/tag/v0.1.7)
includes prebuilt archives for Linux x86-64 (Ubuntu 24.04 with glibc 2.39)
and macOS arm64 (macOS 15). Each archive includes `monad`, `stdlib` and
`nature` under `vastitas/share/vastitas/`.
[Install a release archive](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/installation.md#install-a-release-archive)
gives the commands.

## Install the last crates.io release

The release `0.1.0` runs on macOS and Linux. Install Rust 1.99.1, Lean 4.35.0
(with Lake) and a host C toolchain. Cargo installs the driver. Build its
matching kernel in a writable directory and keep it for subsequent runs.

```sh
cargo install --locked --version '=0.1.0' vastitas
curl -fLsS https://static.crates.io/crates/vastitas/vastitas-0.1.0.crate -o vastitas-0.1.0.crate
tar -xzf vastitas-0.1.0.crate
cd vastitas-0.1.0
export VASTITAS_KERNEL_ROOT="$PWD/lean-kernel"
lake -d lean-kernel build vastitas-kernel
vastitas check examples/book/geometry/pointed.vast
vastitas build examples/book/geometry/pointed.vast -o pointed
./pointed
```

The example writes no line and exits with status 0, the result of its
`main`. Set `VASTITAS_KERNEL_ROOT` to this same absolute
path in each new shell. The first build that needs the storage or numerical
runtime compiles it inside that directory, so keep it writable. For programs
that import the combined standard library, run
`python3 scripts/build_stdlib_package.py` once in the extracted crate. The
optional `vastitas audit-lean` diagnostic needs Lean 4.35.0 installed by elan
and runs that toolchain's `nanoda_bin`.

Programs whose entry point runs a matrix product, an evaluation, a pairing or
a contraction also need sequential LP64 OpenBLAS 0.3.34, built with Python
3.12 or later, Make and the host C toolchain. The crate holds the build
script. On Linux, add `--native-cc cc` to the build command.

```sh
python3 scripts/build_openblas.py --prefix "$PWD/openblas-0.3.34" --jobs 4
vastitas build --manifest-path examples/packages/numerical/numerical/Vastitas.toml \
  --openblas-prefix "$PWD/openblas-0.3.34" -o numerical
./numerical
```

[Numerical builds](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/cli.md#numerical-builds) ·
[Adapter contract](https://github.com/MGYamada/Vastitas/blob/main/docs/internals/numerical-backend.md#native-gemm-adapter)

## Documentation

Read the [English book](https://github.com/MGYamada/Vastitas/blob/main/docs/README.md) or browse its [contents](https://github.com/MGYamada/Vastitas/blob/main/docs/SUMMARY.md).
It starts with Getting Started and teaches the language chapter by chapter;
the Vastitas Reference, the verification boundaries and the appendices follow.
The [Stages 2–7 roadmap](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/historical-roadmap.md) follows current GitHub
issue decisions and distinguishes planned work from the delivered compiler.
[Build the book locally](https://github.com/MGYamada/Vastitas/blob/main/docs/development/documentation.md)

## Release scope

v0.1.0 ships what its [admission index](https://github.com/MGYamada/Vastitas/blob/main/docs/v0.1.0-admission.md)
records as complete. The functions, category and tensor rows are complete in
every executable dimension, from source through Official proof and native
tests to measured performance. The type-name row is a naming contract with no
executable claim. The numerical, scalar-indexed, resource and
edition-verification rows keep their complete cells. Their remaining cells
and the open work of every row's issues, including the production MidIR path,
are deferred to v0.2.0. From v0.1.1, `build` accepts the old
`--llvm-preview` flag for compatibility. Fast and Official verification are
optional and require the proof oracle of a source checkout.
[Release gates](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/historical-roadmap.md#release-gates-and-performance) ·
[LLVM preview](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/cli.md#llvm-preview) · [Verification modes](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/cli.md#verification-modes)

**Fast like C** is the primary performance goal. Explicit layout and alias
checks, destination and scratch reuse, and visible allocation, packing and
retention costs govern the numerical design. v0.1.0 claims only the
performance rows of its admission index. One CI run on GitHub-hosted Linux
x86-64 and macOS arm64 runners timed a fixed set of workloads for each row,
built by the LLVM preview. Six rows stayed within the 10% budget against
equivalent C. The C baseline of the boxed integer rows calls the same runtime
functions, and both arms of a GEMM workload spend their time in the same
OpenBLAS calls. These rows therefore do not show that boxed integer
arithmetic runs at the speed of C, and the default `build` is not timed. The
seventh row bounds the time of checking and of both proof replays of one
small program. Tiny-call budgets and re-measurement for every release stay
open. [Storage and performance contract](https://github.com/MGYamada/Vastitas/blob/main/docs/storage-ownership.md)

## Architecture

The CLI parses a single file with its libraries, or a package, and sends a
wire 10 request to the independent Lean kernel. The kernel checks both forms
through the same entry point and has no dependency on mathlib. Optional native storage and numerical runtimes link when the checked
entry needs them. [Compiler architecture](https://github.com/MGYamada/Vastitas/blob/main/docs/development/architecture.md) ·
[Wire protocol](https://github.com/MGYamada/Vastitas/blob/main/docs/protocol.md) · [Contributor guidance](https://github.com/MGYamada/Vastitas/blob/main/AGENTS.md)

[Compiler IR v1](docs/spec/compiler-ir.md) specifies the LLVM path and the status of each of its claims.

## Validation

The [validation guide](https://github.com/MGYamada/Vastitas/blob/main/docs/development/validation.md) lists compiler, kernel,
oracle, native and CI checks. The [proof reference](https://github.com/MGYamada/Vastitas/blob/main/docs/verification.md)
identifies the exact accepted inputs, conclusions and assumptions.
The [LLVM IR corpus](llvm/docs/README.md) contains complete Lean-checked modules and instructions for replaying each one from its Vastitas source.

## License

Copyright 2026 Vastitas Project Contributors

Vastitas is licensed under the [Apache License, Version 2.0](LICENSE)
(`Apache-2.0`). This covers the project's compiler, runtime, Lean proofs,
standard library, examples, and documentation, except where otherwise noted.

Third-party dependencies and toolchain components retain their own licenses
and notices. Redistributing them requires preserving their applicable license
texts and attribution notices; this repository's license does not replace
those terms.
