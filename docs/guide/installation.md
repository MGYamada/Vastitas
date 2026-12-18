# Installation

The compiler has two parts. The
[*frontend*](../appendix/glossary.md#frontend) is the command `vastitas`. Lean reads the command line and Rust reads the source files. The
[*kernel*](../appendix/glossary.md#kernel) is `vastitas-kernel`, a Lean program
that checks every program and generates its code. It decides whether a
program keeps the rules of the language, so this book also calls it the
[*checker*](../appendix/glossary.md#checker). `vastitas` starts the kernel
for every check and every build, and it accepts no program without it.

## What you need for a source build

| Tool | Version | Where the version is pinned |
| --- | --- | --- |
| Rust, with Cargo | 1.99.1 | [`rust-toolchain.toml`](https://github.com/MGYamada/Vastitas/blob/main/rust-toolchain.toml) |
| Lean, with Lake | 4.35.0 | [`lean-kernel/lean-toolchain`](https://github.com/MGYamada/Vastitas/blob/main/lean-kernel/lean-toolchain) |
| A C toolchain for your machine | — | On macOS, the Xcode Command Line Tools |
| LLVM SDK with static libraries | 23.1.4 | The host build uses `llvm-sys` 231.0.1 |
| Python 3 | — | Runs the script that prepares [the standard library](stdlib.md) |

Vastitas runs on macOS and Linux. Building some numerical programs also
needs the OpenBLAS library. You can leave it until
[Chapter 12](numerical.md).

## Build from a checkout

Clone the [repository](https://github.com/MGYamada/Vastitas) and run these
commands from its root. The same commands work in an unpacked source archive.
Set the SDK directory to the one containing `bin/llvm-config`. The compiler
uses LLVM for every native build from v0.1.1.

```sh
export LLVM_SYS_231_PREFIX=/path/to/LLVM-23.1.4
"$LLVM_SYS_231_PREFIX/bin/llvm-config" --version
```

On macOS arm64, select the SDK linker for the Rust host.

```sh
mkdir -p target
cat > target/llvm-linker <<'EOF'
#!/bin/sh
exec /usr/bin/clang "-fuse-ld=$LLVM_SYS_231_PREFIX/bin/ld64.lld" "$@"
EOF
chmod +x target/llvm-linker
export CARGO_TARGET_AARCH64_APPLE_DARWIN_LINKER="$PWD/target/llvm-linker"
```

Build the command and the matching kernel together.

```sh
lake build
```

Lake builds the kernel inside `lean-kernel` and the native command
`target/debug/vastitas`. It calls Cargo internally with the locked dependencies.
Run the command directly to see its version.

```sh
target/debug/vastitas --version
```

It prints a line that begins with `vastitas` and the version of the
compiler. The commands
of this book call the compiler by this path, from the root of the
repository.

Build both parts again after you update the checkout. Each kernel reports
which sources it was built from, and `vastitas` refuses a kernel that was
built from other sources than its own.

## Upgrading from v0.1.0

The last crates.io release is v0.1.0. From v0.1.1, run Lake in the source
directory. Clear any settings that select the v0.1.0 kernel. Use the path
of the executable you built so that an earlier installation on `PATH` cannot
take precedence.

```sh
unset VASTITAS_KERNEL_ROOT VASTITAS_KERNEL
lake build
target/debug/vastitas --version
target/debug/vastitas check examples/book/geometry/pointed.vast
```

For v0.1.1 the version line reads `vastitas 0.1.1 (wire protocol 10)`.
Keep the checkout and the matching kernel together. To invoke the command
as `vastitas` from elsewhere, run `export PATH="$PWD/target/debug:$PATH"`
in the same source directory. Repeat these settings in any shell that still
selects the previous release.

## Install the release crate

The release `0.1.0` is on crates.io. Cargo installs the command
`vastitas`, and the same crate holds the sources of the kernel. Unpack the
crate in a directory that you keep, and build the kernel there:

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
`main`, like the executables of this book. An installed `vastitas` has no
built kernel of its own, so `VASTITAS_KERNEL_ROOT` names one. Set the variable to the same
absolute path in each shell that you open.

With this installation, write `vastitas` where the book writes
`target/debug/vastitas`, and run the commands from the unpacked directory.
The book writes its executables to the directory `target`, which the
unpacked crate lacks, so make it first with `mkdir -p target`. The crate
holds the examples, the standard library and the `nature` library of its
release, and the scripts that prepare the standard library and build
OpenBLAS. The book on `main` can be newer than the release. To follow a newer
book, build from a checkout.

## Selecting a kernel

Two environment variables say which kernel `vastitas` starts:

- `VASTITAS_KERNEL_ROOT` names the kernel directory. Without it, `vastitas`
  uses the `lean-kernel` directory of the sources that it was built from. In
  a checkout, that is the directory where you built the kernel, so you set
  nothing.
- `VASTITAS_KERNEL` names a kernel executable directly. It is for work on
  the compiler. Both commands check the identity of the selected executable.

When `vastitas` finds no built kernel, it accepts no program. It prints a
message that begins with the word `E_BACKEND` and that names the `lake`
command that builds a kernel. [The next section](hello-vastitas.md#when-the-compiler-says-no)
shows how the compiler reports that it refuses a program.

For a source checkout, keep the compiler and kernel together. Native builds
use a private directory for each invocation and the runtime inputs selected
by the checked LLVM module.

## Use a native qualification archive

The manual LLVM distribution check builds an archive for each host it
qualifies. The archive holds the frontend, the kernel, the pinned Lean
tools and sequential OpenBLAS. It includes component licenses. To use one,
verify the checksum from the same run and extract the archive into a
writable directory. Put its `vastitas/bin` directory on your `PATH`.
You can move the whole `vastitas` directory between invocations.
The file `share/vastitas/components.json` records the OpenBLAS configuration
and SHA-256 digests of the two headers and static archive tested by the packager.
For a numerical build, the launcher supplies those digests to the compiler.
It checks private copies of the three files before linking. If a copy differs,
the build reports `E_BUILD` and preserves the previous executable.

The launcher selects the kernel and Lean tools under that directory.
Numerical builds use its OpenBLAS. Keep the host C toolchain installed.
The archive builds executables for the host that it qualifies.
[Compiler validation](../development/validation.md) describes the offline check.

## See also

- [Appendix A](cli.md): the commands, the two environment variables and the
  checks that `build` makes on the kernel directory.
- [Numerical builds](cli.md#numerical-builds): how to build OpenBLAS and
  pass it to `build`.
- [Programs](../language/programs.md): what `check` and `build` take as a
  program.
- [Classes of codes](../language/diagnostics.md#classes-of-codes): the class
  Build, with the codes of a kernel or of a native build that is missing or
  that does not match the compiler.
- [Run compiler, proof and native checks](../development/validation.md):
  the checks for a change to the compiler.
