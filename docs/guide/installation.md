# Installation

The compiler has two parts. The
[*frontend*](../appendix/glossary.md#frontend) is the command `vastitas`. It reads the command
line and parses a single source with any `--lib` inputs, or a package selected
with `--manifest-path`. The
[*kernel*](../appendix/glossary.md#kernel) is `vastitas-kernel`, a Lean program
that checks every program and generates its code. It decides whether a
program keeps the rules of the language, so this book also calls it the
[*checker*](../appendix/glossary.md#checker). `vastitas` starts the kernel
for every check and every build, and it accepts no program without it.

## Install a release archive

The [v0.1.4 release](https://github.com/MGYamada/Vastitas/releases/tag/v0.1.4)
has an archive for each of two hosts. Use the
[source build](#build-from-a-checkout) on another host.

| Host | Archive | Tested on |
| --- | --- | --- |
| Linux x86-64 | `vastitas-0.1.4-linux-x64.tar.gz` | [Ubuntu 24.04 LTS with glibc 2.39](https://documentation.ubuntu.com/release-notes/24.04/) |
| macOS arm64 | `vastitas-0.1.4-macos-arm64.tar.gz` | macOS 15 |

Download the archive and the list of checksums, `SHA256SUMS`. Verify the
archive before you extract it into a writable directory. On Linux:

```sh
base=https://github.com/MGYamada/Vastitas/releases/download/v0.1.4
curl -fLO "$base/vastitas-0.1.4-linux-x64.tar.gz" -O "$base/SHA256SUMS"
grep -F vastitas-0.1.4-linux-x64.tar.gz SHA256SUMS | sha256sum -c -
tar -xzf vastitas-0.1.4-linux-x64.tar.gz
export PATH="$PWD/vastitas/bin:$PATH"
vastitas --version
```

On macOS:

```sh
base=https://github.com/MGYamada/Vastitas/releases/download/v0.1.4
curl -fLO "$base/vastitas-0.1.4-macos-arm64.tar.gz" -O "$base/SHA256SUMS"
grep -F vastitas-0.1.4-macos-arm64.tar.gz SHA256SUMS | shasum -a 256 -c -
tar -xzf vastitas-0.1.4-macos-arm64.tar.gz
export PATH="$PWD/vastitas/bin:$PATH"
vastitas --version
```

The version line reads `vastitas 0.1.4 (wire protocol 10)`. Write `vastitas`
where the book writes `target/lake/release/vastitas`. The book runs its
commands from the root of a checkout, which holds the examples.
[The contents of an archive](#the-contents-of-an-archive) lists what an
archive holds. The macOS archive of the v0.1.2 release needs macOS 26,
because it imports a function that macOS 15 lacks. The archives of later
releases do not have this limit.

The [verification modes](cli.md#verification-modes) need the proof oracle of
a full checkout, which an archive does not hold. To use them with an archive,
check out the tag of the same release, build the oracle there as the linked
section says, and set `VASTITAS_ORACLE_ROOT` to the directory `lean/` of the
checkout.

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

The prebuilt native archive already contains the compiler. The following
packages and linker settings apply only when building the compiler from source.

On Ubuntu, install the host libraries for the static LLVM SDK and Lean runtime.

```sh
sudo apt-get update
sudo apt-get install -y --no-install-recommends libz3-dev libzstd-dev libxml2-dev libedit-dev libffi-dev libpfm4-dev zlib1g-dev libncurses-dev
```

On macOS arm64, use Homebrew for Zstandard and Z3. GNU tar can extract the
SDK. Select the SDK linker for the Rust host and put Homebrew's library
directory on the search path only inside the linker wrapper.

```sh
brew install gnu-tar zstd z3
mkdir -p target
cat > target/llvm-linker <<'EOF'
#!/bin/sh
export LIBRARY_PATH="$(brew --prefix)/lib"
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
`target/lake/release/vastitas`. It uses Cargo's optimized `release` profile and
locked dependencies. Lake reserves `target/lake` for this build even when
`CARGO_TARGET_DIR` is set. Keep separate Cargo tests in their own directory.
A plain `cargo build` or `cargo test` can then run without replacing the compiler.

The [v0.1.1 distribution workflow](https://github.com/MGYamada/Vastitas/blob/v0.1.1/.github/workflows/llvm-linux.yml)
packaged the `dev` binary. The current workflow packages the same `release`
binary that Lake builds here.
Run the command directly to see its version.

```sh
target/lake/release/vastitas --version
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
target/lake/release/vastitas --version
target/lake/release/vastitas check examples/book/geometry/pointed.vast
```

For the v0.1.4 sources the version line reads `vastitas 0.1.4 (wire protocol 10)`.
Keep the checkout and the matching kernel together. To invoke the command
as `vastitas` from elsewhere, run `export PATH="$PWD/target/lake/release:$PATH"`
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
`target/lake/release/vastitas`, and run the commands from the unpacked directory.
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
  the compiler. With this setting, `check` and `build` need no kernel root.
  Both commands check the identity of the selected executable.

When `vastitas` finds no built kernel, it accepts no program. It prints a
message that begins with the word `E_BACKEND` and that names the `lake`
command that builds a kernel. [The next section](hello-vastitas.md#when-the-compiler-says-no)
shows how the compiler reports that it refuses a program.

For a source checkout, keep the compiler and kernel together. Native builds
use a private directory for each invocation and the runtime inputs selected
by the checked LLVM module.

## Use a native qualification archive

To use a compiler, [install a release archive](#install-a-release-archive).
This section concerns the archives that GitHub Actions builds from a commit
to qualify it before a release.

Open [LLVM native qualification](https://github.com/MGYamada/Vastitas/actions/workflows/llvm-linux.yml)
in GitHub Actions. Select a successful manual run with `distribution` enabled.
Under **Artifacts**, download `vastitas-linux-x64` or `vastitas-macos-arm64`.
GitHub retains these artifacts for seven days. If they have expired, a
maintainer can run the workflow again with **Build and test relocated offline
distributions** selected.

Unzip the artifact to obtain the archive and its checksum. Verify the
checksum from the same run and extract the archive into a writable directory.
Put its `vastitas/bin` directory on your `PATH`.

The Linux x86-64 archive targets Ubuntu 24.04 LTS with glibc 2.39, which is
the supported baseline for the prebuilt tools. A lower version on an
individual imported symbol gives no guarantee for the full bundle. The macOS
arm64 qualification host runs macOS 15.

## The contents of an archive

A release archive and a qualification archive have the same contents: the
frontend, the kernel, the pinned Lean tools, the libraries `stdlib`, `nature`
and `monad`, and sequential OpenBLAS. They include component licenses.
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

- [Appendix A](cli.md): the commands, the environment variables and the
  checks on the kernel executable.
- [Numerical builds](cli.md#numerical-builds): how to build OpenBLAS and
  pass it to `build`.
- [Programs](../language/programs.md): what `check` and `build` take as a
  program.
- [Classes of codes](../language/diagnostics.md#classes-of-codes): the class
  Build, with the codes of a kernel or of a native build that is missing or
  that does not match the compiler.
- [Run compiler, proof and native checks](../development/validation.md):
  the checks for a change to the compiler.
