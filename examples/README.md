# Compiler conformance corpus

The index at [corpus.toml](corpus.toml) assigns stable case IDs to the
book's single-file programs, accepted package graphs and rejected examples.
Packages are grouped by subject. Keep each package's relative dependency
graph and module layout together. A dependency that only checks as part of
an application names its covering case in the index.

Run from the repository root.

    python3 scripts/check_conformance_corpus.py
    python3 scripts/check_conformance_corpus.py --list
    python3 scripts/build_stdlib_package.py
    python3 scripts/check_conformance_corpus.py --run

The last command requires the CLI and kernel from `lake build`. It checks each
selected program and requires the first expected diagnostic for a rejection.
For a native example it compares the exit status (`exit_code`, default 0)
and the exact bytes on stdout and stderr.

Every accepted case with an exit status or a stream must build. No field of
the index records a refused build. The compiler CI runs these examples on
Linux and macOS. The Rust book tests also pin complete diagnostics and
exercise programs that need the optional OpenBLAS adapter or fail at runtime.

The wire and emission capture consumes this same index. Test results describe
actual compiler runs. Proof claims belong to the verification and
specification chapters. Released source archives retain the paths from
their own tagged revision.
