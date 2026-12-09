# Verification generator fixtures

The unit tests of `src/verification/generate.rs` and `decode.rs` compare
the Rust Lean-module generators with these outputs of the Python reference,
byte for byte. Each file was written by
`experiments/compiler_validation/boxed_certificate/dump_modules.py`, which
runs only the generation half of `verify.py`. Its `files` array holds the
physical sources. Package fixtures name absolute paths, so their sources
were written under `/tmp/vastitas-verification-fixture/<name>` (resolved
to `/private/tmp` on macOS). The tests check the physical layout in a copy
of each package and generate from the recorded paths.

With `L='e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32'`
and `T=arm64-apple-macosx14.0.0`, each file came from the command below,
run from the repository root after restoring its `files` to the
directory shown:

```sh
D=experiments/compiler_validation/boxed_certificate/dump_modules.py
O=tests/fixtures/verification
python3 $D --source <dir>/main.vast --target-triple $T --data-layout "$L" --output $O/boxed-program.json
python3 $D --source <dir>/main.vast --lib <dir>/library.vast --require-source-program --target-triple $T --data-layout "$L" --output $O/branch-flow.json
python3 $D --manifest-path /tmp/vastitas-verification-fixture/dependency/Vastitas.toml --target-triple $T --data-layout "$L" --output $O/package-dependency.json
python3 $D --manifest-path /tmp/vastitas-verification-fixture/width/Vastitas.toml --target-triple $T --data-layout "$L" --output $O/package-width.json
python3 $D --manifest-path /tmp/vastitas-verification-fixture/rows/Vastitas.toml --target-triple $T --data-layout "$L" --output $O/package-rows.json
python3 $D --source <dir>/main.vast --declarations-only --output $O/observed-declarations.json
```

`boxed-program` is `llvm/fixtures/BoxedProgram.vast` after a long
multibyte comment. `branch-flow` is the branch program of `regression.py`
after a long ASCII comment, with one library. `package-dependency` and
`package-width` (width 16: 17 packages, 15 of them unused siblings)
come from `dependency_files` and `write_package_width` in `regression.py`. `package-rows` has nine
functions, a BOM and CRLF manifest and a long entry. `observed-declarations`
uses `show!`, which is outside the boxed fragment, so it records only the
declaration modules.
