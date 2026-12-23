# Verification generator fixtures

`cli/Tests/Generator.lean` compares the proof modules that the generators in
`cli/Verification` write with these outputs of the Python reference, byte for
byte. `lake build cli.Tests` runs the comparison. Lake tracks the files of
this directory, so a changed fixture runs it again. Each file was written by
`experiments/compiler_validation/boxed_certificate/dump_modules.py`, which
runs only the generation half of `verify.py`. Its `files` array holds the
physical sources, relative to the directory of the named source. A package
request names each file by its package's name and version and its path in
the package (#1046), so a package fixture records no directory. The tests
read the physical inputs from the recorded request, compare them with
`physical_inputs` and generate every module from them.

A `--require-source-program` run also records `manifest_traces`, the path
and `Capture.lean` trace of each package manifest in file order,
`scan_traces`, the path and segment trace of each other source text with a
scan trigger in file order, and `program_modules`, the modules of the public
source-program proof. A program with exact declarations or realizations
records `request_trace`, the `Capture.lean` trace of the package walk with its
request, in place of `scan_traces`. The tests give each trace to
`programModules` in blocks of 1,000 bytes and compare its modules. The unit
tests of `src/verification/host_tests.rs` run two of the programs with files
in a private directory.

With `L='e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32'`
and `T=arm64-apple-macosx14.0.0`, each file came from the command below,
run from the repository root after restoring its `files` to a directory
`<dir>`:

```sh
D=experiments/compiler_validation/boxed_certificate/dump_modules.py
O=tests/fixtures/verification
python3 $D --source <dir>/main.vast --target-triple $T --data-layout "$L" --output $O/boxed-program.json
python3 $D --source <dir>/main.vast --lib <dir>/library.vast --require-source-program --target-triple $T --data-layout "$L" --output $O/branch-flow.json
python3 $D --manifest-path <dir>/Vastitas.toml --target-triple $T --data-layout "$L" --output $O/package-dependency.json
python3 $D --manifest-path <dir>/Vastitas.toml --target-triple $T --data-layout "$L" --output $O/package-width.json
python3 $D --manifest-path <dir>/Vastitas.toml --target-triple $T --data-layout "$L" --output $O/package-rows.json
python3 $D --source <dir>/main.vast --declarations-only --output $O/observed-declarations.json
python3 $D --source <dir>/main.vast --target-triple $T --data-layout "$L" --output $O/chunked-program.json
python3 $D --manifest-path <dir>/Vastitas.toml --require-source-program --target-triple $T --data-layout "$L" --output $O/finite-lookup.json
python3 $D --manifest-path <dir>/Vastitas.toml --require-source-program --target-triple $T --data-layout "$L" --output $O/storage-payloads.json
python3 $D --source <dir>/main.vast --require-source-program --target-triple $T --data-layout "$L" --output $O/entry-status.json
python3 $D --manifest-path <dir>/Vastitas.toml --require-source-program --target-triple $T --data-layout "$L" --output $O/assembled-bool.json
python3 $D --source <dir>/lib.vast --require-source-program --target-triple $T --data-layout "$L" --output $O/boxed-library.json
for name in unary-lookup binary-lookup static-call; do
  python3 $D --manifest-path <dir>/Vastitas.toml --require-source-program --target-triple $T --data-layout "$L" --output $O/$name.json
done
for name in source-package source-dependency source-width source-request; do
  python3 $D --manifest-path <dir>/Vastitas.toml --require-source-program --target-triple $T --data-layout "$L" --output $O/$name.json
done
python3 $D --source <dir>/main.vast $(for i in $(seq -f %03g 0 127); do echo --lib <dir>/l$i.vast; done) --require-source-program --target-triple $T --data-layout "$L" --output $O/source-files.json
python3 $D --source <dir>/main.vast --lib <dir>/short0.vast --lib <dir>/short1.vast --lib <dir>/long.vast --require-source-program --target-triple $T --data-layout "$L" --output $O/source-texts.json
python3 $D --source <dir>/main.vast $(for f in short medium quiet long longquiet; do echo --lib <dir>/$f.vast; done) --require-source-program --target-triple $T --data-layout "$L" --output $O/source-scanned.json
python3 $D --source <dir>/main.vast --require-source-program --target-triple $T --data-layout "$L" --output $O/source-scanned-single.json
```

`boxed-program` is `llvm/fixtures/BoxedProgram.vast` after a long
multibyte comment. `branch-flow` is the branch program of `regression.py`
after a long ASCII comment, with one library. `package-dependency` and
`package-width` (width 16: 17 packages, 15 of them unused siblings)
come from `dependency_files` and `write_package_width` in `regression.py`. `package-rows` has nine
functions, a BOM and CRLF manifest and a long entry. `observed-declarations`
uses `show!`, which is outside the boxed fragment, so it records only the
declaration modules. `chunked-program` has 60 one-line functions and `main`
(#1061). Their function rows fill two `SourceChunk` modules of at most
`FUNCTION_CHUNK_BYTES`, and their printed LLVM lines fill two `LLVMLines`
modules of at most `LINE_CHUNK_BYTES`.

The source-program fixtures cover these cases:

- `source-package` is one package whose entry starts with `mod companion;`
  before `llvm/fixtures/ComparisonMethod.vast`. Its manifest has a BOM, CRLF
  lines, a comment line of more than 32 distinct characters and an inline
  package table. It is longer than `INLINE_TEXT_CHARS`, so its pieces fill
  two `Manifest1Text` modules, and its 57 cursor steps fill seven
  `Manifest1Steps` modules and the reader.
- `source-dependency` comes from `dependency_files` in `regression.py`. A
  comment takes the dependency manifest beyond `TEXT_CHARS_PER_LEAF`, so it
  uses the balanced piece tree. The root manifest stays within it, and its
  16 cursor steps end with a full `Manifest1Steps16` module.
- `source-width` comes from `write_package_width` with width 4. It has five
  packages, more than `INLINE_PACKAGES`, and each form of a dependency table.
- `source-files` is `llvm/fixtures/BoxedProgram.vast` with 128 libraries
  `l000.vast` to `l127.vast` that each hold `//`. Its 129 rows split the
  `QuietFiles` modules.
- `source-texts` is `llvm/fixtures/BoxedProgram.vast` with two short
  libraries and one library longer than `INLINE_TEXT_CHARS`. The short
  libraries have quotes, a backslash, a tab, an apostrophe and multibyte
  characters, and their pieces split the `SourceText` modules.
- `source-scanned` has an entry and four libraries with a scan trigger, so the
  kernel scans each of them in a `Scan` module. Each scan is one segment. The entry is
  `llvm/fixtures/BoxedProgram.vast` after the comment `// indexed entry`, so
  its reader reuses the balanced literal tree. `short.vast` and `medium.vast`
  hold one comment line of 12 and 64 characters. The medium line has quotes,
  a backslash, a tab, an apostrophe and multibyte characters. `long.vast` is
  longer than `INLINE_TEXT_CHARS`, and `longquiet.vast`, a quiet library, shares
  its first 128-character leaf. `long.vast` has 2,700 bytes, so its reader has
  four nodes above chunks of at most `SCAN_CHUNK_BYTES`. `quiet.vast` keeps the piecewise proof.
- `source-scanned-single` is a single flat file, `llvm/fixtures/BoxedProgram.vast`
  after the comment `// indexed`, which uses `singleSkip`.
- `source-request` is one package without dependencies. Its entry is `mod helpers;`
  before `examples/packages/float-complex-identity/src/main.vast`, with six
  exact declarations and five realizations. `src/helpers.vast` is `mod b;`,
  and `src/helpers/b.vast` holds one comment. The kernel scans the three texts
  with the request in the package walk. The entry's scan has two segments, and
  the first one pushes the module `helpers`. The scan of `helpers` pushes
  `helpers::b`, whose names are longer than its text of 7 bytes.
- `finite-lookup` is one package whose entry is
  `llvm/fixtures/StructuredLookup.vast`. Its finite LLVM module has seven
  functions with arithmetic, comparisons, branches, switches, calls and a phi
  node. Its certificate has the three finite helper modules. The entry
  contains a scan trigger, and its scan has two segments. Its reader has one
  node above two chunks.
- `storage-payloads` is the package `examples/packages/storage/payloads`.
  Its storage LLVM module has ten calls in one chunk of printed step lines,
  and its certificate has the storage graph helper module. Its entry is a
  `resource` function, so its text contains a scan trigger; the scan is one
  segment.
- `entry-status` is the flat file `llvm/fixtures/FoldedArithmetic.vast`. Its
  entry folds to the exit status 10, and its certificate has the entry
  printing module.
- `assembled-bool` is one package whose entry is
  `llvm/fixtures/AssembledBool.vast`. Its module calls the selected Bool
  method and keeps one constant sibling, and its certificate has the dispatch
  printing module.
- `boxed-library` is the flat library `lib.vast`: a comment line and the
  function of `llvm/fixtures/BoxedArithmetic.vast` without `pub`. It has no
  `main`, and its certificate has the library printing module, which
  compares the printed body lines.
- `unary-lookup` is one package whose entry is a comment line and the unary
  table and `pick` of `experiments/compiler_validation/llvm/CallComparison.vast`,
  without `forward`. Its certificate has the lookup printing module.
- `binary-lookup` is one package whose entry is
  `llvm/fixtures/S3Composition.vast`, a binary table of 36 entries. Its
  certificate has the binary printing module.
- `static-call` is one package whose entry is
  `experiments/compiler_validation/llvm/CallComparison.vast`, a static call
  that forwards to a unary table lookup. Its certificate has the forwarding
  printing module.
