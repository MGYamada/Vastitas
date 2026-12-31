# Run compiler, proof and native checks

This chapter lists the checks for a change to the compiler, the kernel, the
proofs or the native adapters. Each section gives the commands in the form
that the continuous integration (CI) runs, and
[What CI runs](#what-ci-runs) names the job of each. Run the commands from the
root of the repository. `AGENTS.md` says which checks each kind of change
needs, and [Maintain the documentation](documentation.md#build-check-and-preview)
gives the checks for a change to this book.

A check that passes is a test result. It is not a proof, and a report keeps
the two apart: state the commands that ran, their results and the checks that
did not run.

## Compiler and kernel

```sh
python3 scripts/check_docs.py
# Configure the LLVM SDK as in the installation guide.
lake build vastitas vastitas-check
lake build cli.Tests
lake build libraryProofs
python3 scripts/check_boundaries.py
bash scripts/check_kernel_regressions.sh
bash scripts/check_indexed_native.sh
bash scripts/check_storage_native.sh
python3 scripts/build_stdlib_package.py
lake test
python3 scripts/check_conformance_corpus.py --run
python3 scripts/check_decimal_scaling.py
python3 scripts/check_book_builds.py
python3 scripts/check_resource_cleanup.py
python3 scripts/check_spec.py
python3 scripts/check_release_admission.py --require-complete
python3 scripts/check_midir_coverage.py
python3 scripts/check_primitive_table.py
python3 -m unittest discover -s scripts -p 'test_*.py'
python3 scripts/package_source.py target/vastitas-source.tar.gz
```

| Command | What it checks |
| --- | --- |
| `check_docs.py` | `AGENTS.md` and `CLAUDE.md` are identical and within their size limits |
| `check_boundaries.py` | The dependency boundaries: the kernel and the oracle do not depend on Mathlib. The bridge depends on the pinned Mathlib and, one way, on the kernel and the oracle, as the [amendment of ADR 0001](../adr/0001-mathematics-first-stdlib.md#implementation-correspondence-in-the-bridge-amendment-2026-11-12) admits. The packages share one Lean toolchain and keep their lockfiles. No `std` manifest depends on `nature`, as [ADR 0002](../adr/0002-nature-dimension.md) requires |
| `check_decimal_scaling.py` | Run the public checker on five files with two literals each, from 50,000 to 1,000,000 digits per literal, under a shared 30-second deadline. This measures elapsed time on the test host. It proves no complexity bound |
| `check_book_builds.py` | Check every current `target/lake/release/vastitas build` example in the book and README against the executable’s streams and exit status. Pass `--openblas-prefix "$PWD/target/openblas-0.3.34"` to include the OpenBLAS examples. It also rejects a statement about LLVM coverage that names another release than the current one |
| `check_kernel_regressions.sh` | The regression modules that the script lists. Among others they cover the type audit, dispatch, function values, namespaces, edit authority, the indexed, affine, smooth, frame and physical-dimension checkers, the wire, storage, the numerical statements, exact algebra and promotion |
| `check_indexed_native.sh` | The LLVM modules of indexed Core: it lowers each fixture on the route of `llvm-build`, links the module with the runtime of a build, runs it, and compares the whole integer result |
| `check_storage_native.sh` | The LLVM modules of the storage fixtures with the storage runtime, their counters and the cleanup after a failure, without BLAS |
| `lake test` | The tests under `tests/`. Most run `check` and `build` and the built executables. Others test child processes with their signals and time limits, the files and workers of the verification modes, the lock, the oracle and altered audits. They start `target/lake/release/vastitas`, or the executable that `VASTITAS_TEST_CLI` names. A few start `vastitas-check`, the compiler that Lake builds without LLVM. Run `lake build` first. `lake test` builds `vastitas-check` and the test program, which has C probes that the compiler does not contain. A test that runs for ten minutes, or longer than the limit that it states, fails and ends the program. `lake test -- --list` prints the tests, and `lake test -- --file process --exact NAME` runs one of them. `--ignored` runs the tests that need a tool or much time |
| `check_llvm_connection.py` | The [connection to LLVM generated from Lean](../internals/driver.md#the-connection-generated-from-lean): the generated Rust file holds no code, and its package depends on the pinned `llvm-sys` only. Build it first with `lake build vastitas-llvm` and pass `target/lake/native/connection/lib.rs` |
| `check_resource_cleanup.py` | LLVM storage cleanup after a failure of each storage call and after each kind of false test of a run-time extent |
| `check_spec.py` | The files of the [specifications](../specifications.md) and their generated chapters |
| `check_release_admission.py` | The 23 issues and eight required profiles of the [v0.1.0 admission ledger](../v0.1.0-admission.md), including their separate source, Core, MidIR, LLVM, proof, native and performance states. `--require-complete`, which CI runs, also rejects outstanding work. It accepts an entry that is not complete only when the entry is deferred to v0.2.0 ([#1095](https://github.com/MGYamada/Vastitas/issues/1095)). A deferred dimension keeps all its mandatory claims and links a deferred issue. Each of its outstanding claims names an owning issue that is deferred and that the dimension links |
| `check_midir_coverage.py` | The exact constructor and payload-schema inventory for the Core and storage families, plus the runtime manifest closure. A source addition, removal or signature change requires a reviewed inventory update. Pending rows do not authorize lowering; `--require-complete`, which CI runs, rejects them. Each row is pending, admitted, registry, carried, held, unreachable, erased or excluded. An admitted row names its registered opcode, lowering theorem and fixtures; a registry row cites the theorem that closes its MidIR declaration; a carried row names the row whose payload holds it and the compiled theorem that this carrier's lowering accepts it; a held row names the MidIR place that holds its declaration verbatim and that place's theorem; an unreachable row's declaration lies outside the type closure of the checked input and of MidIR; an erased row's declaration lies inside the first, outside the second, and no definition of the lowering, private helpers included, names it; an excluded row keeps its compiled opcode and theorem and cites the theorem that no checked public input reaches it. The same check reads the closed MidIR registry in `config/midir-registry.json`: one versioned entry for each opcode, terminator, storage call and nominal storage operation, with its checked theorems, and the closure theorem of each MidIR declaration. The generated interface covers the registered symbols, including GEMM and diagonal pairing. `--check-lowerings` also compares the admitted and excluded mappings, the carried rows, the held, unreachable and erased rows, the exclusions and the registry with the compiled Lean registry and its type closures. `tests/midir_coverage.lean` dumps the fixtures of the admitted rows and checks that they use every opcode of each row. A storage constructor admitted with `storage.statement.v1` or `storage.shaped.v1` must also occur in the constructor census of one of its fixtures |
| `check_primitive_table.py` | The primitive tables of the kernel and the frontend, as described below |
| `unittest discover -s scripts` | The tests of the checkers and of the [reference models](../appendix/reference-models.md), among them `test_fixture_is_current` of `test_frame_reference.py`, which compares `tests/fixtures/frames.json` with the frame model |
| `lake build cli.Tests` | CLI argument combinations, host requests, the generated proof modules of the programs in `tests/fixtures/verification`, the audit of proof exports and the frontend's file boundaries, scopes, spans, manifests, exact literals and wire size limit |
| `lake build libraryProofs` | UTF-8 proofs and examples in `stdlib/proofs/` and the standard stream model and its tests in `monad/proofs/` |
| `check_conformance_corpus.py --run` | Checks every example in `examples/corpus.toml`. For each case with expected output it builds the executable and compares the exit status and both streams. For each rejected input it compares the first diagnostic code |
| `package_source.py` | Creates an archive from named build inputs and Git-listed sources. CI unpacks it into a fresh directory with a space in its name and builds the CLI, kernel and integration tests |
| `measure_cli_profiles.py` | On the Linux and macOS Lake source jobs, compare `vastitas-check` with `vastitas`, both built from one source archive. Both must report the same parse error on inputs of 250 kB, 1 MB and 4 MB. `cli-profiles.json` records three elapsed times per compiler after a warmup. CI then changes the help text in the temporary copy, rebuilds, and checks the rebuilt compiler before and after `lake test` |
| `check_cli_migration.py` | Compares the published v0.1.0 tag with the checkout on both input forms, each with its own kernel. It reads the version from `lakefile.lean`. Keep the comparison for future upgrades. Only the comparisons from v0.1.0 to v0.1.1, v0.1.2, v0.1.3, v0.1.4, v0.1.5, v0.1.6, v0.1.7 and v0.1.8 allow the documented help text changes. The CI artifacts record both commits and versions, elapsed time, maximum resident set size reported by `wait4`, sampled scratch bytes and executable sizes. A single sample cannot establish a performance bound |

`build_stdlib_package.py` generates the standard-library package under the
ignored directory `stdlib/target/package/`. With `--check` it compares that
directory with a fresh build instead of writing it.

The kernel's primitive families
(`lean-kernel/VastitasKernel/IndexedPrimitiveFamilies.lean`) and the frontend's
list `primitives` (`cli/Frontend/Indexed.lean`) name the same operations and
fields. `check_primitive_table.py` builds both modules and fails on
any difference. After a change to the families, change the list to match.

After the build of the compiler, CI also runs two checks against it:

```sh
target/lake/release/vastitas audit-lean tests/fixtures/lean_audit/id_prop.ndjson
python3 -m unittest discover -s scripts -p 'test_diagnostic_reference.py' -v
```

The first runs the `nanoda_bin` of the pinned Lean toolchain on an exported
proof, as [Appendix A](../guide/cli.md) describes. The second runs the
[diagnostics model](../reference/compiler-tools.md#diagnostic-reference)
against the built compiler.

## Library proofs and macro tests

The root Lake package checks these modules separately from the compiler,
kernel and proof oracle.

- `stdlib/proofs/UTF8.lean` defines a well-formed byte sequence as the encoding
  of a list of Unicode scalar values. It proves the inverse equations,
  preservation of concatenation and validity of slices between scalar
  boundaries. `UTF8Rows.lean` proves that the same sequences are exactly
  the concatenations of rows of Unicode Table 3-7.
- `monad/proofs/StdIO.lean` proves the Monad laws for a state model. Each
  execution starts with input bytes, a final EOF or read fault, and a
  sequence of host write responses. The tests check recovery after an
  invalid token, preservation of the destination on failure, output order,
  partial writes and exit status. The model abstracts over allocation,
  physical buffer refills and the lifetime of a loan.
- `lake build cli.Tests` also runs `cli/Frontend/MacroTests.lean`. These tests
  exercise token capture, selection by pattern inclusion, a single expansion
  of a fixed-arity template, format parsing and output parameter selection.
  They pass the resolved macro owner and effect bindings directly.

The native tests in `tests/show.lean` check the
[standard IO entry point](../language/programs.md#standard-io) in flat
and manifest mode. Tests exercise named and inline callbacks, `bind`
across different data types and modules, moves, output order and exit
status. Both kernel checks receive altered targets, continuation paths,
stream parameters and contracts. The model above also covers input and
failure handling beyond these executable forms.

## Proof oracle and axiom audit

The oracle in `lean/` is a separate, proof-only package. The audit reads every
kernel and oracle module, so build every kernel library root, executable and
regression module first. The audit checks that each `.olean` exists, not that
it is current. `check_lean_roots.py` runs before any build and fails on a
kernel or oracle module that no build root of the CI job reaches, since such a
module keeps a stale `.olean` locally and has none in a clean checkout.

```sh
python3 scripts/check_lean_roots.py
lake -d lean-kernel build VastitasKernel VastitasPromotion VastitasPublicTest VastitasStorageTest VastitasAlgebraTest \
  vastitas-kernel storage-native-fixture numerical-native-fixture
bash scripts/check_kernel_regressions.sh
lake -d lean build VastitasOracle
(cd lean && lake env lean -DwarningAsError=true ../scripts/audit_axioms.lean)
(cd lean && lake env lean -DwarningAsError=true ../scripts/check_chain_rule_free.lean)
(cd lean && VASTITAS_SPEC_INPUT=../docs/spec/pins/oracle.json lake env lean -DwarningAsError=true ../scripts/spec_resolve.lean)
bash experiments/iterator_prefix/check_lean.sh
bash scripts/replay_lean.sh lean VastitasOracle
bash scripts/replay_lean.sh lean VastitasKernel
lake -d lean env python3 scripts/check_axiom_audit.py
lake -d lean env python3 scripts/check_spec_lean.py
(cd lean && lake env lean -DwarningAsError=true ../scripts/check_oracle_core.lean)
```

| Command | What it checks |
| --- | --- |
| `check_lean_roots.py` | Every Lean source module of `lean-kernel/` and `lean/` that the audit enumerates is in the import closure of a build root of the job "Lean proofs and axiom audit": a root of a library or executable that the job builds, a module of `check_kernel_regressions.sh`, or a kernel module that the oracle imports. `test_check_lean_roots.py` checks it on fixture trees, an orphaned module among them |
| `audit_axioms.lean` | The axioms and the opaque code of every kernel and oracle module |
| `check_chain_rule_free.lean` | The compiled reverse Core theorems that the specification states without the chain rule reach no chain-rule theorem |
| `spec_resolve.lean` | Each pinned oracle theorem and kernel definition of the specifications: its module, kind, axioms and statement hash |
| `experiments/iterator_prefix/check_lean.sh` | The Lean draft of the iterator-prefix experiment and its axioms |
| `replay_lean.sh` | Every built oracle and kernel module, a module whose name begins with `VastitasOracle` or `VastitasKernel`, replayed with `leanchecker` against its imported environment. The modules of `VastitasPromotion`, `VastitasPublicTest`, `VastitasStorageTest`, `VastitasAlgebraTest` and `Main` are not replayed |
| `check_axiom_audit.py` | The audit itself, on fixture packages that it must reject: its coverage, its provenance rules and substituted code |
| `check_spec_lean.py` | The resolver itself, on fixture claims |
| `check_oracle_core.lean` | The migrated Core proofs, on coordinate spaces, names and positional lists |

The replay is not an independent verifier. It also reads stale `.olean` files
that renamed modules leave in `.lake`, so run it on a clean build. CI sets
`VASTITAS_REPLAY_THREADS=4` for these two replays;
[Memory budget for local verification](#memory-budget-for-local-verification)
gives the setting for a local run.

CI also builds the external axiom auditor `leanprover-community/axiom-audit`
at a pinned commit and runs it on `VastitasOracle` with the allowed axioms
`propext`, `Classical.choice` and `Quot.sound`. At the end of the job it
updates the Lake manifests, runs `check_boundaries.py` again and fails on a
manifest that differs from the committed one:

```sh
lake -d lean update
python3 scripts/check_boundaries.py
git diff --exit-code -- lean/lake-manifest.json lean-kernel/lake-manifest.json
```

No library root imports `VastitasKernel.IndexedDescriptorExample`, the
definitions of the primitive that
[Add an indexed primitive](primitives.md#the-demonstration) demonstrates.
The regression `IndexedDescriptorRegression` and the oracle module
`IndexedDescriptorDemo` import it, so the regression script and the oracle
build both build it before the audit.

## Specifications

`check_spec.py` and `spec_resolve.lean` check the claims of the
[specifications](../specifications.md). After a change to the statement of a
cited theorem, review the change, run
`python3 scripts/check_spec.py --update-statements oracle` (or `bridge`) and
review the diff of the statement pins.

The [compiler IR specification](../spec/compiler-ir.md) defines the planned
LLVM path. Its feasibility experiments run separately from public compiler
acceptance. The no-mathlib CI job measures 1,000 operations in an isolated
SSA model on Linux and macOS, both as one proof and in chunks of 64:

```sh
python3 experiments/compiler_validation/reduction/run.py --operations 1000 --chunk-size 1000
python3 experiments/compiler_validation/reduction/run.py --operations 1000 --chunk-size 64 \
  --output target/compiler-validation/reduction-chunk64.json
python3 -m unittest discover -s experiments/compiler_validation/reduction -p 'test_*.py'
python3 -m unittest discover -s experiments/compiler_validation/llvm -p 'test_*.py'
```

The reduction report separates elaboration, official replay, export and
nanoda checks, with elapsed time and peak child memory for each. This model
does not establish production MidIR, authenticated Fast-mode acceptance or
LLVM-byte correspondence. Run it without another heavy Lean process.

The opt-in LLVM experiment requires explicit development prefixes for LLVM
23.1.4, Lean 4.35.0 and sequential LP64 OpenBLAS 0.3.34. Its
`experiments/compiler_validation/llvm/README.md` gives the invocation and
foreign premises. It exercises the pinned in-process LLVM API, Lean runtime
calls, four GEMM ABIs, byte mutation rejection and target/layout checks. Its
comparison with `Lean.Compiler.IR.EmitLLVM` records unavailable upstream
fragments as coverage gaps. These checks qualify a hand-authored fixture on
the measured host, not a release distribution or a compiler proof.

The numerical harness checks 28 fixtures through the public frontend and
independent checker. With `--prefix /path/to/openblas-0.3.34`,
`python3 scripts/check_numerical_harness.py` also builds and runs all of them:
24 programs with fixed layouts and four whose dimensions are values of the run.
It measures no performance.

## Frames and physical dimensions

A change to the frame runtime, to the frame or physical-dimension checks, to
the frame primitives or to `nature::dimension` runs these checks besides the
ones above:

```sh
python3 scripts/frame_reference.py --check
bash scripts/check_kernel_regressions.sh
bash scripts/check_indexed_native.sh
lake test -- --file frame_primitives --file frame_dimension_declarations \
  --file nature_dimension --file stdlib_frames --file emit_golden --file protocol_shape \
  --file frames_dimensions --file examples --file packages --file frame_limits \
  --file nature_limits
python3 scripts/check_boundaries.py
python3 -m unittest discover -s scripts -p 'test_check_boundaries.py'
```

| Command | What it checks |
| --- | --- |
| `frame_reference.py --check` | The fixture `tests/fixtures/frames.json` is what the exact Python model of frames in the plane computes. `--write` regenerates it; review its diff |
| `check_kernel_regressions.sh` | Among its modules, `FrameRuntimeRegression` (the runtime on frames of the plane and of the point), `FrameDeclarationRegression` (frame declarations through the decoders, the source checker and the declaration audit), `NatureRegression` (the declarations of `nature::dimension` likewise), `FrameRegression` (the frame bindings through the checker, the Core semantics, erasure, code generation and the decoder) and `VastitasAlgebraTest.FrameReferenceRegression` (the runtime against the fixture of the reference model) |
| `check_indexed_native.sh` | The native fixture `frame_programs`, which links the frame runtime with the smooth and algebra runtimes and exits with status 42 |
| The files of `lake test` | The frame primitives through the public path and forged wire records; the frame and physical-dimension declarations and their protocol; `nature::dimension` and `std::geometry::frame` from path packages, with their public names and the byte identity of generated code without nature declarations; the LLVM modules of the frame primitives; the unknown fields of every frame and physical-dimension record; the acceptance program `frames-and-dimensions` with its mutations, older protocols and forged records; the book packages and rejected packages of frames and dimensions; modules that take the name of a geometric operation |
| `check_boundaries.py` and its tests | No `std` manifest depends on `nature`, and `nature` depends on nothing outside `std` and `nature` |

`scripts/test_frame_reference.py` tests the laws of the model itself:
adequacy, the transition laws, pairing invariance, the map arrays in two
frame pairs, the chain rule in frames and Gram transport. The model takes its
map arrays from the Jacobian, unlike the kernel, which takes them from runs
of the reverse pass.

## Mathematical bridge

The bridge in `lean-bridge/` is a separate package. It depends on the pinned
Mathlib and, one way, on the kernel and the oracle. Its workflow runs for a change to the bridge, to the kernel or oracle sources
that the bridge reads, or to the scripts below. For such a change run:

```sh
python3 scripts/check_boundaries.py
python3 -m unittest discover -s scripts -p 'test_check_boundaries.py'
(cd lean-bridge && lake exe cache get <modules>)
(cd lean-bridge && lake build)
(cd lean-bridge && lake env lean Audit.lean)
(cd lean-bridge && VASTITAS_SPEC_INPUT=../docs/spec/pins/bridge.json lake env lean -DwarningAsError=true ../scripts/spec_resolve.lean)
bash scripts/replay_lean.sh lean-bridge -v VastitasBridge
```

`lake exe cache get` fetches the Mathlib cache before the build. `<modules>`
is the list of Mathlib modules in the step "Fetch only the required Mathlib
cache" of the
[bridge workflow](https://github.com/MGYamada/Vastitas/blob/main/.github/workflows/lean-bridge.yml).
`Audit.lean` audits every bridge declaration and its transitive axioms. CI
sets `LEAN_NUM_THREADS=2` for the job and `VASTITAS_REPLAY_THREADS=2` for the
replay. At its end the job runs
`check_boundaries.py` again and fails on a Lake manifest that differs from the
committed one. Each of the last four commands is a heavy check: read
[Memory budget for local verification](#memory-budget-for-local-verification)
first.

## Numerical adapters

The numerical checks need the pinned sequential LP64 OpenBLAS 0.3.34.
`<prefix>` is the directory of that installation and `<output>` a directory
for the records of the C baselines.

```sh
python3 scripts/build_openblas.py --prefix <prefix> --jobs 4
python3 scripts/check_gemm_native.py --prefix <prefix>
python3 scripts/check_plain_c_baselines.py --prefix <prefix> --output <output> --no-leak-sanitizer
lake -d lean-kernel build storage-native-fixture numerical-native-fixture
python3 scripts/check_gemm_checked.py --prefix <prefix>
OPENBLAS_NUM_THREADS=1 VASTITAS_TEST_OPENBLAS_PREFIX=<prefix> \
  lake test -- --file examples --file numerical_source --file tensor_source --file tree_source \
  --file cached_packing --file diagonal_metrics --file runtime_shape_source \
  --file indexed_definition_source --ignored
```

These are the commands of the macOS job. The Linux job differs in four
places:

- `build_openblas.py` takes `--target HASWELL`, a supported CPU target;
- `check_gemm_native.py` takes `--valgrind`;
- `check_plain_c_baselines.py` takes `--valgrind` in place of
  `--no-leak-sanitizer`;
- the `lake test` step sets `VASTITAS_TEST_NATIVE_CC=cc`.

| Command | What it checks |
| --- | --- |
| `check_gemm_native.py` | The generated GEMM adapter under ASan, its ABI, the absence of contracted arithmetic in its object and, with `--valgrind`, uninitialized memory |
| `check_float_kernels.py` | Generated real and complex quotients, inverses, diagonal scale and adjoint at both widths, including an instruction check for contraction in the quotient object |
| `check_dot_kernel.py` | Fixed-order scalar GEMM results against the Lean model in all four representations |
| `check_plain_c_baselines.py` | The standalone C baselines: their output, their cost records and their cleanup after a failure. It is no performance acceptance |
| `check_gemm_checked.py` | The LLVM modules of the checked GEMM fixtures with the numerical runtime: exact bits, counters, rejected calls and the cleanup after a failure |
| `lake test -- … --ignored` | The tests that build and run programs with a matrix product, among them the numerical packages of this book in `--file examples` |

The `[measure-runtime]` marker in a pull request description also selects the
four GEMM and two contraction-tree comparisons with C on both hosts in
`llvm-linux.yml`. The `[measure-performance]` marker includes the same six
workloads in the full performance suite.

Between these steps the job calibrates three observations of the Lean
allocator, without timing: `experiments/stock_allocation_capabilities`,
`experiments/lean_allocation_diagnostic` and
`experiments/lean_allocation_lifetimes`. Each has a `run.py` and a
`verify.py`, and the workflow gives their arguments.

## Experiment harnesses

The first job of `ci.yml` also runs the tests of the
experiment harnesses and verifies one retained record:

```sh
python3 -m unittest discover -s experiments/source_workspace -p test_fetch.py
python3 -m unittest discover -s experiments/contraction_trees -p 'test_*.py'
python3 -m unittest discover -s experiments/allocation_audit -p 'test_*.py'
python3 -m unittest discover -s experiments/stock_allocation_capabilities -p 'test_*.py'
python3 -m unittest discover -s experiments/lean_allocation_diagnostic -p 'test_*.py'
python3 -m unittest discover -s experiments/lean_allocation_lifetimes -p 'test_*.py'
python3 -m unittest discover -s experiments/runtime_shapes -p 'test_*.py'
python3 -m unittest discover -s experiments/iterator_prefix -p 'test_*.py'
python3 experiments/allocation_audit/verify.py experiments/allocation_audit/results/2026-11-01-macos-production/evidence.zip
```

## Pinned generated code

`tests/emit_golden.lean` compares the LLVM module that the kernel prints for each
of a fixed set of packages with a file `tests/fixtures/emit/*.ll`. The modules
have one fixed target. Together those packages declare every wire primitive and
lower each one from an entry point. The test asserts both: the modules call the
runtime operation of each primitive that their packages declare. A
change to code generation must regenerate the fixtures and review their diff:

```sh
VASTITAS_UPDATE_EMIT_FIXTURES=1 lake test -- --file emit_golden
```

When `CI` is set, the test fails instead of regenerating the fixtures.
Regenerate them locally and commit them.

The frame primitives have a package of their own,
`tests/emit_corpus/frame-primitives/`, which `FRAME_CASES` of the same file
lists with its fixture `tests/fixtures/emit/frame-primitives.ll`.
`frame_programs_match_the_emit_fixtures` compares its module and checks
that the package declares all thirteen frame operations and that the
module calls the operation of each. `llvm_modules_match_the_emit_fixtures`
counts the frame package among the packages that together declare every
wire primitive. The command above regenerates both groups of fixtures; to
regenerate the frame fixture alone, name its test:

```sh
VASTITAS_UPDATE_EMIT_FIXTURES=1 lake test -- --file emit_golden frame_programs_match_the_emit_fixtures
```

`scripts/capture_emit.py` records what the compiler emits for every example.
Its cases are the single-file programs under `examples/`, among them the
rejected programs of the book, and every package manifest under `examples/`,
`stdlib/` and `tests/emit_corpus/`. For each case it records the wire request,
the `check` and `llvm-build` responses and any checked LLVM assembly. For a rejected
program or package of the book that the frontend rejects, it records the
diagnostics alone, because the frontend sends no request. `--compare` reports every byte that differs from an earlier capture.
A change that promises identical generated code, diagnostics or wire format
runs the script before and after, each time with the binaries of that tree:

```sh
python3 scripts/capture_emit.py --out <before> --kernel-fixtures
python3 scripts/capture_emit.py --out <after> --kernel-fixtures --compare <before>
```

CI does not run the capture.

The packages under `tests/emit_corpus/rejected/` reach the kernel and are
rejected there, so the capture also records the diagnostics of rejected
primitive calls. `tests/rejected_diagnostics.lean` pins those diagnostics in
every run of `lake test`. It checks that the frontend accepts each package,
runs `check` on it with the kernel and compares the exit code, the standard
output and the standard error with `tests/fixtures/rejected/<package>.txt`,
in the format of the capture's `cli.txt`. It fails on an expectation without
its package. A change to such a diagnostic must regenerate the expectations
and review their diff:

```sh
VASTITAS_UPDATE_REJECTED_FIXTURES=1 lake test -- --file rejected_diagnostics
```

As for the emit fixtures, the test refuses to regenerate when `CI` is set.

## Names in diagnostics

The kernel checks the headers of the declarations of a program under internal
symbols. A symbol encodes the source label of the declaring package,
`name@version/Vastitas.toml`, as decimal character codes. A message names a declaration by its name or its path
([Names and text in diagnostics](../language/diagnostics.md#names-and-text-in-diagnostics)),
so no message may
hold such a symbol. `assert_source_names` in `tests/common/Diagnostics.lean` fails on a
message that holds one, or a run of eight or more decimal numbers joined by
`_`. Every rejection that a test checks through `expect_code`,
`assert_first_code`, `assert_rejected` or `assert_wire_rejected` passes it. So
do the packages of the rejected corpus and the recorded rejections of the book.
`tests/diagnostic_names.lean` pins the message text of the dispatch and edit
diagnostics that name a declaration of a package.

## Memory budget for local verification

Run the heavy checks one at a time, and not while another process builds
Lean. A heavy check is the bridge build, `Audit.lean`, the bridge
specification resolver, `check_spec.py --update-statements`, a `leanchecker`
replay, `audit_axioms.lean`, or `scripts/check_axiom_audit.py`.

Always replay through `scripts/replay_lean.sh`. Do not call `leanchecker`
directly:

- `leanchecker` replays each target module as a separate task. Each task loads
  the whole import environment of its module.
- Lean runs the tasks on its worker pool. The pool has `LEAN_NUM_THREADS`
  threads, or one per core when the variable is unset.
- For bridge modules, each concurrent task holds its own copy of the imported
  Mathlib environment. On a 10-core machine an unset thread count therefore
  exhausts memory.
- `leanchecker` treats every argument that starts with `-` as a flag, so
  `leanchecker --help` names no module. Without a module, and outside a Lake
  package directory, it replays every module on its search path.

The script sets `LEAN_NUM_THREADS` from `VASTITAS_REPLAY_THREADS`, which
defaults to 1. It requires explicit module names, accepts only `-v` as a flag,
and reports a failed or killed replay as not verified.

The script runs the replay under `/usr/bin/time`, which reports the wall time
and the peak resident set size. `VASTITAS_REPLAY_TIME` names another timer,
and an empty value turns the timer off. The exit status of the script is the
one that `leanchecker` records. A timer that fails, such as `time -l` in a
macOS sandbox that denies `sysctl kern.clockrate`, therefore changes no
result. When `leanchecker` records no status, the replay is not verified.

```sh
bash scripts/replay_lean.sh lean-bridge -v VastitasBridge
```

The bridge replay was measured on 4 November 2026 with
`scripts/replay_lean.sh`'s settings. It ran on macOS arm64 with 16 GiB of
memory and Lean 4.35.0, against the Stage 3 S2 bridge. The default case was
stopped by a memory watchdog.

| `LEAN_NUM_THREADS` | Result | Wall time | Peak RSS |
| --- | --- | --- | --- |
| 1 | passed | 50 s | 2.65 GiB |
| 2 (the bridge CI setting) | passed | 38 s | 3.77 GiB |
| unset (10 workers) | killed after 7 s, when free memory fell below 25% | — | more than 6 GiB system-wide |

Other peaks on the same machine:

- `lake env lean Audit.lean` in `lean-bridge/`: about 3.4 GiB.
- `audit_axioms.lean`: about 4 GiB.
- Building one bridge module that imports Mathlib analysis: about 2.3 GiB.

Keep the sum of concurrent heavy checks below the free memory. With 16 GiB,
that means one heavy check at a time. This resolves
[#600](https://github.com/MGYamada/Vastitas/issues/600), where three
replays and audits ran at once.

## What CI runs

The workflows are in
[`.github/workflows/`](https://github.com/MGYamada/Vastitas/tree/main/.github/workflows).
The table names each job as its workflow does. In a job name, "host" stands
for the runner image of the job's matrix. The job of the documentation
workflow has no name, so the table gives its identifier.

| Workflow | Job | Hosts | Runs |
| --- | --- | --- | --- |
| CI, `ci.yml` | Repository checks | Linux | `check_docs.py`, `check_primitive_table.py`, `check_spec.py`, `lake build cli.Tests`, `lake build libraryProofs`, the Python tests under `scripts/`, `check_boundaries.py`, the [experiment harnesses](#experiment-harnesses), and the generation and `--check` of the standard-library package |
| CI, `ci.yml` | Lake source distribution (host) | Linux and macOS | Build the unpacked sources with Lake, compile the integration tests and compare the CLI and generated programs with v0.1.0 |
| CI, `ci.yml` | Native compiler (ubuntu-latest, no mathlib) | Linux | The root Lake build, `check_boundaries.py` with the directory `lean/` absent, the four isolated 20,000-function watchdog cases, the boxed LLVM integer libraries and hosted executables against Lean-generated controls, the three regression scripts, `lake test`, `audit-lean`, `check_resource_cleanup.py` and the diagnostics model against the built compiler |
| CI, `ci.yml` | Native compiler (macos-latest, no mathlib) | macOS | The root Lake build, the dependency boundary with `lean/` absent, the same four watchdog cases, flat request replay and scope scaling, and the tests of processes, proof workers, the file system and the build identity. It also compares the kinds of the Darwin error numbers with the pinned Rust ([File IO](#file-io)). Both native jobs retain the 1,000-operation reduction measurements. |
| CI, `ci.yml` | Optional GEMM adapter (host, OpenBLAS 0.3.34) | Linux and macOS | Both hosts run the full public numerical suite, the adapters, checked schedules and native cleanup. Linux also runs the standalone C baselines and numerical experiment harness on every pull request. macOS runs those two steps on main pushes and manual runs. [Numerical adapters](#numerical-adapters) |
| CI, `ci.yml` | Compiler proofs (Linux, suite) | Linux | Five suites prove in Official and Fast mode on every pull request. `assembly` runs the selected and default Boolean methods, the signed literal and the code-size capacity test. `inputs` runs the boxed-program substitutions, one boxed program through the public CLI, manifest tracing, packages at two locations, trigger scans, a std-dependent package and the scan budget. `finite` runs the S3 and closure Monad programs, a large finite table and forged finite subjects. `storage` runs the storage programs, a complex cell transfer and forged storage subjects. `numerical` runs the four identity realizations with the standard library and a request that fills the scan budget. Pushes to main and manual runs add the full assembly suite, the LLVM corpus, library and manifest revisions, and the 16 MiB and 64 MiB input limits. |
| CI, `ci.yml` | Public compiler proof qualification (ubuntu-latest) | Linux | Combines the logs of the Linux proof suites and fails unless every suite passed |
| macOS compiler proofs, `proofs-macos.yml` | Public compiler proof qualification (macos-latest), Storage compiler proofs (macos-latest) and Numerical compiler proofs (macos-latest) | macOS | Every Monday and on manual runs, not on pull requests: both Boolean methods, the public CLI, manifest, location and trigger-scan tests, the std-dependent package, the scan budget, the finite and storage programs, the four identity realizations and a request that fills the scan budget in both modes. The large finite tables have 16 × 16 rows there and up to 22 × 22 on Linux, because the macOS runner has 7 GB of memory |
| CI, `ci.yml` | Lean proofs and axiom audit | Linux | The commands of [Proof oracle and axiom audit](#proof-oracle-and-axiom-audit), without Mathlib |
| LLVM native qualification, `llvm-linux.yml` | Public LLVM compiler tests | Linux x86-64 | Every pull request and push to `main` runs the native regression suites, including ignored tests for numerical programs and tensor packing. |
| LLVM native qualification, `llvm-linux.yml` | Public LLVM proof modes | Linux x86-64 | Every pull request and push to `main` runs the tests of the verification modes that need LLVM. Both modes prove the linked bytes of a boxed and a finite program before the build installs them, and replay output calls and represented scalars. |
| LLVM native qualification, `llvm-linux.yml` | LLVM 23.1.4 static ABI and public integer programs (host) | Linux x86-64 and macOS arm64 | Both check the pinned LLVM and runtime ABI, four OpenBLAS representations, object handoff and Lean controls. macOS runs the tests of executable replacement, boxed integers, indexed primitives, folded storage returns, Kleisli calls and four-representation GEMM. |
| Mathematical bridge, `lean-bridge.yml` | Daleckii–Krein proof and axiom audit | Linux | The commands of [Mathematical bridge](#mathematical-bridge) |
| File I/O qualification, `file-io.yml` | Rust comparison, Valgrind and C measurements (Linux x86-64) | Linux x86-64 | [File IO](#file-io) on matching pushes and manual runs |
| Documentation book, `documentation.yml` | `book` | Linux | `mdbook build` with the pinned release and `scripts/check_book.py` |

On both hosts, `lake test -- --file flat_frontend --file package_frontend --file resolver_scaling --file package_scaling`
compares `check` and `build` with a recorded v0.1.2 request of a flat unit, a
recorded v0.1.3 request of a package and their function revisions,
replays the bytes through the kernel and tests invalid edits.
`package_frontend` also compares the requests and diagnostics of 497 small
packages with the recorded ones of v0.1.3. `resolver_scaling`
times the frontend alone on 90,000 plain bindings and 90,000 bindings that
open nested scopes. It includes encoding the request in each measurement.
`package_scaling` reads manifests and modules of growing size, and fails when
four times the input takes eight times as long.

`lake test` without options checks four call-graph shapes at 128 functions. The native CI job runs
the same four shapes once at 20,000 functions on each host, under the 60-second kernel watchdog.
To run the full-size cases alone, use
`lake test -- --file compiler kernel_checks_twenty_thousand_functions_within_the_watchdog --ignored --exact --test-threads 1`.
The scale harness compares the standalone frontend's bytes with the
captured CLI request in 16 KiB chunks, then passes the unchanged file to
the kernel. The tests also exercise a chain across 8,192 input files and
locate a missing call in the last library.

Select the `distribution` input on the manual LLVM native qualification
workflow to build native installation archives. It uses the pinned LLVM
SDK and the same host kernel and OpenBLAS setup. The distribution check
requires [Ubuntu 24.04 x86-64 with glibc 2.39 or macOS 15 arm64](../guide/installation.md#use-a-native-qualification-archive).
It checks the Mach-O deployment target against the spawn imports on macOS.
Each runner extracts its
archive at a different path and disables network access for the installed
compiler. It checks a source file, runs nanoda on a supplied export, and
builds and runs a boxed integer program. A package outside the installation
depends on its three libraries by path, and its executable must print the
value of a standard-library call. The check runs pure and numerical programs through LLVM, with and
without the compatibility flag `--llvm-preview`. It also tests a missing component and preservation of an
earlier executable after a failed build. Successful runs retain the archive
and its SHA-256 checksum for seven days.

Compiler-proof measurements and LLVM corpus replays share one
[proof-worker slot](../internals/driver.md#locks) per account.
The per-worker deadline begins after the slot becomes available.
The boxed proof regression creates its first certificate once. Each verifier rebuilds its authority
and checks the entire export. The regression removes intermediate exports after their last consumer.

For S3 and the closure Monad, the Linux `finite` suite records each replay
in the test log. The absolute targets leave room for a 20% slowdown.
That gives `nanoda` 100 seconds against its 120-second deadline and
`leanchecker` 200 seconds against its 240-second deadline. The test reports
the program, worker, elapsed time and margin ([#1073](https://github.com/MGYamada/Vastitas/issues/1073)).
A Fast replay above 100 seconds is compared with the other phases of the
same proof. In 47 replays of these two programs, on fast and slow runners,
`nanoda` took 0.36 to 0.50 of their time
([#1307](https://github.com/MGYamada/Vastitas/issues/1307)). A ratio up to
0.50 gives a slow runner message. A larger ratio fails the test. This
comparison detects growth relative to the other phases and cannot separate
costs shared by all of them.
The 120-second worker deadline still applies. The Linux proof jobs set
`GLIBC_TUNABLES=glibc.malloc.hugetlb=1`, which asks for huge pages for the
memory of `nanoda`. On six hosted runners the median replay time fell by 13%
([measurement](https://github.com/MGYamada/Vastitas/actions/runs/52880134356)).

The `assembly` suite grows flat programs through 256 functions and a
single function through 256 additions. Run the larger reference test with
`lake test -- --file verification_modes flat_programs_prove_beyond_the_original_module_capacity --ignored --exact --test-threads 1`.
It measures 520 and 780 one-line functions and 22 functions of 48 additions
each. A separate `main` reaches every function. One run visits all 520
functions in one tree. The 780-function module has two trees of 390
functions. Both appear in the checked LLVM, and the entry runs the second
only on a wrong sum. Running all 780 functions in a single composition
exceeded the memory limit in the Lean proof of the entry result on macOS
arm64. The 22-function case uses a chain of calls. Every worker, including
both whole-export replays, must stay within 120 seconds and 6 GiB on the
reference host.
The test compares the certificate, LLVM and revision hashes between modes.
These are measured cases. The source size alone cannot predict proof cost.

- `ci.yml` and the documentation workflow run on pull requests, on pushes to
  `main` and on manual dispatch. A push to the branch of a pull request is
  checked once, through its `pull_request` run. The bridge workflow runs on
  pushes to `main` and pull requests that touch its paths, and on manual dispatch.
- In `ci.yml` and the bridge workflow, a later run for the same event and
  branch or pull request cancels the earlier one. Push runs and pull-request
  runs do not cancel each other.
- The workflows pin the revisions of their actions. `rust-toolchain.toml`
  supplies the Rust channel to the shared setup action, for the jobs that build
  the connection to LLVM. Every Lean package pins Lean v4.35.0. `ci.yml` and
  the OpenBLAS and experiment workflows share `.github/actions/setup-python/action.yml`,
  which pins Python to 3.15.2 and runs the loader check. The bridge workflow and the documentation workflow have no
  `setup-python` step: `check_boundaries.py` and `check_book.py` run there
  with the Python of the runner.
- Jobs that need Lean use the shared `.github/actions/setup-elan` action.
  It checks the SHA-256 of the elan 4.2.4 archive before running its installer.
- `scripts/check_ci_python.sh` checks Python without the extra loader path of
  `setup-python` before the native calibration. Another loader override is an
  error.
- A checkout does not persist its credentials.
- The numerical-adapter job and the public GEMM, tensor-packing and
  contraction-tree experiments use the same OpenBLAS setup action. Its cache
  key identifies the runner image, architecture, CPU profile and build recipe.
  The three experiments use `.github/actions/run-numerical-experiment/action.yml`
  for sampling. Smoke takes six samples at a target of 0.1 ms and full takes
  twelve samples at a target of 5 ms.
  On a miss it builds the checksum-pinned source in `$RUNNER_TEMP/vastitas-openblas`.
- The observations of OpenBLAS packing and workspace, and the smoke runs of
  the GEMM, tensor-packing and contraction-tree experiments, have workflows of
  their own. They run on pushes to `main` that touch their inputs and on
  manual dispatch. Pull requests skip these four heavy jobs. Before merging
  compiler build or code generation changes, a maintainer can select the reviewed
  branch in **Actions → Run workflow** for `public-gemm-experiment.yml`,
  `tensor-packing-experiment.yml`, `contraction-tree-experiment.yml` and
  `openblas-workspace.yml`. A fork-only branch needs a maintainer to make
  the reviewed revision available in the repository first.
  Each workflow runs `lake build` with the pinned SDK and passes
  `target/lake/release/vastitas` to the experiment. Before sampling,
  `scripts/check_llvm_host.py` checks an input hard link, compares the
  linker's LLVM file with the checked bytes at the same target, and runs
  the executable. The source distribution job runs it on both hosts.
  The independent `check-entry` and `llvm-build` calls must agree on the
  kernel build identity. Replay checks the target, layout and bytes captured
  at the public link step. The OpenBLAS
  observation records native arena and backend costs separately from the
  historical Lean allocator observations.

The oracle manifest contains only the local kernel, and Mathlib and its
transitive packages are forbidden in the kernel and in the oracle. This build boundary
preserves the separate mathematical-definition alignment principle in
[ADR 0001](../adr/0001-mathematics-first-stdlib.md#9-mathematical-alignment-and-oracle-dependency-independence).

## File IO

Use the pinned Rust toolchain for the reference runs. After building the
compiler and kernel, run these commands on macOS arm64 or Linux x86-64.

```sh
lake test -- --file file_io --include-ignored --test-threads 1
lake test -- --file stdio --file stdlib --test-threads 1
python3 scripts/benchmark_file_io.py --rounds 16 --output target/file-io.json \
  --evidence target/file-io-evidence
```

`tests/file_io.lean` runs the public checker, native checker, compiler
and executable. It also changes the token table and the package identity
sent to the independent kernel. The comparison tests generate calls in
both languages from the same operations. Each pair starts in separate
directories with identical inputs. The tests compare file contents, byte
counts, logical positions and errors. They include all 64 combinations
of the six `OpenOptions` flags for both an existing and a missing file.
They leave out the destination after a failed `read_exact` and the
amount of read-ahead. The tests use the operating system of the current
host for both programs.

The numbers of host errors differ between the two systems: Darwin has 45
and 102 for an unsupported operation, and Linux has 95 for both. The
comparison of error kinds with Rust therefore runs on both. The Linux job of
`file-io.yml` runs it with the other ignored tests, and the macOS job of
`ci.yml` runs it alone. For Darwin 45 the test requires `Unsupported` from
the runtime and accepts two answers from Rust: the pinned Rust 1.99.1 gives
the number no stable kind, and Rust 1.100 gives it `Unsupported`.

On Linux, set `VASTITAS_FILE_IO_VALGRIND=1` for the first command and add
`--valgrind` to the Python command. Memcheck runs the transfer fault test
and the two native programs on empty and 131073-byte inputs. A control
starts the same runtime and exits without opening files. An invalid
access, a definite or indirect leak, or an increase over the control in
open descriptors or possibly lost bytes fails the run. The report keeps
the raw counts, including the runtime's own memory. The fault test links
the checked program with a copy of the runtime in which the test supplies
`open`, `read`, `write` and `close`. It checks interruptions, short
transfers, lack of progress, partial failure and one close per successful
open across moves, early returns and loop exits. A separate test reads
named pipes through both whole-file and buffered calls. The checker also
receives progressively more short byte borrows up to its 4096-slot limit
and one beyond it.

The benchmark compares two workloads with `cc -O3` on the same regular
files. One reads and writes the whole file. The other copies in 64 KiB
blocks and explicitly flushes the writer. Input sizes include zero,
both sides of 8 KiB and 64 KiB, 1 MiB, 64 MiB plus one byte and 128 MiB.
A fixed seed produces different bytes in successive blocks. The programs
alternate order. Timing includes startup and IO. The script also measures
startup alone and checks every output byte after each run. The JSON
records the raw times, range, median, ratio of medians and peak resident
memory from a separate run of each executable. Each of the 16 rounds
pairs one run of each program. The `paired` field gives the median **of
the ratios** and its 95% bootstrap interval over 5,000 resamples of the
pairs with seed 753. It is absent as a measurement (`null`) below 12
pairs or if a time is below the clock resolution. For short calls use
the median time difference, `median_delta_ms`. These measurements follow
the [sampling convention](../storage-ownership.md#performance-evidence-and-acceptance).
File transfers have no release acceptance threshold.

The `api` rows use a separate caller with two monotonic clock readings.
For whole files the interval starts just before `fs::read` opens the
input and ends as `fs::write` returns. For copies the descriptors and
buffers are ready before the first reading. The second reading follows
the writer's explicit flush. The C comparator uses the same intervals.
The timed Vastitas caller links the original runtime object. The full
process measurement uses the unmodified executable.

The Linux job uploads `file-io-linux-x86-64`. The JSON identifies the
source revision, CPU, toolchain, implementation flags, sample order,
input generator, hashes of the emitted code and linked binaries.
`--evidence` also saves the fixture sources and generated LLVM modules.

Separate instrumented runs count direct allocation requests and explicit
memory copies in each implementation. They omit allocator internals,
system calls and copies inside linked libraries. The script checks that
the requested allocation bytes for a buffered copy stay constant as the
input grows. The C program uses one allocation. The generated program
also pays for file state, byte buffers and values such as `Result`.
Startup, host load and the file cache affect the elapsed times. There is
no time threshold. See [what these checks establish](../verification.md#token-replay-and-io).

## Integer input

Run `lake test -- --file stdio` to check entry points, native streams and
the token table sent to the kernel. The transfer test links the same
runtime with replacement host reads and writes. They transfer one byte
at a time, alternate with interruptions and can fail midway through a
scalar, a batch, an invalid token or a buffered write. After a read fault,
the test counts host calls and compares the previous destination bytes.

After `lake build`, run `python3 scripts/benchmark_stdio.py` on a quiet
macOS or Linux host. The command checks and builds
`tests/fixtures/stdio-input/batch.vast` with `--dep monad=./monad` and
compiles an independent C reader with `cc -O3`. It generates the same
regular file for both executables. Sizes range from zero to one million
signed integers, including the endpoints of `I64`. Each executable reads
the count, constructs an owned vector, prints its length and two ends
and prints the next token. A separate untimed ABI check compares every
element with the generator under both single and bulk reads. It checks
`I64` on the timed data and `Int` on a second data set that cubes the
signed endpoints in each block of 8192 values. Both checks compare exact
integers, read the trailing token and require EOF. The
[IO tests](../verification.md#token-replay-and-io) cover invalid inputs.

The table reports input bytes, median milliseconds over alternating runs
including startup and IO, the ratio of these medians and peak resident
memory in MiB from a separate run of each program. The C comparison
assumes the generated ASCII records. It does not handle Unicode or
arbitrary precision. Platform load and file cache state can affect the
measurements. There is no pass threshold.

The native reader has a 64 KiB byte window. A complete short decimal
with an ASCII separator can be taken directly from that window. Other
tokens use the Unicode decoder and reusable scratch string. A borrowed
token shares the validated storage. A destination read copies validated
bytes only on success, reusing exclusive space when it fits. `Vec<I64>`
owns contiguous eight-byte elements. It initially reserves at most 4096
elements. Growing it copies the initialized prefix into a buffer of up to
four times the previous capacity, capped at the requested count. A failed
batch releases its private buffer. `Vec<Int>` uses a Lean object array
and may allocate an arbitrary precision value per element. Neither result
borrows the input window.
