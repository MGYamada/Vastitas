# Vastitas contributor guidance

## File limits

AGENTS.md/CLAUDE.md must match within **100 lines / 6,000 UTF-8 bytes**.
Only explicit user instruction may raise limits. Rules/links here, specs in docs,
decisions in Issues, fixture results/history in Git. Omit release/publication histories.

## Scope and evidence

- Develop `.vast`; status: [README](README.md), tests,
  [acceptance](docs/stage1-acceptance.md)/[completion](docs/stage1-completion.md).
  Stage 1b is not full Stage 1 completion. Stages 2-5: [delivery records](docs/appendix/history.md).
- [Roadmap](docs/guide/historical-roadmap.md) follows current issues. Separate
  implemented, tested, proved and planned work.
- **Fast like C is the primary goal.** Follow [storage ownership](docs/storage-ownership.md):
  explicit layouts/aliases, destination/scratch reuse, allocation/packing/retention
  costs and equivalent-C measurements. Record gaps; native/BLAS use is insufficient.
- User instructions set scope; authorized work needs no extra approval. No REPL, user-facing interpreter,
  LSP or package manager without scope expansion. Keep AD, solver, physics and broader profiles separate.
- Keep `.env`/`.env.*` ignored and untracked. Use `.env.local` temporarily and
  `.env` for external settings. Load only one, with no fallback.
  Never force-add or copy values (hosts, users, key paths, tokens) into tracked
  files, fixtures, logs, commits, PRs, issues or artifacts. Use placeholders.
  Before commits/PRs check `git check-ignore`, `git ls-files` and staged diffs for environment leaks.

## Architecture and invariants

- Rust frontend/CLI: `src/`. Lean checks the [protocol](docs/protocol.md)
  independently; update both sides/tests together. Generate only from exact checked IR.
- `lean-kernel/` is independent of `lean/` and mathlib; executables use the runtime.
  `lean/` is proof-only; it depends only on the local kernel.
  Pin Lean toolchains together; keep lockfiles. Normal compilation needs no mathlib/OpenBLAS.
- No `sorry`, `admit` or custom unproved axioms. Follow [proof boundaries](docs/verification.md)
  and [stdlib admission](docs/adr/0001-mathematics-first-stdlib.md). State assumptions;
  distinguish checker acceptance, mathematical meaning, floats and native refinement.
- The single wire epoch 10 goes through `ResourceSource.Wire`; versions 2-9 fail closed.
  Preserve full authority/Fn/dispatch composition,
  all-body audits and returned-Core equations. Internal/retired checks cannot replace public acceptance.
- Align canonical package namespaces with directories and `mod.vast`.
  Preserve IDs, owners, visibility and provenance. Imports grant no edit authority;
  separate definition ID/edit ownership. Retain `--lib`/`--manifest-path` compatibility;
  protect manifests/module files from output overwrites.
- Audit unused, nonwinning, out-of-domain and unapplied bodies. Keep signature probes separate from
  executable instances. Preserve capture/shadowing bans, exact Fn targets, recursion rejection and
  4096-key/specialization limits. Dispatch remains finite; expected results never choose call keys.
- Preserve nominal objects/bases/endpoints and scoped unpack identities; dimensions
  grant no identity/authority. Distinguish Scheme/CInfScheme and markers/geometric bases.
  Keep unbounded integers, saturating Nat subtraction, explicit Nat-to-Int and Pair restrictions.
- Keep storage separate from pure Core. Preserve provenance, byte initialization,
  aliases/layouts, suspended reborrows, inside-out returns, branch joins and exact
  source/schedule/native audits. No escaping loans/owners.
- Numerical/tensor operations retain nominal bases, dual/conjugate/metric
  authority, exact receipts and physical preflight before writes. Ports do not
  imply disjoint memory. No implicit conjugation/metric/copy/allocation. Preserve
  packing, versions and invalidation. Keep optional runtimes outside the oracle.
- [Mathlib bridge](docs/daleckii-krein.md) stays outside compiler/oracle dependencies.
  For changes run its build, `Audit.lean`, `scripts/replay_lean.sh` and boundary tests.

## Before editing

Read the [book contracts](docs/SUMMARY.md) and [style guide](docs/development/documentation.md#style-guide).

## Validation

- All verification must scale end to end. Bound worst-case time, peak RAM and temp disk
  by input/output size. Test increasing sizes and supported limits under fixed budgets.
  Separate measurements from proved bounds. Preserve every check across batches and streams.
- Check free RAM and active jobs. Run Lean proofs and checks serially by default.
- Run `python3 scripts/check_docs.py` and `python3 -m unittest discover scripts`. Book
  changes also run `mdbook build` and `python3 scripts/check_book.py`. Add meaningful behavior regressions.
- Rust: `cargo fmt --check`, `cargo clippy --locked --all-targets -- -D warnings`,
  `cargo test --locked --all-targets`. Kernel: `lake -d lean-kernel build`.
  Oracle: `lake -d lean build` and `lake -d lean env lean scripts/audit_axioms.lean`
  (first build every kernel lib, exe and regression it audits).
- Build the kernel before integration tests. Exercise `check`, `build`, executables
  and invalid source/tampered IR. Preserve no-mathlib tests; distinguish public/retired paths.
- Kernel/checker/dispatch/Fn/authority: `bash scripts/check_kernel_regressions.sh`.
  Indexed Core/codegen: `bash scripts/check_indexed_native.sh`.
  Storage lowering/native: `bash scripts/check_storage_native.sh`.
- Specs (`docs/spec/`): `python3 scripts/check_spec.py`. A changed cited Lean statement
  needs `--update-statements oracle|bridge` and a reviewed pin diff.
- GEMM: `python3 scripts/check_gemm_native.py --prefix <prefix>`.
  Checked GEMM/lowering/FFI: `python3 scripts/check_gemm_checked.py --prefix <prefix>`.
  Use pinned sequential LP64 OpenBLAS 0.3.34; Linux also uses `--valgrind`
  with a supported CPU target. Report native tests separately from proofs.
- Report commands run, results and blockers.
