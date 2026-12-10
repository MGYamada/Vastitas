# v0.1.0 performance measurement

This directory times v0.1.0 workloads of the public LLVM preview against
equivalent C. It judges the timings against the declared budgets of
`config/performance-budgets.toml` (#753).

- `verdict.py` loads and validates the budget table. It judges a bulk workload's
  alternating LLVM and C samples, an absolute workload's phase times, and a
  row's verdicts on every declared host. A workload whose C pass (one call of
  the workload on all of its inputs) takes under 1 ms is a tiny call, even when
  a sample repeats the pass: it is recorded and never accepted until #875 sets
  its budget. A row passes only on both hosts.
- `harness.py` builds each workload with the public compiler and times it.
  - `vastitas check --llvm-proof-input` prints the complete module, whose body
    must equal the reviewed corpus module.
  - The qualification adapter passes those bytes to the libLLVM object
    generation of `build --llvm-preview`.
  - One C probe links the LLVM object or the matched C control. Both arms are
    compiled by the pinned Clang 23.1.4 with the same flags and run on one
    thread. Each sample alternates them over 30 pairs after one warm-up pair.
  - The record keeps every phase (checking, checking with emission, object
    generation, compilation, linking, verification and one bulk execution), the
    raw pairs, the runtime call sites of the module, the probe's result counter
    and the peak resident bytes of each arm.
- `records.py` admits a committed record only if it was timed on a declared CI
  host with the pinned LLVM and Clang and its workload sources match the tree.
  Every ratio, interval and verdict must recompute from its raw pairs under the
  current table. `results/HOST/WORKLOAD.json` holds the records.

| Workload | Rows | Library | Bulk pass |
| --- | --- | --- | --- |
| `boxed-arithmetic` | functions, scalar-indexed | `llvm/fixtures/BoxedArithmetic.vast`: saturating `Nat` subtraction, the selected `div` method and `Int` addition on the Lean runtime | 262,144 inputs |
| `s3-composition` | category | `llvm/fixtures/S3Composition.vast`: composition of two S3 arrows | 4,194,304 pairs |

Each workload also records a 64-input pass repeated for timer resolution,
which is a tiny call. Neither library has a storage operation, so neither
copies or packs memory.

The LLVM workflow runs the harness on its Linux x86-64 and macOS arm64 hosts
when the pull request body contains `[measure-performance]`, and retains the
records with its artifacts. A local run needs `--smoke` without Clang 23.1.4;
it checks the results and phases, and its record is not evidence:

```bash
python3 experiments/compiler_validation/performance/harness.py --smoke \
  --frontend target/debug/vastitas --backend LLVM_ADAPTER --clang CLANG \
  --lean-prefix "$(lean --print-prefix)" --output OUT
```
