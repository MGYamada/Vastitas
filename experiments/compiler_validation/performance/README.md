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
- `harness.py` builds each workload with the public compiler and times it. A
  library workload goes through these steps:
  - `vastitas check --llvm-proof-input` prints the complete module, whose body
    must equal the reviewed corpus module.
  - The committed records time the modules that release 0.1.0 printed, which
    `results/modules` keeps. `records.py` compares a record with the module that
    it names.
  - The qualification adapter passes those bytes to the libLLVM object
    generation of `build --llvm-preview`.
  - One C probe links the LLVM object or the matched C control. Both arms are
    compiled by the pinned Clang 23.1.4 with the same flags and run on one
    thread. Each sample alternates them over 60 pairs after three untimed
    warm-up pairs.
  - The record keeps every phase (checking, checking with emission, object
    generation, compilation, linking, verification and one bulk execution), the
    raw pairs, the runtime call sites of the module, the probe's result counter
    and the peak resident bytes of each arm.
- A program workload is a closed storage executable.
  - `storage_gemm.py`, `storage_tree.py` or `storage_reuse.py` writes the
    Vastitas package and the C header of the matching plain-C program,
    `StorageGemm.c`, `StorageTree.c` or `StorageReuse.c`, from the same values.
    Each is generated twice, with the fewer and the more calls on the same
    buffers.
  - The checked module must make exactly the declared allocation, GEMM, pack,
    regroup and copy calls.
  - `vastitas build --llvm-preview` builds each Vastitas program with the
    pinned Clang as its native compiler. The same Clang builds each C program
    with the flags of the build's GEMM adapter. GEMM and tree programs link the
    pinned OpenBLAS in both arms; reuse programs only copy and link no BLAS.
  - Each of the 60 pairs, after three untimed warm-up pairs, runs all four
    executables. It runs both arms with one number of calls, then both with the
    other, so the runs that the process scope compares are adjacent. The arms
    and the numbers of calls alternate from one pair to the next. The more pairs
    and the adjacent runs narrow the interval on a noisy host without changing
    the verdict rule (#1034).
  - The process scope times one whole run with the fewer calls. The reuse scope
    divides the difference between both runs by the extra calls, which removes
    process start, allocation and initialization. If, in any pair, the run with
    more calls is not slower, noise exceeds the extra calls: the per-call cost
    is unresolved and the reuse sample is inconclusive.
  - Both programs check exact dyadic anchors before they exit; any other exit
    status stops the run. The record keeps every run, the declared storage
    effects (allocations, allocated bytes, copied bytes and packed bytes per
    call) and the peak resident bytes of each arm.
  - A program of the resources row also runs each arm once more at both
    numbers of calls, untimed, with `AllocationCounter.c` preloaded
    (`LD_PRELOAD` on Linux, `DYLD_INSERT_LIBRARIES` on macOS). The counter
    observes every allocation that reaches the C library and reports the
    allocations, frees, allocated bytes, peak live bytes and the bytes still
    live at exit, in the host allocator's usable sizes. The allocation verdict
    passes only when no count of either arm depends on the number of calls and
    the LLVM program retains no more bytes at exit than the C program. A count
    whose peak misses the declared allocations is not admissible.
- An edition workload times public verification of one package, which has no
  equivalent C program.
  - The harness writes a package whose only file is the fixture. It runs the
    public `check`, `check --mode=fast` and `check --mode=official` for the
    host target of the qualification adapter, in five rounds that alternate
    the order of the three phases.
  - Both modes must certify the fixture's integer result and seal the same
    certificate in every round. The record keeps the wall, user and system
    time of each command and the time and peak memory of every Lean worker
    that a mode reports in its receipt, the authority export passes included.
  - Each phase passes when the 95% interval of its median wall time lies at or
    below its absolute budget of 120 seconds.
- `records.py` admits a committed record only if it was timed on a declared CI
  host with the pinned LLVM and Clang and its workload sources match the tree.
  Every ratio, interval and verdict must recompute from its raw pairs or rounds
  under the current table. `results/HOST/WORKLOAD.json` holds the records.
- `records.py` also checks the performance cells of the
  [release index](../../../docs/release/v0.1.0.toml). Every claimed row needs a
  committed record on both hosts. A cell is complete only when its row passes,
  and every other claimed cell names the issue that owns its gap.

| Workload | Rows | Library | Bulk pass |
| --- | --- | --- | --- |
| `boxed-arithmetic` | functions, scalar-indexed | `llvm/fixtures/BoxedArithmetic.vast`: saturating `Nat` subtraction, the selected `div` method and `Int` addition on the Lean runtime | 262,144 inputs |
| `s3-composition` | category | `llvm/fixtures/S3Composition.vast`: composition of two S3 arrows | 4,194,304 pairs |

Each library workload also records a 64-input pass repeated for timer
resolution, which is a tiny call. Neither library has a storage operation, so
neither copies or packs memory.

| Program | Rows | Work per call | Calls |
| --- | --- | --- | --- |
| `gemm-f64-rr`, `gemm-f32-rr`, `gemm-f64-cc`, `gemm-f32-cc` | numerical, tensor | One accumulating NativeFast GEMM, C (768 × 640) += A (768 × 512) B (512 × 640) | 1 and 9 |
| `tree-f64-rr`, `tree-f64-cc` | tensor | One rank-three tree with i, k, j, a, b = 64, 96, 80, 128, 144 on padded layouts: a pack3 and a regroup3 into one scratch allocation and two overwriting GEMMs | 1 and 9 |
| `reuse-f64-rr`, `reuse-f64-cc` | resources | One call of a resource function that copies a padded 4096 × 1536 source into a dense scratch and the scratch into a padded destination, through the loans that `main` passes | 1 and 9 |

OpenBLAS packs its operands internally in both arms; the declared packed bytes
count only the packs and regroups that the program writes.

A reuse program allocates its three buffers before the first call and frees
them after the last. Each call copies 96 MiB (`F64<RR>`) or 192 MiB
(`F64<CC>`), so a call takes over a millisecond even at 64 GiB/s.

| Edition | Rows | Package | Rounds |
| --- | --- | --- | --- |
| `edition-boxed-program` | edition-verification | `llvm/fixtures/BoxedProgram.vast`: the boxed integer program whose module both verification modes certify | 5 |

The frontend of an edition record is the debug build that the relocatable
distribution packages. The modes need the pinned Lean toolchain and the built
proof oracle; the workflow builds the oracle before it runs the harness.

The LLVM workflow runs the harness on its Linux x86-64 and macOS arm64 hosts
when the pull request body contains `[measure-performance]`, and retains the
records with its artifacts. A local run needs `--smoke` without Clang 23.1.4;
it checks the results and phases, and its record is not evidence. The program
workloads also need a frontend built with `--features llvm-native`, and the
GEMM and tree programs the pinned OpenBLAS prefix:

```bash
python3 experiments/compiler_validation/performance/harness.py --smoke \
  --frontend FRONTEND --backend LLVM_ADAPTER --clang CLANG \
  --lean-prefix "$(lean --print-prefix)" --openblas-prefix OPENBLAS --output OUT
```

## Loops of v0.1.5

`loops.py` times closed programs with a loop (#411). It is separate from the
v0.1.0 records, and no row of the release index depends on it.

| Loop | Computation | Iterations |
| --- | --- | --- |
| `sum-of-squares` | The sum of the squares of 1 to n in `Int`. Most values take more than one word of the Lean runtime | 300,000 |
| `primes` | The primes below 8,000 by trial division in `Nat`, with two nested loops and an early exit | 3,768,813 in the inner loop |
| `orbit` | The steps (a, b) → (2a + b, a + b) modulo 64 on a `Pair<Int>` | 1,000,000 |

`LoopControls.c` computes each loop twice. The exact program uses the same
unbounded integers of the Lean runtime as the Vastitas program, and the bulk
budget judges the ratio to it. The machine program uses 64-bit integers. It is
wrong for larger values, so its ratio is a reference without a budget. Each time
is one whole process. The start of the process takes most of the time of the
machine program of `sum-of-squares`, so that ratio understates the difference
of the loops.

CI measured these median ratios to the exact program on 22 December 2026, in 60
pairs for each loop. The brackets hold the 95% interval.

| Loop | Linux x86-64 | macOS arm64 |
| --- | --- | --- |
| `sum-of-squares` | 1.49 [1.48, 1.50] | 1.35 [1.32, 1.38] |
| `primes` | 13.59 [13.43, 13.82] | 13.95 [13.56, 14.71] |
| `orbit` | 12.43 [12.33, 12.56] | 17.72 [16.97, 18.80] |

No loop meets the budget of 1.10. In `primes` and `orbit`, most of the time goes
to the integer literals of a loop, which the runtime parses in every iteration.
In `sum-of-squares`, the exact C program takes 67% of the time of the Vastitas
program on Linux and 75% on macOS. The speed belongs to v0.2.0, and #1202 owns
the gap.

The LLVM workflow builds the C programs with the pinned Clang 23.1.4 of its LLVM
SDK in every run, and runs every program once to check its result. It times the
loops when the pull request body contains `[measure-loops]`.
`loop-results/HOST.json` holds the records, and `test_loops.py` recomputes
every ratio and verdict from their raw times.

`peak_rss_bytes` comes from one more run of each program under
`PeakMemory.c`. On Linux, the peak of a process starts with the memory of the
process that forked it, so the Python program cannot take this number itself
(#1210). `harness.py` uses the same launcher. The committed Linux records of
v0.1.0 are older, and their `peak_rss_bytes` is the memory of Python. No
verdict reads the field.
