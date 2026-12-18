# Public two-edge contraction tree versus matched C

This experiment compiles a real public package with `contract_tree`, executes
its canonical executable, and benchmarks the independently emitted public program
against arena-C and standalone plain C. It uses the same sequential LP64 OpenBLAS 0.3.34 archive for
all three implementations. A passing smoke run establishes execution, coordinate,
padding, cleanup and cost contracts; it is not C-performance acceptance.

The finite computation is `T[i,k,j] A[k,a] B[j,b] -> C[i,a,b]`. All three implementations
perform exactly this written order:

1. Optimized `pack3`: `[i | k,j] -> [i,j | k]` into caller scratch.
2. Overwrite GEMM with A, producing middle `[i,j | a]`.
3. Generic `regroup3`: `[i,j | a] -> [i,a | j]` into the same scratch allocation.
4. Overwrite GEMM with B, producing `[i,a | b]`.

There are six caller allocations: T, A, B, scratch, middle, C. Source releases and
reborrows explicitly separate scratch uses. The arena-C arm performs the first
contiguous x-block copy, contiguous x-block copies for the second regroup, and direct
CBLAS calls with matching layouts, coefficients, arithmetic order and physical
preflight. It calls neither the production packing nor GEMM adapter for these
operations. Generated and arena-C use the same arena allocation/setup primitives. The
separate [plain-C arm](../plain_c/README.md) uses aligned allocation, the same
block copies and direct CBLAS, without the Vastitas runtime, per-call preflight
or primary-loop cost counters. Generated/plain-C is the equivalent-C comparator;
keep generated/arena-C to attribute codegen overhead. Generic network planning, rank-2
regrouping and larger trees are outside this benchmark.

The original coordinate-copy baseline and its measurements are retained with
their own source revision. Both current C arms copy each common contiguous
x block in one `memcpy`, so a missed block-copy opportunity in the comparator
cannot establish a performance advantage. The tensor coordinates, explicit
contraction order, preflight, counted bytes and output oracle are unchanged.

## Reproduce

Build the frontend and kernel, then provide the repository-pinned OpenBLAS prefix:

Use the [LLVM SDK and host dependencies](../../docs/guide/installation.md).
The default compiler is `target/lake/release/vastitas`. Clang compiles the
private LLVM measurement modules. Older archived measurements used Lean
executables and describe that version only.

```sh
lake build
python3 -m unittest discover -s experiments/contraction_trees -p 'test_*.py'
python3 experiments/contraction_trees/run.py \
  --prefix /path/to/pinned-openblas --output /tmp/tree-smoke \
  --smoke --samples 6 --target-ms 0.1
```

On macOS add `--no-leak-sanitizer` explicitly because Apple ASan lacks LSan. Linux
uses ASan/UBSan/LSan by default. `--frontend` and `--kernel` accept already-built
binaries; no build or acceptance fallback is allowed. `--cc` selects the C compiler
for both the canonical build and private instrumented build. Output directories
must not exist.

The default full mode omits `--smoke`, uses 12 three-arm groups and targets 5 ms per
batch. It includes tiny `(2,3,4,5,6)`, small `(7,17,5,11,13)` and bulk
`(24,40,32,48,56)` dimensions, crossed with real/complex and padded/contiguous
storage: 12 cases. The small case needs a larger first scratch footprint than the
second; the others need a larger second footprint. Source size remains bounded:
three fills and six sparse patches initialize the inputs, plus six full-allocation
sentinel fills. Three coordinate assertions also execute in the canonical program.

The [Linux workflow](../../.github/workflows/contraction-tree-experiment.yml) runs
four-case smoke validation on pushes to `main` affecting the harness or its
compiler/runtime dependencies (pull requests no longer trigger it). Manual dispatch also offers the full
twelve-case profile with twelve three-arm groups per scope and a 5 ms calibration target:

```sh
gh workflow run contraction-tree-experiment.yml --ref REVIEWED_REF -f profile=full
```

Both profiles require actual public check/build/execution, native ASan/UBSan/LSan
validation and identical output/cost pairs, with one BLAS thread and a 45-minute
job cap. Compact source/command/validation/measurement records and large
disassembly/symbol files are retained as separate artifacts for fourteen days.
Preserve selected evidence and its exact measured revision before artifact expiry.
Shared-runner timings remain exploratory; they do not satisfy controlled-host
performance acceptance, and a calibration target does not guarantee the duration
of later samples.

## What is timed

| Scope | Timed work |
| --- | --- |
| `lifecycle` | Complete emitted arena lifecycle, six allocation/init/drop operations, four numerical operations and three output assertions; metadata and cleanup included |
| `reused_buffers` | Repeated actual emitted pack3/GEMM/regroup3/GEMM instructions, including all four runtime calls and adapter preflight |
| `pack3_adapter` | First packing adapter or matched C packing; FFI excluded |
| `regroup3_adapter` | Second regrouping adapter or matched C regroup; FFI excluded |
| `first_blas` | Actual first CBLAS call only |
| `second_blas` | Actual second CBLAS call only |

The lifecycle wrapper keeps the entire LLVM entry body. For reused and diagnostic
scopes it explicitly hoists the emitted allocation/setup and cleanup around a
runtime repetition loop; this experimental transformation is not a claim that the
public source supports a dynamic loop. Every diagnostic scope still executes the
complete four-operation schedule in order. Only its selected interval contributes
to elapsed time. Primitive clock overhead is included; it matters for tiny inputs.
Standalone C-adapter selftest timings are validation rows, not public timings.

Each process executes one complete untimed lifecycle
before the measured batch. The generated and arena-C arms both warm up with
the original generated schedule. The public check, build and execution are
separate. A forwarding link driver keeps `program.ll`. A `check-entry` and
`llvm-build` replay of the wire must reproduce those bytes for the same target.
The private `instrumented.ll` retains the exact emitted instructions. Unexpected codegen envelopes fail closed.
Private instrumented runtime copies leave production files unchanged.

## Oracles and costs

A coordinate oracle uses only input constants/patches, never BLAS or packed data.
It checks every input, middle and output coordinate, every padding/sentinel cell,
and the full scratch allocation. The scratch oracle applies the second footprint
over the first: first-pack values outside the second footprint remain observable.
The oracle uses long-double sparse corrections for the first contraction and an
explicit second-axis sum. Fixtures use small dyadic values; generated and C output
hashes must match exactly in addition to the independent tolerance checks.

Native validation corrupts each buffer and padded prefix, checks invalid shape,
grouping and alias failures preserve output/counters, and independently replaces
each packing with a wrong logical flat copy. Each mutation must change both the
buffer oracle and final product, with padding left intact. Optimized and sanitized
native checks must pass before any generated timing is accepted.

Let `w` be 8 or 16 bytes, `P = w*i*k*j`, `R = w*i*j*a`, `M = R`, and
`C = w*i*a*b`. Each four-operation sequence writes `P+R+M+C` bytes and copies
exactly `P+R` bytes.
There is no implicit reset between iterations. Per-lifecycle setup writes all six
allocated capacities once, plus `w*(i*k*j+k*a+j*b+6)` for input fills/patches.
The three output assertions write no bytes. A lifecycle has six allocations/frees;
reuse scopes allocate/free none during the timed interval. Peak data bytes are the
sum of all six capacities, including max-sized scratch and padding. Every generated/arena-C pair must agree on output and all counters. All three
arms must agree on output; a separate instrumented plain-C replay must match
the data costs, with no heap metadata for its stack pointer table. Its primary
timing rows have blank cost fields (unobserved), not zero; diagnostic timings
are excluded from summaries. Every diagnostic replay finishes with zero live
buffer bytes.

The runner rotates three-arm groups through all six implementation orders,
warms each scope with six groups, calibrates a common repetition count and
retains every sample. Calibration targets batch duration, not a guarantee that
later batches exceed the target. Summary schema 2 keeps paired median
ratios/deltas and bootstrap intervals for generated/plain-C, generated/arena-C
and arena-C/plain-C separately. No noisy hosted or laptop result establishes the controlled
host performance gate.

## Recorded evidence and limitations

All archived ratios below are **generated/arena-C**: the C comparator includes
Vastitas arena/preflight/accounting. Those bytes and measured revisions remain
unchanged; they are not standalone-C measurements or a Fast-like-C gate result.

The [original full Linux record](results/2026-10-31-linux-full/RESULTS.md) retains
the coordinate-copy comparator, all raw pairs and its discovered baseline
limitation. The [block-copy Linux record](results/2026-10-31-linux-block-copy/RESULTS.md)
measures the stronger C baseline at its own clean revision. It retains twelve
actual public programs, 24 native/sanitizer validations and 1,325 matched pairs.
Tiny lifecycle paired ratios are 2.0860–2.2248 and small ratios are
1.2584–1.5559. Bulk lifecycle ratios are 0.9879–1.0320, but the complex contiguous
interval extends to 1.1282. These shared-host results do not establish the
performance gate. The two runs used different CPU models, so their ratios do not
isolate the effect of changing the C loop.

The [production Unit-result Linux record](results/2026-11-01-linux-unit-result/RESULTS.md)
measures clean `3e3157a` after the shared Unit-success helper merged, against the
same block-copy C algorithm. Its 1,313 matched pairs retain tiny lifecycle ratios
1.4233–1.5096 and reuse ratios 1.4006–1.4646. Bulk lifecycle is 1.0017–1.0164
within this run. The CPU changed again, so these differences do not establish
the helper's timing effect. All raw rows, including 52 measurement batches below
the calibration target, remain archived; controlled-host and total-cost gates
remain open.

The [post-short-axis full Linux record](results/2026-11-01-linux-regroup-blocks/RESULTS.md)
measures clean main `7486d2c` after #357: all twelve public programs, 24 native
records, 288 separate verification executions and 1,311 generated/C pairs passed.
Tiny lifecycle remains 1.4377–1.4930 (+517–994 ns). Small F64 regroup, reuse and
lifecycle ratios are 1.2519–1.2545, 1.1141–1.2135 and 1.1260–1.2693.
All 116 measurement batches below the target remain. The EPYC 7763 model matches
#356, but separate shared-runner jobs are not a matched old/new experiment.
The report retains fallback slow observations and the distinction between the
workflow launcher commit and the clean measured source. No causal speedup,
absence of performance regression, or controlled-host acceptance is claimed.

`cases.json`, generated packages, captured wire, kernel response, exact generated
source, wrapper, private instrumented runtime, commands and compile times are kept.
Full run output also records toolchain/backend hashes, compiler flags, explicit
thread settings, native/sanitizer rows, raw paired CSV, summaries, symbols/disassembly
and linked libraries. Compact result bundles may retain hashes of large inspection
files instead of their contents; each result record states what it includes.
Command logs remain bounded. Linux selects an allowed CPU unless `--cpu` is provided;
macOS records that affinity is unavailable. The final input-hash audit rejects a
run if recorded compiler binaries, runtime or source inputs changed while it ran.

Arena counters exclude Lean heap, allocator internals and BLAS-private memory.
`process_maxrss_kib` can include a launcher's pre-exec footprint on Linux and is not
an isolated executable heap measurement. Sanitizers and output checks support this
finite runtime path, not native refinement or ideal floating-point field laws.
The BLAS scopes are attribution diagnostics; library use alone is not a performance
result. Release evidence in `results/` states exactly which commands actually ran.
