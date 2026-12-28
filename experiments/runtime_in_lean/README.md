# Two ways to write the runtime in Lean

The [migration plan](../../docs/appendix/lean-migration-plan.md) uses two
experiments. The first compared two ways to write the runtime in Lean.
The second compares the [generated runtime](../../docs/internals/driver.md#the-generated-runtime)
that the compiler links with the C implementation it replaces.

## Original comparison in v0.1.5

- **Ordinary functions.** [`Ordinary.lean`](Ordinary.lean) updates Lean arrays
  in place. The pinned Lean compiles it to C, since its build has no LLVM
  backend (`lean --features` prints an empty list).
- **LLVM IR from low-level instructions.** [`Direct.lean`](Direct.lean) defines
  a small instruction language and prints LLVM IR. Its check follows each
  address to a parameter of the function and compares every access and every
  external call with the rights of that parameter.

This experiment runs the same operations in both ways and in plain C
([`reference.c`](reference.c)). The plan records the way that it adopts for
each operation. The compiler has its own instruction definitions and checker.

## Operations

| Case | Work of one call | C reference |
| --- | --- | --- |
| `copy-contiguous`, `copy-padded` | Copy an n-by-n matrix of binary64 numbers to an existing region, without and with gaps between the columns | `memcpy` of the block or of each column |
| `copy-transposed` | The same copy from a transposed view, with gaps | Two loops |
| `product` | Pack a transposed operand in an existing scratch region and call `cblas_dgemm` | The same loops and call |
| `view` | Decide whether a view fits its allocation, on machine words. Three in four views are valid | The same tests. The driver also compares the status with `vstorage_prepare_dense` of the product |
| `nat-add-small`, `nat-add-large` | Add two natural numbers, below 2^63 and at 2^100 | `vastitas_nat_add_v1` of the product |

`ordinary` copies one element at a time in a `FloatArray`. For a run of
elements it carries a proof of every bound, so no bounds check remains.
`blocks` is a second ordinary form. It calls `ByteArray.copySlice`, the block
copy of the standard library, for each column. `FloatArray` has no such
function.

Before it counts or times, the driver runs each candidate once and compares
every element with its definition, also in the gaps between the columns.

## Original results

The table gives the time of one call in C and the median ratios to it. One
Clang 23.1.4 compiles all candidates with `-O3`. Each ratio comes from 24
rounds with a rotating order, on the CI runners of the pull request. The
[records](results) hold all samples, the 95% bootstrap intervals and the
processor of each runner. The processor of the Linux runner can change between
runs, and the ratios change with it.

| Case | Linux x86-64: C (ns) | direct | ordinary | blocks | macOS arm64: C (ns) | direct | ordinary | blocks |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `copy-contiguous` 8 | 4.5 | 1.04 | 11.69 | 1.65 | 13.4 | 0.89 | 4.92 | 1.54 |
| `copy-contiguous` 64 | 202.9 | 1.00 | 15.07 | 1.00 | 800.0 | 1.00 | 5.09 | 1.18 |
| `copy-contiguous` 512 | 36377.4 | 1.00 | 5.36 | 1.10 | 71437.5 | 0.88 | 3.48 | 0.99 |
| `copy-padded` 8 | 13.0 | 0.99 | 4.74 | 4.56 | 22.5 | 1.00 | 3.52 | 5.56 |
| `copy-padded` 64 | 507.4 | 1.00 | 6.18 | 1.24 | 630.9 | 0.93 | 5.79 | 2.14 |
| `copy-padded` 512 | 38251.2 | 0.99 | 5.15 | 1.03 | 103312.5 | 0.96 | 3.26 | 1.09 |
| `copy-transposed` 8 | 14.9 | 0.99 | 6.87 | – | 45.0 | 0.99 | 4.77 | – |
| `copy-transposed` 64 | 691.4 | 1.00 | 9.32 | – | 2017.6 | 1.02 | 5.94 | – |
| `copy-transposed` 512 | 58133.0 | 1.00 | 7.21 | – | 129000.0 | 0.88 | 5.08 | – |
| `product` 4 | 69.5 | 0.99 | 1.37 | – | 83.1 | 1.04 | 1.65 | – |
| `product` 32 | 1688.0 | 1.00 | 1.88 | – | 2814.5 | 1.03 | 1.95 | – |
| `product` 256 | 675998.5 | 1.00 | 1.05 | – | 1074500.0 | 0.98 | 1.15 | – |
| `view` | 4.4 | 0.99 | 1.02 | – | 3.1 | 1.00 | 1.00 | – |
| `nat-add-small` | 1.2 | 1.20 | 1.59 | – | 2.2 | 1.15 | 1.25 | – |
| `nat-add-large` | 44.0 | 1.00 | 1.03 | – | 140.1 | 1.00 | 1.06 | – |

**Copies, products and the view check.** On Linux, the direct form takes 0.99 to
1.04 times the time of C, and every interval lies below the budget of 1.10. On
macOS its medians lie between 0.88 and 1.04. The macOS runner is noisy, so six
of these intervals reach above 1.10, up to 1.22.

The ordinary form copies in 3.3 to 15.1 times the time of C. Every write first
tests that the array has one reference, and this test keeps Clang from using
vector instructions or a block copy. `blocks` avoids it for large columns. Small
columns pay for a call and for natural numbers as offsets, and a transposed view
has no block to copy. The ordinary view check needs no object. Its median is
1.02 on Linux and 1.00 on macOS.

**Additions.** The direct addition of small numbers takes 1.20 times the time of
C on Linux and 1.15 times on macOS, and the ordinary one 1.59 times on Linux and
1.25 times on macOS. The ordinary form misses the budget on both hosts and the
direct form on Linux. The interval of the direct form on macOS contains 1.10, so
the record decides nothing for it. The original driver selected the
candidate inside the timed loop. The [new measurement](#small-natural-numbers)
separates this cost. At
2^100 all forms call the Lean runtime and take 1.00 to 1.06 times the time of C.

## Memory operations and calling conventions

The counting build compiles the C of the ordinary form with a hook at the entry
of each function, so it also counts the inline functions of the Lean runtime.
It does not observe the compiled runtime library. A hidden copy allocates its new
object there, so the records count it under `copies` and not under `allocations`.

| Property | Ordinary functions | Direct LLVM IR |
| --- | --- | --- |
| Reference tests in one copy | One for each element in `ordinary`. `blocks` has none in the generated code | None |
| Allocations | None in a view check or in a copy without a second reference to the target. One in each `product`: the result holds two regions, so it is an object | None |
| Hidden copies | When the caller holds a second reference to the target, the first write allocates a new object and copies the whole region to it. The caller's region keeps its old contents | None. The function writes behind the address that it receives |
| Reuse of target and scratch | In place while each has one reference | In place |
| Parameters | An exported function owns its objects. Lean rejects a borrowed parameter in an export, so the caller adds a reference before each call | The addresses and words of the current C interface |
| Call of `cblas_dgemm` | The declaration needs a result type, but the C function returns nothing. The address of the elements is the address of the object plus a constant for its header | The types of the C declaration |
| Life of the operands | Lean releases an operand after its last use, and an address is no use. In `ordinary_unsafe_product` the release comes **before** the call of OpenBLAS. `gemm` needs borrowed parameters and `@[noinline]` to avoid this | The caller keeps the regions |
| Link without the Lean runtime | Only functions on machine words, such as `ordinary_view`, whose compiled code calls nothing. The linker must drop the unused sections with the module initializer. An array, a string or a natural number needs the runtime | Always. A big natural number calls the runtime |
| Failed allocation | `lean_alloc_object` ends the process | The function can test the result of `malloc` and return a status |

Programs with storage or GEMM link no Lean runtime at present, so the link
matters for them. Programs with unbounded integers link it already.

`Direct.lean` also refuses changed functions: a write to a source, an unknown
address, an argument of the wrong type, a call of an undeclared function, a
value outside its scope and a value with two definitions. These are tests of the
check, not a proof that the printed LLVM IR has the meaning of the instructions.

## Limits of the original comparison

- The measured elements are binary64. The other three representations have the
  same loops with another width.
- The candidates receive prepared addresses. The bookkeeping of the arena, its
  counters and its allocation are not measured.
- The direct functions promise LLVM that source and target do not overlap. The
  product checks this before a copy, and the experiment always uses disjoint
  regions.
- `view` returns one status word. An ordinary function with a larger result
  allocates an object.
- The driver compiles `llvm/runtime/exact.c` and
  `lean-kernel/native/storage.c`. The tests compare both with the digests in the
  records, so a change to one of them needs new records. A change that deletes
  one also replaces its comparison here.

## Small natural numbers

For [#1209](https://github.com/MGYamada/Vastitas/issues/1209), `driver.c`
selects a function pointer before reading the clock. The four slots are C,
direct, ordinary and the very same C function a second time. All use one
out-of-line loop. `measure.py` inspects the optimized assembly for one
indirect call and rejects a named addition in that loop. It calibrates the
C batch to at least 5 ms.

The [first CI run](https://github.com/MGYamada/Vastitas/actions/runs/52200075583)
rotated slots between rounds. On Linux x86-64 the small-addition control
was 1.004 [0.995, 1.010] and direct was 0.995 [0.993, 1.015]. On macOS
arm64 the control was 0.888 [0.815, 0.989] and direct was 0.851
[0.761, 0.918]. The macOS control missed 1.00, so this run did not
qualify. The [first samples](results/checked/initial.json) retain both
`nat-add-small` rows and the SHA-256 of each full `runtime.json`.

Each timed addition round now sums eight batches per slot. The four
forward orders put each slot in each position once and after each other
slot once. Each order is followed by its reverse. The first round's
orders are in `orders`. The labels rotate one step each round. The
driver sums time and call counts within a round, keeping one sample per
slot. The checker verifies the positions, adjacent pairs and reversals.

The first small-addition row, `nat-add-separate`, keeps the original
direct code. On arm64 Clang placed a taken branch on the path through
the second tag test in that function. The second row, `nat-add-small`,
uses the generated runtime's single test of the two low bits. It still
checks for a sum above 2^63 − 1 before tagging it. Both cases also check
the largest tagged values and a heap operand in each position. The small
addition budget applies to the second row.

Schema 2 retains all 24 paired rounds. The 95% interval of the median ratio
uses 5,000 bootstrap resamples with a fixed seed. On each host the second C
slot must include 1.00 and the upper endpoint for direct must be at most
1.10. The schema 1 files above preserve the original driver and its results
by digest.

## Generated object

For [#1208](https://github.com/MGYamada/Vastitas/issues/1208),
[`checked.py`](checked.py) uses the compiler's runtime definitions,
host target and `default<O2>` pipeline. It records the complete module and
object digests. It compiles the former C bodies with Clang at `-O2` and
renames their entry points so both implementations run in one process.
The C sources stay in the checkout as controls. The Lake source distribution
omits them.

[`checked.c`](checked.c) compares the active cells and padding of the
destination and the arena counters before timing. Each of the four storage
representations gets allocation and release, store, expect, diagnostic
formatting, fill, copy, packing, regrouping, diagonal scale and adjoint.
The current driver also measures 16 cell transfers in addition to the
75 cases in the archived runs. [The C control](exchange.c) uses the former
runtime's address calculation and counters with the same aligned 16-byte
slot and operation code as the generated entry. Each representation gets a
transposed load and store in a padded view and a fill at both sizes. The
driver compares all 16 slot bytes, including the bytes outside the scalar.
Bulk cases use sizes 8 and 128. The other cases cover scalar and heap
arithmetic, comparison, conversion, reference counts, a shared pair and
projection, buffered output of 2^100 and a primitive call. Output goes to
a null device after comparing the first two lines.

A pair contains one batch per implementation, with alternating order for 24
rounds. Calibration runs both implementations at each batch size and
doubles the size until both take at least 2 ms. The report gives time per
call and the same ratio and interval as above. Each timing includes the
public operation's preflight and bookkeeping. Setup of the input arenas
is outside the timed region. These samples
describe the chosen shapes and operands. They give no bound for a different
shape, host or allocator.

## Qualification on two hosts

The [timing run](https://github.com/MGYamada/Vastitas/actions/runs/52205393754)
used [the same revision](https://github.com/MGYamada/Vastitas/commit/934f4f63267e7000b581a7a0fba846f0874eb143)
on both runners. The [Linux record](results/checked/linux-x86_64.json)
and [macOS record](results/checked/macos-arm64.json) contain both CI
outputs, their SHA-256 digests, the job identifiers and the measured
source digests. Rewriting either inner record with sorted keys, one
space of indentation and a final newline reproduces the corresponding
CI output. The tests reconstruct both files and recompute each ratio
and interval from the paired samples.

The first table gives nanoseconds per C addition and median ratios to C
with their 95% intervals. The two C slots use the same function. The
`nat-add-small` row uses the combined tag check.

| Host | Input and tag test | C (ns) | C control / C | Direct / C | Ordinary / C |
| --- | --- | --- | --- | --- | --- |
| Linux x86-64 | `nat-add-separate` | 1.58 | 1.001 [0.999, 1.002] | 1.001 [0.998, 1.002] | 1.143 [1.140, 1.147] |
| Linux x86-64 | `nat-add-small` | 1.58 | 1.000 [0.999, 1.003] | 0.999 [0.998, 1.002] | 1.142 [1.140, 1.145] |
| Linux x86-64 | `nat-add-large` | 42.23 | 1.000 [0.998, 1.002] | 1.001 [0.998, 1.004] | 1.030 [1.027, 1.033] |
| macOS arm64 | `nat-add-separate` | 1.50 | 0.997 [0.990, 1.019] | 1.010 [0.998, 1.035] | 1.510 [1.496, 1.544] |
| macOS arm64 | `nat-add-small` | 1.41 | 0.998 [0.986, 1.009] | 0.874 [0.868, 0.883] | 1.513 [1.497, 1.522] |
| macOS arm64 | `nat-add-large` | 110.18 | 1.003 [0.998, 1.014] | 0.998 [0.993, 1.004] | 1.010 [1.008, 1.018] |

With selection outside the timed loop, even the original two tests met
the 1.10 budget on both hosts. The combined test reduced the median
further on arm64. Its C control includes 1.00 on both hosts. This run
cannot separate the old selection cost from changes of runner and code
layout. The ordinary Lean addition still exceeded the budget on both.

For the generated object, all 75 comparisons agreed with C on each host.
The table counts the 95% intervals for the generated time divided by the
C time. A pass requires an upper endpoint at most 1.10. A lower endpoint
above 1.10 indicates a slower case. Intervals crossing 1.10 are inconclusive.

| Host | Pass | Inconclusive | Slower |
| --- | --- | --- | --- |
| Linux x86-64 | 70 | 0 | 5 |
| macOS arm64 | 70 | 5 | 0 |

On Linux the slower cases were a copy of eight padded columns of
complex binary64 values, three short regroupings and a complex binary32
adjoint at size 128. On macOS the five inconclusive cases were packing,
two complex scalings, allocation and release, and integer comparison.
The object and the isolated addition use different call sites. The
object's small-addition ratio was 1.000 [0.999, 1.002] on Linux and
0.895 [0.872, 0.913] on macOS.

## Short transfers and complex columns

We repeated the comparison after [changing the transfer and diagonal
loops](https://github.com/MGYamada/Vastitas/commit/e07c9138411ed1011eae2176b9e924171373dab9).
Regrouping unrolls the inner loop for one or two strided cells. Padded
columns above 64 bytes use a variable-length copy. With a uniform weight,
complex scaling and adjoint use vector instructions for conjugation and
arithmetic. Both still accept byte alignment and handle an odd final
complex binary32 cell separately.

The [second balanced run](https://github.com/MGYamada/Vastitas/actions/runs/52207918222)
used the same workloads, C functions and thresholds. The
[Linux record](results/checked/columns/linux-x86_64.json) and
[macOS record](results/checked/columns/macos-arm64.json) retain all the
rounds. Each host again matched C in all 75 generated-object comparisons.

| Host | Pass | Inconclusive | Slower |
| --- | --- | --- | --- |
| Linux x86-64 | 71 | 0 | 4 |
| macOS arm64 | 70 | 5 | 0 |

The five cases that exceeded 1.10 on the first Linux runner all passed
on the second. The latter used an AMD EPYC 9V74 in place of a 9V45.
Four operations exceeded 1.10 on that runner. The median ratios were
1.501 for small natural addition, 1.176 for natural subtraction, 1.499
for conversion to an integer and 1.124 for pair creation and projection.
On macOS the intervals for two packing cases, a copy, an adjoint and
allocation with release crossed 1.10.

For small addition the generated object's ratio was 1.501 [1.500, 1.504]
on Linux and 0.907 [0.880, 0.931] on macOS. Rebuilding both revisions
with LLVM 23.1.4 reproduced each module and object digest. Within
each target the emitted instructions for the integer and pair operations
above were identical between revisions.

The isolated experiment on the second Linux runner gives a different
ratio. Even the same C addition of 123456789 and 987654321 took 1.64 ns
in the first row below and 2.46 ns in the second. Within each row the
two C slots agreed. The C reference in the generated-object test took
1.64 ns. The data do not establish the cause of the timing difference
between the two tests.

The isolated experiment used unchanged sources. In both runs and on
both hosts, the control interval for `nat-add-small` included 1.00 and
the direct upper endpoint was at most 1.10.

| Host | Input and tag test | C (ns) | C control / C | Direct / C | Ordinary / C |
| --- | --- | --- | --- | --- | --- |
| Linux x86-64 | `nat-add-separate` | 1.64 | 1.000 [0.999, 1.001] | 1.666 [1.665, 1.667] | 1.834 [1.832, 1.835] |
| Linux x86-64 | `nat-add-small` | 2.46 | 1.000 [0.999, 1.001] | 0.667 [0.666, 0.668] | 1.223 [1.223, 1.226] |
| Linux x86-64 | `nat-add-large` | 61.04 | 1.000 [0.999, 1.000] | 0.996 [0.988, 0.998] | 1.032 [1.030, 1.043] |
| macOS arm64 | `nat-add-separate` | 1.72 | 0.982 [0.943, 1.070] | 1.041 [0.966, 1.061] | 1.504 [1.425, 1.591] |
| macOS arm64 | `nat-add-small` | 1.68 | 1.055 [0.979, 1.100] | 0.907 [0.852, 1.002] | 1.551 [1.528, 1.597] |
| macOS arm64 | `nat-add-large` | 139.55 | 1.000 [0.952, 1.029] | 0.993 [0.922, 1.044] | 1.015 [0.971, 1.050] |

## Reproduce

```sh
python3 experiments/runtime_in_lean/measure.py --clang CLANG \
  --lean-prefix "$(lean --print-prefix)" --openblas-prefix PREFIX --output record.json
lake build vastitas vastitas-llvm
python3 experiments/runtime_in_lean/checked.py --clang CLANG \
  --lean-prefix "$(lean --print-prefix)" --output checked-runtime.json
python3 -m unittest discover -s experiments/runtime_in_lean -p 'test_*.py'
```

`CLANG` is Clang 23.1.4 of the [LLVM SDK](../../docs/guide/installation.md),
and `PREFIX` holds the pinned OpenBLAS. `--smoke` accepts any Clang. It checks
the results and counts the events, but judges no time. In a pull request, the
workflow "LLVM native qualification" runs the smoke mode on both hosts, or the
timing when the description contains `[measure-runtime]`.
