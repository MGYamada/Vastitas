# Two ways to write the runtime in Lean

The [migration plan](../../docs/appendix/lean-migration-plan.md) moves the C
runtime of the generated programs to Lean. Lean offers two ways to write it:

- **Ordinary functions.** [`Ordinary.lean`](Ordinary.lean) updates Lean arrays
  in place. The pinned Lean compiles it to C, since its build has no LLVM
  backend (`lean --features` prints an empty list).
- **LLVM IR from low-level instructions.** [`Direct.lean`](Direct.lean) defines
  a small instruction language and prints LLVM IR. Its check follows each
  address to a parameter of the function and compares every access and every
  external call with the rights of that parameter.

This experiment runs the same operations in both ways and in plain C
([`reference.c`](reference.c)). The plan records the way that it adopts for
each operation. The compiler contains neither candidate.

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

## Results

The table gives the time of one call in C and the median ratios to it. One
Clang 23.1.4 compiles all candidates with `-O3`. Each ratio comes from 24
rounds with a rotating order, on the CI runners of the pull request. The
[records](results) hold all samples and the 95% bootstrap intervals.

| Case | Linux x86-64: C (ns) | direct | ordinary | blocks | macOS arm64: C (ns) | direct | ordinary | blocks |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `copy-contiguous` 8 | 5.2 | 1.00 | 12.64 | 1.70 | 10.5 | 0.97 | 5.85 | 1.51 |
| `copy-contiguous` 64 | 626.4 | 1.00 | 5.10 | 1.01 | 580.8 | 1.03 | 5.64 | 1.11 |
| `copy-contiguous` 512 | 141275.1 | 1.00 | 1.48 | 1.00 | 52937.5 | 1.06 | 4.29 | 1.04 |
| `copy-padded` 8 | 14.1 | 1.00 | 6.00 | 5.54 | 20.5 | 1.00 | 3.58 | 4.99 |
| `copy-padded` 64 | 839.5 | 1.00 | 4.63 | 1.37 | 535.4 | 1.01 | 6.04 | 2.19 |
| `copy-padded` 512 | 143019.7 | 1.00 | 1.50 | 1.00 | 101062.5 | 1.02 | 2.90 | 1.03 |
| `copy-transposed` 8 | 26.2 | 0.85 | 5.24 | – | 34.0 | 1.00 | 4.30 | – |
| `copy-transposed` 64 | 968.8 | 1.00 | 9.16 | – | 1528.8 | 1.03 | 6.23 | – |
| `copy-transposed` 512 | 142462.2 | 1.00 | 5.82 | – | 112500.0 | 0.96 | 6.50 | – |
| `product` 4 | 74.8 | 1.00 | 1.47 | – | 76.5 | 0.95 | 1.73 | – |
| `product` 32 | 1821.5 | 1.00 | 2.22 | – | 3180.7 | 1.00 | 1.72 | – |
| `product` 256 | 707698.8 | 1.00 | 1.10 | – | 1180250.0 | 0.98 | 1.10 | – |
| `view` | 4.2 | 1.01 | 1.00 | – | 3.4 | 0.95 | 1.05 | – |
| `nat-add-small` | 1.6 | 1.20 | 1.13 | – | 2.0 | 1.20 | 1.18 | – |
| `nat-add-large` | 53.5 | 1.01 | 1.01 | – | 133.6 | 0.97 | 1.03 | – |

**Copies, products and the view check.** On Linux, the direct form takes 0.85 to
1.01 times the time of C, and every interval lies below the budget of 1.10. On
macOS its medians lie between 0.95 and 1.06. The macOS runner is noisy, so four
of these intervals reach above 1.10, up to 1.18.

The ordinary form copies in 1.5 to 12.6 times the time of C. Every write first
tests that the array has one reference, and this test keeps Clang from using
vector instructions or a block copy. `blocks` avoids it for large columns. Small
columns pay for a call and for natural numbers as offsets, and a transposed view
has no block to copy. The ordinary view check needs no object. Its median is
1.00 on Linux and 1.05 on macOS.

**Additions.** The direct addition of small numbers takes 1.20 times the time of
C on both hosts, and the ordinary one 1.13 times on Linux and 1.18 times on
macOS. The direct form misses the budget on Linux and the ordinary form on
macOS. The other two intervals contain 1.10, so these records decide nothing
for them. The cause is open. Part of the gap can come from the driver, which
selects the candidate inside the timed loop.
[#1209](https://github.com/MGYamada/Vastitas/issues/1209) tracks the gap. At
2^100 all forms call the Lean runtime and take 0.97 to 1.03 times the time of C.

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

## Limits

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

## Reproduce

```sh
python3 experiments/runtime_in_lean/measure.py --clang CLANG \
  --lean-prefix "$(lean --print-prefix)" --openblas-prefix PREFIX --output record.json
python3 -m unittest discover -s experiments/runtime_in_lean -p 'test_*.py'
```

`CLANG` is Clang 23.1.4 of the [LLVM SDK](../../docs/guide/installation.md),
and `PREFIX` holds the pinned OpenBLAS. `--smoke` accepts any Clang. It checks
the results and counts the events, but judges no time. In a pull request, the
workflow "LLVM native qualification" runs the smoke mode on both hosts, or the
timing when the description contains `[measure-runtime]`.
