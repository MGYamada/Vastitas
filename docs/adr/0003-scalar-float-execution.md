# Scalar floating-point execution

This chapter is ADR 0003, the architecture decision record "Scalar values of
`monad::float` and the five floating-point instructions". It states how
`F32<RR>`, `F64<RR>`, `F32<CC>` and `F64<CC>` become values of ordinary
functions, and which floating-point instructions the emitted LLVM module may
hold. The record governs a design. The list below says which part of it holds.

It writes its requirements with MUST and MUST NOT. What the compiler and the
proofs hold of it:

- Proved (oracle): the unit and associativity laws of the four reference
  profiles, with five sticky flags, in
  [`FloatProfile.lean`](https://github.com/MGYamada/Vastitas/blob/main/lean/VastitasOracle/FloatProfile.lean),
  and the rounding of the reference operations in
  [`BinaryFloat.lean`](https://github.com/MGYamada/Vastitas/blob/main/lean/VastitasOracle/BinaryFloat.lean).
- Proved (oracle): the closure of the two relations of §3 and the monad laws
  of §4. The claims `closure` of
  [Floating observation](../spec/compiler-ir.md#compiler-ir.numeric-order) and
  `reader-writer` of
  [the float carrier](../spec/compiler-ir.md#compiler-ir.float-carrier) list
  the theorems.
- Implemented, Tested and Proved (oracle) for `F32<RR>` and `F64<RR>`: §1,
  §2 and §5, which are step 2 of the order of delivery. The claims
  `represented-arithmetic` of
  [the registry](../spec/compiler-ir.md#compiler-ir.registry) and `scalar-run`
  of [the native profile](../spec/compiler-ir.md#compiler-ir.native-fast) list
  the evidence. The module `monad::float` has its functions for `F64<RR>`.
- Assumed: the four premises of §3, as
  [one entry](../spec/assumptions.md#assumption.scalar-float-instructions) of
  the registry of assumptions.
- Planned: `F32<CC>` and `F64<CC>` as values, and step 4.

## Record

- **Status:** Accepted for steps 1 and 2 of the order of delivery. On
  2026-12-24 the maintainer admitted the five instructions of §2, the block of
  §5, the rejection of mixed operands and the totalized division. Steps 3
  and 4 await review.
- **Date:** 2026-12-24.
- **Scope:** scalar values, their arithmetic and comparisons, and the monad
  that sequences them. Buffers, GEMM and OpenBLAS keep their rules.
- **Decision issues:** [#318](https://github.com/MGYamada/Vastitas/issues/318)
  (`monad::float`), [#686](https://github.com/MGYamada/Vastitas/issues/686)
  (the four representations), [#749](https://github.com/MGYamada/Vastitas/issues/749)
  (decisions 5 and 8, which this record amends) and
  [#877](https://github.com/MGYamada/Vastitas/issues/877) (Stage 10, whose
  floating-point item this record brings forward).
- **Relation to ADR 0001.** [ADR 0001](0001-mathematics-first-stdlib.md)
  separates an ideal coefficient domain from its numerical realization. A
  represented scalar MUST NOT supply evidence of a field, a ring or any other
  exact structure.

## Context

Before step 2 a program could store the four representations in buffers, copy
them and pass them to GEMM. A pure function could not take, return or compute
one:

| Layer | What it had | What a scalar needs |
| --- | --- | --- |
| Frontend | `F64<RR>` as the element type of a buffer. A function type `F64<RR>` and the literal `1.5` in a pure expression were `E_UNSUPPORTED` | A value type, literals and operators |
| Accepted Core | `PureType`: `Nat`, `Int`, `Bool`, `Unit` and pairs of one integer type | One type for each representation |
| MidIR | `Ty` and `ExactOp` over the same types | A scalar type for each width, and its operations |
| Modeled LLVM | `i1`, `i8`, `i32`, `i64` and `ptr` | `float`, `double` and the instructions of §2 |

Decision 8 of #749 makes every floating-point operation a call of an adapter.
That decision records its own cost: a value leaves its register at every
operation. Decision 5 of #749 keeps floating values out of accepted pure Core.

## Decision

### 1. A scalar is a value of its representation

1. Accepted Core MUST have one value type for each of the four
   representations. The mathematical model and the width are both part of the
   type.
2. An operator MUST take two operands of one representation and return that
   representation. There is no implicit promotion between widths, between `RR`
   and `CC`, or from an integer.
3. A literal MUST be rounded once, to nearest with ties to even, when the
   program is checked. Core and MidIR hold its bits.
4. A complex value has two components of one width. MidIR MUST expand a complex
   operation into the component graph of `BinaryFloat.Complex`, including the
   quotient of [#855](https://github.com/MGYamada/Vastitas/issues/855).

### 2. Five instructions

1. An emitted module MAY hold `fadd`, `fsub`, `fmul`, `fdiv` and `fcmp` on
   `float` and `double`. It MUST NOT hold another floating-point instruction, a
   floating-point intrinsic or a constrained operation.
2. The five instructions MUST carry no fast-math flag, `contract` included.
   The module MUST NOT hold a function attribute that relaxes floating-point
   semantics or changes the treatment of subnormal numbers.
3. The kernel's parser of the modeled module MUST reject every form that rules
   1 and 2 exclude. Printing and parsing the five instructions MUST round-trip.
4. Each source operation MUST become its own instruction in source order. The
   compiler MUST NOT reassociate, fuse, drop or duplicate one.

The other scalar operations need no further instruction:

| Operation | Lowering |
| --- | --- |
| Literal | `bitcast` of the integer that holds its bits |
| `-x` | `fsub` of `x` from negative zero |
| `a / b` | `fcmp oeq` of the divisor with zero, `fmul` and `fdiv`, and a `select` between the two results |
| `a == b`, `a < b`, `a <= b`, `a > b`, `a >= b` | One `fcmp` with `oeq`, `olt`, `ole`, `ogt` or `oge`, false when an operand is a NaN |
| `a != b` | One `fcmp une`, true when an operand is a NaN |

The division is the totalized division of #318: a zero divisor of either sign
gives `a * b`. A raw `fdiv` would return an infinity for `1 / 0`. The unused
one of the two results has no effect, because the traps are masked and the
flags are unavailable.

`fcmp` returns an `i1` and never a NaN, so it adds no premise to §3 beyond its
own meaning. A comparison on the bits with integer instructions returns the
same result. In an exploratory measurement on arm64 it took 2.1 times as long.

### 3. What an instruction returns

The [LLVM Language Reference](https://llvm.org/docs/LangRef.html) fixes the
result of the four arithmetic instructions up to the bits of a NaN. The sign
and the payload of a NaN are not fixed, and a signaling NaN may come back
unquieted. This is the contract that `NativeFast` has for a fixed-order adapter
kernel, so the profile keeps its name and its observation. The instructions
join that class.

1. Two scalars *agree* when they have the same bits or are both NaN. The proof
   MUST relate the result of an instruction to the reference by agreement, not
   by equality of bits.
2. Agreement MUST be proved to be preserved by the four operations, by
   totalized division, by the comparisons and by the zero test. A program that
   does not read the bits of a NaN then cannot tell an execution from the
   reference.
3. The same MUST be proved for the coarser relation of #318, section 4.1, which
   also identifies the two zeros. It is closed under `+`, `-`, `*` and totalized
   `/` when a NaN is one observed value.
4. Neither relation permits the compiler to rewrite a program.
   [Floating observation does not permit a compiler quotient](../spec/compiler-ir.md#compiler-ir.numeric-order)
   stays in force.

The theorem rests on these premises, which the
[list of assumptions](../spec/assumptions.md) MUST name:

- LLVM and its code generator implement the five instructions as the Language
  Reference states.
- The process runs with rounding to nearest, masked traps and subnormal
  numbers preserved, and no linked library changes this.
- The target machine keeps `FPOpFusion::Standard`, which fuses only
  `llvm.fmuladd`. A regression test MUST find no fused operation in the
  machine code for either host.
- The targets are macOS arm64 and Linux x86-64. The x87 unit of 32-bit x86 may
  round twice and is outside this record.

### 4. `monad::float` is a Reader–Writer monad

`monad::float` follows `monad::newmath`, which is a Reader over the value that
it chooses for `1 / 0`. It adds a Writer for the flags. For a profile `p`:

```text
Float_p(A)     = C_p -> A × W_p
unit(a)(c)     = (a, empty)
bind(m, k)(c)  = (b, w1 ∪ w2)   where (a, w1) = m(c) and (b, w2) = k(a)(c)
```

| | `monad::newmath` | Reference profile | `NativeFast` |
| --- | --- | --- | --- |
| Environment `C` | The value of `1 / 0` | One value, because the rounding is fixed | One value |
| Output `W` | None | Five sticky IEEE flags | One value, `Unavailable` |

1. The laws MUST be proved for every environment type and every monoid of
   flags. The four reference profiles and `NativeFast` are instances.
2. `NativeFast` MUST report `Unavailable` for every computation, `unit`
   included. It MUST NOT report an empty set of flags.
3. Forgetting the flags maps the monoid of the reference to the monoid with one
   element. The proof MUST show that this gives a monad morphism, so it keeps
   `unit` and `bind`.
4. One profile MUST NOT bind a computation of another profile.
5. Both types of `NativeFast` other than `A` have one value. The compiler MUST
   NOT pass, store or return them, and Core needs no pair of a value and its
   flags.

The associativity of `bind` says nothing about the associativity of `+`.

### 5. Source form

The module `monad::float` MUST have the shape of `monad::newmath` in
`monad/src/newmath/mod.vast`: a comment that names the monad, `unit`, `bind`,
the operations, and a block that selects the interpretation.

```text
use monad::float;

float NativeFast { a * x + b }
```

1. Inside the block, the operators and comparisons on represented scalars MUST
   resolve to `monad::float`. The block is lexical, like that of `newmath`.
2. Outside a block, arithmetic on a represented scalar is an error. The
   diagnostic MUST name the block.
3. The block MUST NOT change an operator on `Nat`, `Int` or an exact object.
4. A `newmath` block inside a `float` block, or the reverse, MUST be rejected
   until a rule composes the two choices of `1 / 0`.

The page `monad/docs/kleisli.md` takes the order of `monad/docs/newmath.md`: a
short introduction, a program with its results, the table of names, the
semantics and the link to the Lean model. `unit` and `bind` of `monad::float`
are described there as another instance of the same triple. The module has no
`compose`, because the language reserves that name for morphisms. The
composite of `f`, then `g` is `bind(f(a), g)`.

## Order of delivery

Each step is one change, or a short stack of them, that leaves every check
green.

| Step | Content | Result |
| --- | --- | --- |
| 1 | The propositions of §3 and §4 in the oracle | The contract is proved before a compiler relies on it |
| 2 | `F64<RR>` and `F32<RR>` from source to LLVM, the module, the block and the page of `monad::kleisli` | A pure function computes with real scalars |
| 3 | `F64<CC>` and `F32<CC>` as two scalar values | All four representations |
| 4 | One lowering for `fn` and `resource fn` | Scalars computed by a pure function can enter a buffer |

Step 4 has four parts:

1. `MidIR.lowerChecked` joins `MidIR.PackageLink`, with the same LLVM bytes for
   every program of the corpus.
2. A resource entry links the pure functions that it calls, instead of
   requiring that there are none.
3. Storage steps and pure operations share one control-flow graph and one
   emitter, which replaces the separate storage module.
4. Extents and shapes that are known at run time are lowered.
   [#1015](https://github.com/MGYamada/Vastitas/issues/1015) owns this part.

Steps 1 to 4 belong before v0.1.7 of the
[migration plan](../appendix/lean-migration-plan.md), because that version
rewrites the runtime of both lowerings. A later unification would rewrite it
again.

## Cost of step 2 against C

An exploratory measurement compared three kernels with C on one arm64 host:
the logistic map, the iteration of `1 / (x + 1)` and a point of the Mandelbrot
set. Each ran 128 million steps. The C programs had the same operations in the
same order, with the zero test of the division, and Apple clang 21 compiled
them with `-O2 -ffp-contract=off`. All results had the same bits.

| Steps in one pass of the `for` loop | Median time relative to C |
| --- | --- |
| 32 | 1.19, 1.09 and 1.17 |
| 128 | 1.06, 1.02 and 1.06 |
| 1 (logistic map only, 40 million steps) | 20.3 |

The values stay in registers, and the machine code has the floating-point
instructions of the C program. The rest of the time belongs to the counter of
the loop, an unbounded `Int` whose operations call the runtime.
[#1202](https://github.com/MGYamada/Vastitas/issues/1202) owns this gap. These
numbers are not a release qualification.

## Outside this record

- `fneg` and conversion instructions.
- Conversion from `Nat` and `Int`, printing a represented scalar, and
  functions such as the square root.
- Vectorized loops. The backend runs code generation without an LLVM
  optimization pipeline, so the five instructions give arithmetic in registers
  and no vector code.
- Observable flags, `SafeFloat`, `monad::fastfloat`, fused operations, and the
  formats F16, BF16 and F128.
- An error bound relative to `RR` or `CC`.

## Negative tests

- A module with `fadd fast`, `fcmp fast`, `fmul contract`, `frem`,
  `llvm.fma.f64` or a constrained operation is rejected by the kernel.
- A changed literal bit, a swapped operand of `fsub` or `fdiv`, and a missing
  zero test are rejected against the accepted Core.
- `F32<RR>` with `F64<RR>`, `F64<RR>` with `F64<CC>`, and `F64<RR>` with `Int`
  are rejected operands.
- A program that asks for the flags of `NativeFast` is rejected.
- `(2^53 + 1) - 2^53` is zero in `F64<RR>`. `1 / 0` and `1 / -0` are zeros, and
  an infinity divided by zero is a NaN.
