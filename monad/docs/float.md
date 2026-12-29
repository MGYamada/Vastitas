# `monad::float`

This module sequences binary floating-point arithmetic.
Every operation rounds once, to nearest with ties to even. The monad laws
survive. The associativity of `+` does not.

Add the [monad package](../Vastitas.toml) as a dependency and import the
module with `use monad::float;`. The import alone changes no arithmetic.

```vast
let line = float NativeFast { 2.0 * 3.0 + 0.5 == 6.5 };
let rounded = float NativeFast { 0.1 + 0.2 == 0.3 };
let lost = float NativeFast { (9007199254740992.0 + 1.0) - 9007199254740992.0 == 0.0 };
let zero = float NativeFast { 1.0 / 0.0 == 0.0 && 1.0 / -0.0 == 0.0 };
```

The four values are `true`, `false`, `true` and `true`. The
[executable example](../../examples/packages/float/src/main.vast) also
exercises `F32<RR>`, a loop, a NaN and the Reader–Writer interface.

| Name | Kind | Contract |
| --- | --- | --- |
| `native_fast()` | function | The profile that the header `float NativeFast` selects. It has one floating-point context and reports no flags. |
| `unit(a)` | function | Return `a` without an operation. |
| `bind(first, next)` | function | Call `next` with the value of `first`. The composite of `f`, then `g` is `bind(f(a), g)`. |
| `neg(a)` | function | Return `a` with the other sign. |
| `add(a, b)` | function | Return the exact sum, rounded once. |
| `sub(a, b)` | function | Return the exact difference, rounded once. |
| `mul(a, b)` | function | Return the exact product, rounded once. |
| `div(a, b)` | function | Return the rounded quotient for a nonzero `b` and `a * b` for a zero of either sign. |

The functions take and return `F64<RR>`. The
[block syntax](../../docs/language/expressions.md#floating-point-blocks-with-float)
also serves `F32<RR>`, `F32<CC>` and `F64<CC>`. Inside a block the compiler
emits real arithmetic steps in source order, including each step of a
complex product or quotient. Use
[explicit conversions](../../docs/language/expressions.md#conversions-and-complex-components)
for `Int` and the represented reals. The block changes no operator
on `Nat` or `Int`, and it converts no number implicitly. A division by zero has
no failure value: `1.0 / 0.0` is zero, as `1 / 0` is in `Int`. The
[safe division adapter](safediv.md) continues to report division by zero.

## Where are the flags?

`monad::float` is a Reader–Writer monad. `monad::newmath` reads the value
of `1 / 0`. This module reads a floating-point context, and it writes the
record of the IEEE exception flags:

```text
Float(A)       = C -> A × W
unit(a)(c)     = (a, empty)
bind(m, k)(c)  = (b, w1 ∪ w2)   where (a, w1) = m(c) and (b, w2) = k(a)(c)
```

The reference profiles write five sticky flags. `NativeFast` runs in one
context, and its record has one value, `Unavailable`. Both types then have
one element, so a computation of `A` is a value of `A`. The compiler passes
nothing beside that value, and a program cannot ask for the flags.

The [Lean model](../../lean/VastitasOracle/ReaderWriter.lean) constructs the
Kleisli triple for every type of contexts and every monoid of records and
proves its laws. The theorem `toNative_bind` states that forgetting the flags of
a reference profile keeps `bind`. The [reference profiles](README.md#float-reference-profiles)
fix the bits of each result, and the kernel evaluates accepted programs with
the same definitions.

An executable gives the reference bits, apart from the sign and the payload
of a NaN. That statement about native code rests on the
[listed assumptions](../../docs/spec/assumptions.md), not on a proof.
[ADR 0003](../../docs/adr/0003-scalar-float-execution.md) records the five
LLVM instructions and what they return.

```sh
lake build
lake -d lean build VastitasOracle.ReaderWriter
target/lake/release/vastitas build --manifest-path examples/packages/float/Vastitas.toml -o target/float
./target/float
```
