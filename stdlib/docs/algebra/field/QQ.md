# `std::algebra::field::QQ`

The [rational model](../../../src/algebra/field/QQ/mod.vast) uses `Pair<Int>`.
The first coordinate is the numerator, the second the denominator. Both
use unbounded integers. Every operation that returns a pair reduces it by
the Euclidean algorithm and makes the denominator positive. Zero has the
unique output `pair(0, 1)`. Inputs may be unreduced or have a negative
denominator. Every input `pair(n, 0)` denotes zero, including in equality
and addition.

| Name | Kind | Contract |
| --- | --- | --- |
| `Coeff` | marker | The coefficient marker shared by ordinary and presented rational geometry. |
| `fraction(n, d)` | function | Construct the reduced rational for the integers `n` and `d`, returning zero for `d = 0`. |
| `zero()` | function | Return `pair(0, 1)`. |
| `one()` | function | Return `pair(1, 1)`. |
| `eq(x, y)` | function | Test equality of rational values by cross multiplication after handling zero denominators. |
| `neg(x)` | function | Return the additive inverse of `x`. |
| `add(x, y)` | function | Return the sum. |
| `mul(x, y)` | function | Return the product. |
| `inv(x)` | function | Return the reciprocal, with `inv(0) = 0`. |
| `div(x, y)` | function | Return `mul(x, inv(y))`, so `div(x, 0) = 0` even for `x = 0`. |
| `inv_with_zero(k, x)` | function | Use the integer `k` as the inverse of zero. Return `inv(x)` for nonzero `x`. |
| `div_with_zero(k, x, y)` | function | Return `mul(x, inv_with_zero(k, y))`. A zero divisor gives `x * k`. |
| `Meadow(x, y, z)` | function | Check the [commutative ring laws](../ring.md) at this triple and both [inverse equations](../field.md) at `x`. |

The [Lean model](../../../../lean/VastitasOracle/RationalMeadow.lean)
proves that the pair formulas agree with `Rat` on arbitrary inputs, including
the canonical numerator and denominator, and proves both inverse equations.
These proofs concern the formulas. The [executable example](../../../../examples/packages/rational-meadow/main.vast)
separately tests the public source implementation on signed, zero and
large arguments. From the repository root, run

```sh
python3 scripts/build_stdlib_package.py
python3 scripts/check_conformance_corpus.py --run --case package.rational-meadow
lake -d lean build VastitasOracle.RationalMeadow
```

Import the module with `use std::algebra::field::QQ;`. The same import
provides `QQ::fraction(1, 2)` for arithmetic and `QQ` in `Affine(QQ, 2)`
and `Point<X, Base(QQ)>` for [geometry](../../geometry/scheme.md).
In a coefficient position, a module path selects its public marker
`Coeff`. An alias such as `use std::algebra::field::QQ as K;` therefore
also works in `Affine(K, 2)` and `Base(K)`.

## Choosing the inverse of zero

Both functions take an explicit `Int` followed by rational arguments.
Every representation of zero, including `pair(7, 0)`, selects the same
value. The ordinary functions `inv`, `div` and `Meadow` keep their definitions.

With `k = 0`, both functions agree with the ordinary operations. With
`k = 3`, inverting zero twice gives the reduced pair `pair(1, 3)`.
For any nonzero integer `k`, the second inverse is `1/k`, so the equation
`inv(inv(x)) = x` fails at zero. The equation `x * (x * inv(x)) = x` still
holds for all rationals.

The [Lean proofs](../../../../lean/VastitasOracle/QQNewMath.lean) show that
any inverse satisfying both equations must take zero to zero
(`exists_inverse_iff`). They also verify the integer-pair formulas
(`invWithZero_correct`, `divWithZero_correct`) and relate the two equations
to the decision of [`monad::newmath`](../../../../monad/docs/newmath.md)
on all integer pairs (`test_iff_pair_laws`). The
[executable example](../../../../examples/packages/qq-newmath/main.vast)
passes the chosen integer from the block to the two functions. The
standard library has no dependency on `monad`.

```sh
python3 scripts/check_conformance_corpus.py --run --case package.qq-newmath
lake -d lean build VastitasOracle.QQNewMath
```
