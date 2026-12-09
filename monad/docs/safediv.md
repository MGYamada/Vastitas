# `monad::safediv`

`div(a, b)` performs checked rational division. Its arguments and result use
the [`monad::kleisli::maybe`](kleisli/maybe.md) reference representation of
`Maybe<QQ>`. A successful division returns the exact quotient. A zero divisor
or a failed input returns the sole error, `DivisionByZero`. See the
[module source](../src/safediv/mod.vast).

| Name | Kind | Contract |
| --- | --- | --- |
| `div(a, b)` | function | When both inputs succeed and `b` is nonzero, return the unreduced quotient `(a.n * b.d, a.d * b.n)`. Otherwise return `(0, 0)`. |

| Mathematical value | Reference coordinates (`Pair<Int>`) |
| --- | --- |
| `Just(n/d)` | `(n, d)` for any nonzero signed `d` |
| `Nothing` | Any input with zero denominator. Constructors return `(0, 0)` on failure. |

Use `monad::kleisli::maybe::fraction(n, d)` to construct a checked fraction.
Numerators and denominators are unbounded. The adapter leaves successful
fractions unreduced. To compare fractions, test both denominators and compare
the cross products. In particular, `(0, 1)` is a successful zero.

`maybe::bind(n, d, next, observe)` passes a successful fraction to `next`.
On failure it calls `observe(0, 0)` directly. The continuation passes its
two output coordinates to the observer because the public `Fn` profile takes
scalar observations. To implement a map on rationals, the continuation and
observer must respect equivalent fractions. Programs may call `safediv::div`
directly when they need the resulting pair.

The [executable example](../../examples/packages/safediv/src/main.vast)
computes `(-3/4)/(2/5)`, composes the result with halving, and tests success,
failure and ordinary integer division in the same program. Run it from the
repository root.

```sh
vastitas build --manifest-path examples/packages/safediv/Vastitas.toml -o target/safediv
./target/safediv
```

The [general Kleisli construction](../../lean/VastitasOracle/KleisliCategory.lean)
forms the category of any selected lawful monad. With chosen coproducts
`X + E`, the extension of `f : X → Y + E` is the copair of `f` and the
error injection at `Y`. The [Maybe instance](../../lean/VastitasOracle/KleisliMaybe.lean)
uses ordinary functions and a one-point error type. Choosing an arbitrary
error type `E` gives the reference monad for `Result<X,E>` and retains the
error payload when composing. The
[division model](../../lean/VastitasOracle/SafeDiv.lean) identifies its
outcomes with `Result<X, DivisionByZero>` in both directions and proves
that the translations preserve composition. For a selected exact field
with a decidable zero test, success yields its ordinary quotient and proves
that the denominator is invertible. For `QQ`, the coordinate equations
hold for all integer pairs. Native execution is tested separately.

The general category and polymorphic result are Lean interfaces. The
executable Vastitas package specializes the reference carrier to rational
coordinates. A production source-level `Result<T,E>` belongs to the
[ADT design](https://github.com/MGYamada/Vastitas/issues/407).
