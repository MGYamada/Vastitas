# `monad::newmath`

This is the only joke library in `std`, `monad` and `nature`.
Choose any integer as the reciprocal of zero. The monad laws survive.
Your Meadows may leave.

Add the [monad package](../Vastitas.toml) as a dependency and import the
module with `use monad::newmath;`. The import alone changes no arithmetic.

```vast
let three = newmath 3 { 1 / 0 };
let six = newmath 3 { 2 / 0 };
let ordinary = newmath 0 { 1 / 0 };
let outside = 1 / 0;
```

The four values are 3, 6, 0 and 0. The [executable example](../../examples/packages/newmath/src/main.vast)
also exercises negative and arbitrary-precision parameters, nested scopes
and the integer Reader interface.

| Name | Kind | Contract |
| --- | --- | --- |
| `ask(k)` | function | Read the signed integer parameter. |
| `bind(k, first, next)` | function | Evaluate `first(k)` once, then call `next` with that result and the same `k`. |
| `div(k, a, b)` | function | Return the Euclidean quotient for nonzero `b` and `a * k` otherwise. All four `Int` and `Nat` operand pairs give `Int`. |
| `admits_meadow(k)` | function | Check whether the selected `1 / 0` agrees with ordinary Meadow inversion. |

The [block syntax](../../docs/language/expressions.md#scoped-division-with-newmath)
binds the parameter once. Infix division passes it to the [library](../src/newmath/mod.vast).
The literal-zero case restores the prelude, including the result type of
`Nat / Nat`. An explicit call to `std::operator::div` always uses the prelude.
Both operands are evaluated in order. There is no failure value, mutable
state, resource ownership or cleanup. The [safe division adapter](safediv.md)
continues to report division by zero.

## Rational arithmetic

The block changes the integer slash in its body. Calls to
[`QQ::inv` and `QQ::div`](../../stdlib/docs/algebra/field/QQ.md) still
use zero as the inverse of zero. To apply the chosen value to rational
arithmetic, pass the integer explicitly.

```vast
use monad::newmath;
use std::algebra::field::QQ;

fn main() -> Int {
    let k = newmath 3 { 1 / 0 };
    let first = QQ::inv_with_zero(k, QQ::zero());
    let second = QQ::inv_with_zero(k, first);
    let half = QQ::fraction(1, 2);
    let q = QQ::div_with_zero(k, half, QQ::zero());
    if QQ::eq(second, QQ::fraction(1, 3)) && QQ::eq(q, QQ::fraction(3, 2))
    { 0 } else { 1 }
}
```

The [conformance example](../../examples/packages/qq-newmath/main.vast)
checks both inverse equations and the ordinary operations side by side.
The [rational proof](../../lean/VastitasOracle/QQNewMath.lean) shows that
`admits_meadow(k)` agrees with the two equations holding for all rational
inputs. Every nonzero choice violates involution at zero.

## Where did the Meadows go?

Every ordinary Meadow satisfies `inv(0) = 0`. In a block,
`newmath::admits_meadow(1 / 0)` tests its policy. For both the Cauchy reals
and their complex pairs, the integer embedding is injective. Only zero
passes. The ordinary declarations still exist outside this local selection.

The [Lean model](../../lean/VastitasOracle/NewMath.lean) constructs the
Reader Kleisli triple for `Int → A` and proves its laws. The theorem
`admits_iff` relates the executable test to the selected Meadow's division.
`select?` restricts the existing nominal model lookup. At zero it returns
the original result. At every other integer it returns `none` for every
name. `fromChecked` applies this lookup to a checked source revision.
The theorem `select_iff` requires both the original model identity and
agreement at zero. This is a reference interpretation of the local choice.
The compiler keeps module-level model declarations unchanged.

```sh
lake build
lake -d lean build VastitasOracle.NewMath
target/lake/release/vastitas build --manifest-path examples/packages/newmath/Vastitas.toml -o target/newmath
./target/newmath
```
