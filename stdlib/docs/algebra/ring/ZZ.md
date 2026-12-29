# `std::algebra::ring::ZZ`

The [integer model](../../../src/algebra/ring/ZZ/mod.vast) uses `Int` as its
carrier. The map to and from `Int` is the identity. All inputs, intermediate
results and outputs use exact integer arithmetic.

| Name | Kind | Contract |
| --- | --- | --- |
| `zero()` | function | Return the additive identity 0. |
| `one()` | function | Return the multiplicative identity 1. |
| `neg(x)` | function | Return the additive inverse of `x`. |
| `add(x, y)` | function | Return the integer sum. |
| `mul(x, y)` | function | Return the integer product. |
| `Ring(x, y, z)` | function | Check the unit and inverse equations at `x` and the associativity and distributivity equations at `x, y, z`. |
| `CommRing(x, y, z)` | function | Also check that `x` and `y` commute under multiplication. |

The two predicates use the same equations as the [finite checks](../ring.md).
Each call checks one triple. The integer operations already have result type
`Int`, so no finite enumeration or closure bound is needed.

The [example](../../../../examples/packages/integer-ring/main.vast) uses
`ZZ::mul` to multiply the integers 2¹²⁸ and −2¹²⁸ and checks the exact result
against the literal for −2²⁵⁶.

## Checking the laws for all integers

The [Lean regression](../../../../scripts/check_integer_ring.lean) proves that
the five operations evaluate to the corresponding integer operations.
It also proves that both predicates evaluate to true for every triple of
integers. The bound in the statement concerns evaluator depth. It places
no restriction on the integers.

Run the proof from the repository root with the pinned Lean toolchain.

```sh
lake build vastitas-check
VASTITAS_TEST_CLI="$PWD/target/lake/release/vastitas-check" \
  lake test -- --file stdlib integer_ring_laws_on_checked_core --exact
```

The [test](../../../../tests/stdlib.lean) captures the frontend request for
the example on each run. The public checker produces the Indexed Core.
The proof assumes the frontend and the reflection of that Core through
Lean's `Repr`. The native example tests the compiled result separately.
