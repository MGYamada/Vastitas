# `std::algebra::field`

The [module](../../src/algebra/field/mod.vast) provides the rational meadow.
A meadow is a commutative ring with a total inverse satisfying
`inv(inv(x)) = x` and `x * (x * inv(x)) = x` for every `x`, including zero.
Putting `x = inv(0)` in the second equation and applying the first gives
`inv(0) = 0`. Division is multiplication by this inverse.

| Name | Kind | Contract |
| --- | --- | --- |
| `QQ` | module | [Exact rational arithmetic](field/QQ.md) with integer pairs. |
| `Meadow` | re-export | `QQ::Meadow(x, y, z)` checks the commutative ring and inverse equations at the given rationals. |

Only the rational model is available. The interface supplies no field
predicate or cancellation assumption.
