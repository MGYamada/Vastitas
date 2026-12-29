# `std::algebra::ring`

The [module](../../src/algebra/ring/mod.vast) checks a finite interpretation
of the unital ring laws. Supply the size `n`, the codes `zero` and `one`
(all `Int`), and three functions. The carrier consists of the integers
`0 <= x < n`. The identity codes may coincide. The function `opposite` has
type `Fn<Int, Int>` and both `plus` and `times` have type `Fn<(Int, Int), Int>`.

| Name | Kind | Contract |
| --- | --- | --- |
| `Ring(n, zero, one, opposite, plus, times)` | function | Return whether the operations give a unital ring. Multiplication may be noncommutative. |
| `CommRing(n, zero, one, opposite, plus, times)` | function | Require `Ring` on those same arguments and check that multiplication commutes. |
| `ZZ` | module | [The integer ring](ring/ZZ.md) using exact `Int` operations. |

Both functions return `Bool`. They reject an empty carrier, an identity
outside the carrier or an operation that leaves it. They check both identities
on both sides, both additive inverse equations, both associativity laws and
both distributive laws. Additive commutativity follows by expanding
`(1 + 1)(x + y)` in two orders and cancelling the outer terms.

The check takes at most a cubic number of calls to the supplied functions.
It builds no operation tables. The result concerns the supplied codes and
functions only. It carries no nominal model identity or proof certificate.

The [executable example](../../../examples/packages/finite-ring/main.vast)
checks the zero ring, the integers modulo four and the two-by-two matrices
over the two-element field. The matrix units satisfy `E12 E21 = E11` and
`E21 E12 = E22`, so only `Ring` succeeds for the matrices. From the repository
root, run

```sh
python3 scripts/build_stdlib_package.py
python3 scripts/check_conformance_corpus.py --run --case package.finite-ring
```
