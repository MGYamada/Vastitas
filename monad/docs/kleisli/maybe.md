# `monad::kleisli::maybe`

This reference module represents `Maybe<QQ>` by a `Pair<Int>` of two
unbounded integer coordinates. A pair `(n, d)` with nonzero `d` represents
`Just(n/d)`, and any pair with zero denominator represents `Nothing`. See the
[module source](../../src/kleisli/maybe/mod.vast), and the
[representation and example](../safediv.md) of `monad::safediv`.

| Name | Kind | Contract |
| --- | --- | --- |
| `none()` | function | Return `(0, 0)`, the canonical failure. |
| `fraction(n, d)` | function | Return `(n, d)` when `d` is nonzero, and `(0, 0)` otherwise. The fraction stays unreduced. |
| `bind(n, d, next, observe)` | function | On a zero denominator, return `observe(0, 0)`. Otherwise return `next(n, d, observe)`, whose continuation passes the two coordinates of its result to `observe`. |
