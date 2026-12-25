# `monad::kleisli`

This module applies a monad that you declare on a finite category.
Choose a named instance of the [`std::category::Monad` schema](../../stdlib/docs/category.md).
The compiler checks its laws, and four functions compute with its tables.

Add the [monad package](../Vastitas.toml) as a dependency and name a view of
your monad `M` on the category `C`. The view alone computes nothing.

```vast
indexed instance K : monad::kleisli::Kleisli = finite_kleisli(M);
indexed instance Triple : monad::kleisli::KleisliTriple = finite_kleisli_triple(M);

let u: Hom<K, Obj::lo, Obj::lo> = monad::kleisli::unit::<Triple, Obj::lo>();
let bound = monad::kleisli::bind::<K, Obj::lo, Obj::lo, Obj::hi>(u, C::up);
let composite = monad::kleisli::compose::<K, Obj::lo, Obj::lo, Obj::hi>(C::up, u);
let lifted = monad::kleisli::lift::<Triple, Obj::hi, Obj::hi>(C::rightId);
```

For the closure monad on the chain `lo < hi`, the four values are `C::up`,
`C::up`, `C::up` and `C::rightId`. The [executable example](../../examples/packages/finite-kleisli/src/main.vast)
declares the category and the monad and compares the four arrows and the
functor action.

In the signatures below, `T X` denotes the selected functor's action on `X`.
The functions take arrows as ordinary arguments and return arrows of the same
category.

| Name | Kind | Contract |
| --- | --- | --- |
| `Kleisli` | finite schema | A view `K` selects a named Monad on `C`. Its `Hom<K, X, Y>` is the base fiber `Hom<C, X, T(Y)>`. |
| `KleisliTriple` | finite schema | A triple selects the same Monad's object action, unit and extension. Pass it as an explicit Monad index. |
| `unit()` | function | At a static object `X`, return the selected unit component from `X` to `T X`. |
| `extend(f)` | function | Given `f` from `X` to `T Y`, return `μ_Y ∘ T(f)` from `T X` to `T Y`. |
| `bind(p, f)` | function | Given `p` from `S` to `T X` and `f` from `X` to `T Y`, return the composite of `p`, then `T f`, then the multiplication at `Y`. |
| `compose(g, f)` | function | Compose Kleisli arrows in the order `f` then `g`. |
| `lift(f)` | function | Follow an ordinary arrow `f` with the unit at its target. |
| `maybe` | reference module | Construct and sequence partial rational computations. [API](kleisli/maybe.md) |

A call becomes lookups in the checked object and arrow tables, the unit and the
multiplication of the selected instance. The [library](../src/kleisli/mod.vast)
holds the lookups. A view selects the named instance, including its unit and
multiplication, so two structures with the same functor can have different
extensions. There is no failure value, mutable state, resource ownership or
cleanup. The [operational adapter contract](https://github.com/MGYamada/Vastitas/issues/206)
and the [LLVM preview](../../docs/guide/cli.md#llvm-preview) cover the two
MidIR phases of the specialized functions.

An argument can also be a producer:

- A named, capture-free function may compute an arrow argument. In
  `bind(p, next())` the caller evaluates `next()` once and passes its returned
  tag as the second argument to `bind`.
- An ordinary function can receive `k: Fn<(), Hom<C, X, Y>>` and pass it
  directly to `bind(p, k)` when its result inhabits the second parameter's
  fiber. The selected forwarding method calls `k()` once. See the
  [direct forwarding fixture](../../llvm/fixtures/kleisli-forward/main.vast)
  and the [explicit invocation fixture](../../llvm/fixtures/kleisli-callback/main.vast).
- In `compose(g, f)` either or both operands can be producers. The caller
  evaluates the two argument expressions from left to right, then the method
  invokes each producer in parameter order. The mathematical composite applies
  the arrow from `f` first.

## Where are the other monads?

A Kleisli triple has a type or object `T X` for each `X`, a unit and an
extension. The other modules of this package are triples too, on the types of
the language in place of a finite category. Each has its own `bind`, because a
finite table cannot hold the functions between them.

| Module | Computation of `A` | `unit(a)` | `bind` |
| --- | --- | --- | --- |
| `monad::kleisli` | An arrow into `T A` of a finite category | The unit component at `A` | Follow with `T f`, then with the multiplication |
| [`monad::newmath`](newmath.md) | `Int -> A`, a Reader of the value of `1 / 0` | Ignore the parameter | Pass the same parameter to both parts |
| [`monad::float`](float.md) | `C -> A × W`, a Reader–Writer of a floating-point context and its flags | Return `a` with the empty record | Pass the same context and join the records |
| [`maybe`](kleisli/maybe.md) | `A`, or a recoverable error | Return `a` | Stop at the first error |

In each of them the composite of `f`, then `g` at `a` is `bind(f(a), g)`. The
signatures differ in how a function value represents a computation. The
[Lean model](../../lean/VastitasOracle/KleisliTriple.lean) of a triple is the
same for all four, and its laws give the laws of the monad and of the
Kleisli category. For a finite instance, the theorem `checked_kleisli` in
[`FiniteKleisli.lean`](../../lean/VastitasOracle/FiniteKleisli.lean) derives
those laws from the tables of a checked source revision. The mathematical
Kleisli hom from `A` to `B` is `Hom<C, A, T(B)>`. Its extension sends `f` to
`μ_B ∘ T(f)`, and composing that extension with `p` gives `bind(p, f)`.
The [Maybe reference adapter](safediv.md) specializes the construction to
partial functions on rational numbers.

```sh
lake -d lean-kernel build
lake -d lean build VastitasOracle.FiniteKleisli
cargo run --locked -- build --manifest-path examples/packages/finite-kleisli/Vastitas.toml -o target/finite-kleisli
./target/finite-kleisli
```
