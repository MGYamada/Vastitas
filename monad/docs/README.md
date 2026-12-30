# `monad` package

Declare a path dependency on [the package manifest](../Vastitas.toml) under
the alias `monad` to use its operational interface. The finite adapter derives
its arrow types and operations from a named, checked
[`std::category::Monad`](../../stdlib/docs/category.md) and its revision.

The [float reference profiles](#float-reference-profiles) below give proofs for the four fixed binary32 and binary64 profiles over the exact real and complex Meadows.
The module `float` computes with the two real ones.

| Name | Kind | Contract |
| --- | --- | --- |
| `fs` | module | Open files by path and transfer whole files. [API](fs.md) |
| `io` | module | Read and write standard streams and open files in a delayed computation. [API and example](io.md) |
| `error` | module | Consume a fallible result and choose an exit status. [API](error.md) |
| `kleisli` | module | Apply the unit, bind, composition and lift of the selected Monad. [API and example](kleisli.md) |
| `float` | module | Compute with `F32<RR>` and `F64<RR>` in one block. [API and example](float.md) |
| `safediv` | reference module | Divide exact rationals with a single recoverable error. [API and example](safediv.md) |
| `newmath` | joke library | Choose the value of `1 / 0` for one block. [API and example](newmath.md) |

## Float reference profiles

These fixed reference profiles say what the operations of
[`monad::float`](float.md) return. The module has the two real profiles and
runs them as `NativeFast`. The two complex profiles are proof-only.

The proof oracle interprets four instances of the profile family in
[#1002](https://github.com/MGYamada/Vastitas/issues/1002). A profile fixes a
precision, a named exact Meadow, round-to-nearest with ties to even, the
reference arithmetic graphs and five sticky IEEE exception flags.

| Profile | Represented value | Executable input to rounding | Finite decoded value |
| --- | --- | --- | --- |
| `F32<RR>` | One binary32 word | Rational | Cauchy real |
| `F64<RR>` | One binary64 word | Rational | Cauchy real |
| `F32<CC>` | Two binary32 words | Gaussian rational | Pair of Cauchy reals |
| `F64<CC>` | Two binary64 words | Gaussian rational | Pair of Cauchy reals |

### Computations and observations

For a fixed profile `p`, a computation on a result type `A` has the form
`Unit → Local A`. The result contains a value and five flags. `pure` copies
its input and returns empty flags. It preserves both zero signs and every NaN
payload. `bind` passes the value to its continuation and combines the flags
by bitwise union. The equality in the laws observes the represented bits and
all flags. IEEE numerical comparison is a separate operation.

`triple_laws` and `monad_laws` give the Kleisli and functor laws for arbitrary
Lean result types. `independent` proves that exchanging two independent
reference computations preserves both results and flags. Arithmetic expressions
still use their chosen evaluation order. Real division uses `realDiv`, and
complex division uses the ordered 20-step graph proved by `Complex.div_ordered`.
The SafeFloat audit projects to the same sticky flags. A checked SafeFloat
division can short-circuit; FastFloat and native execution have their own policies.

### Exact Meadows and numerical evidence

`fromChecked` resolves a named Meadow and its carriers from a checked source
revision. The real carrier is the Cauchy completion of the rationals. The
complex carrier is a pair of these reals. Both carry the proved exact Field
and Meadow structures. Inversion on arbitrary Cauchy reals uses classical choice.
On the rational and Gaussian rational subfields, inversion and totalized division
are executable. `Coordinate.embed_inv` and `Coordinate.embed_div` prove that
these results embed into the corresponding exact operations.

`round` converts a rational presentation explicitly, componentwise for complex
values. `decode` returns an exact value for finite inputs; either nonfinite
component gives `none`. The first certified function is negation. For every
represented input it flips the sign of each component, raises no flags, and
satisfies `decode(negBits(x)) = map(exactNeg, decode(x))`. These zero-error
certificates compose by Kleisli bind. The separate `div_zero` theorem proves
agreement with Meadow division for every finite numerator and every choice of
zero signs in the divisor. A general accuracy bound for rounded arithmetic
would require further evidence.

The [Lean definitions and certificates](../../lean/VastitasOracle/FloatProfile.lean)
are proof-only. The [executable Meadow example](../../examples/packages/coordinate-meadow/src/main.vast)
declares both exact models in pure Vastitas. It computes reciprocals with
integer-pair coordinates, including the inverse of $(3+4i)/2$, which is
$(6-8i)/25$. Running the example checks those concrete values. The [coordinate
proofs](../../lean/VastitasOracle/CoordinateMeadow.lean) concern their exact
mathematical operations.

```sh
lake -d lean build VastitasOracle.FloatProfileRegression
lake test -- --file exact_affine_models rational_coordinates_execute_totalized_real_and_complex_inverse
```
