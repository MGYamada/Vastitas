# `std::algebra::group`

The [module](../../src/algebra/group/mod.vast) declares its own
`finite_category` schema, `group::Model`. A group gives a category with one
object and an invertible arrow for each element. The endomorphisms of any
object form a monoid. Its invertible elements form a group.

The functions take endomorphisms of one object `X` in an instance `C` of
`group::Model`. All arrow arguments have type `Hom<C, X, X>`. Two models
on the same carrier have distinct arrow types. Equality compares arrows
in that type. The schema is nominal. A model declared with
[`std::category::Category`](../category.md) cannot fill this parameter.

| Name | Kind | Contract |
| --- | --- | --- |
| `Model` | finite schema | Supply objects, arrows, endpoints, identities and composition. Invertibility requires separate evidence. |
| `one()` | function | Return the identity of the selected object. Supply both indices with `group::one::<C, X>()`. |
| `mul(g, f)` | function | Return the composite that applies `f` first and `g` second. |
| `is_inverse(g, h)` | function | Check that both `gh` and `hg` equal the identity. |
| `commutes(g, h)` | function | Check `gh = hg`. |
| `conjugates(g, x, y)` | function | Check `gx = yg`. For invertible `g`, this says `y = gxg⁻¹`. |
| `is_commutator(g, h, z)` | function | Check `zhg = gh`. For invertible `g` and `h`, this says `z = ghg⁻¹h⁻¹`. |

Import `std::algebra::group` and qualify `group::mul` to distinguish it
from the operator family. The [demo](../../../examples/packages/finite-group/main.vast)
multiplies two transpositions. With `pABC` denoting the images of 0, 1 and 2,
`group::mul(S3::p021, S3::p102)` returns `S3::p201`. Swapping the arguments
gives `S3::p120`.

## Run the examples

From the repository root with the built compiler on the path, run

```sh
python3 scripts/build_stdlib_package.py
vastitas check --manifest-path examples/packages/finite-group/Vastitas.toml
vastitas build --manifest-path examples/packages/finite-group/laws/Vastitas.toml -o target/group-laws
./target/group-laws
```

The [standalone test](../../../tests/fixtures/finite-group/standalone.vast)
uses only the algebra package. The examples also import `Iso` and `Functor`
from [`std::category`](../category.md) to check inverse pairs and maps.

The [law tests](../../../examples/packages/finite-group/laws/main.vast)
exit with 0 when all checks pass. They enumerate the trivial group, the
cyclic group of order three, XOR and XNOR on the same two tags, and the
permutation group on three points. They exercise 14 elements, 54 ordered
pairs and 260 triples across the five models. They check bit flip in both
directions and identify the kernel of the sign map with the image of the
cyclic group in the permutation group.

## What the checker establishes

The [finite category checker](../../../docs/indexed-source.md#finite-carriers-and-tables)
checks total composition, the identities and associativity. Each
[`Iso` witness](../../../examples/packages/finite-group/models/src/s3.vast)
checks the two inverse equations for its selected pair. The example
functions select a witness for each element. The executable tests check
those selections. The [regressions](../../../tests/stdlib_group.lean)
include a function that selects a valid witness for the wrong element.

The type `Hom<C, X, X>` alone gives no guarantee that every arrow is
invertible. For example, a constant map to the unit can reverse products
even in the [Boolean AND monoid](../../../tests/fixtures/finite-group/monoid.vast).
The general named group model and an independent certificate covering the
whole table and its implementation remain open in
[#311](https://github.com/MGYamada/Vastitas/issues/311) and
[#402](https://github.com/MGYamada/Vastitas/issues/402).
