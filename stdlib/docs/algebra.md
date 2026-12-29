# `std::algebra`

The [algebra package](../src/algebra/Vastitas.toml) has no dependencies.
Its [root](../src/algebra/mod.vast) exports three modules.

| Name | Kind | Contract |
| --- | --- | --- |
| `group` | module | [Products, identity and equations](algebra/group.md) on endomorphisms in a selected finite category. |
| `ring` | module | [Ring and commutative ring laws](algebra/ring.md) on finite carriers and the integers. |
| `field` | module | [The rational meadow](algebra/field.md) with total division. |

Use `std::algebra` through the standard library or depend directly on
`stdlib/src/algebra`. With the dependency alias `algebra`, import
`algebra::group`, `algebra::ring::ZZ` and `algebra::field::QQ` as in the
[standalone test](../../tests/fixtures/finite-group/standalone.vast).

The [finite group example](../../examples/packages/finite-group) supplies
the models and inverse witnesses. Importing the standard library alone
loads none of those tables.
