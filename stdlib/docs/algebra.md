# `std::algebra`

The [algebra package](../src/algebra/Vastitas.toml) depends only on
[category](category.md). Its [root](../src/algebra/mod.vast) exports three modules.

| Name | Kind | Contract |
| --- | --- | --- |
| `group` | module | [Products, identity and equations](algebra/group.md) on endomorphisms in a selected finite category. |
| `ring` | module | [Ring and commutative ring laws](algebra/ring.md) on finite carriers and the integers. |
| `field` | module | [The rational meadow](algebra/field.md) with total division. |

The [finite group example](../../examples/packages/finite-group) supplies
the models and inverse witnesses. Importing the standard library alone
loads none of those tables.
