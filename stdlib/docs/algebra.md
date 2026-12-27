# `std::algebra`

The [algebra package](../src/algebra/Vastitas.toml) depends only on
[category](category.md). Its [root](../src/algebra/mod.vast) exports one module.

| Name | Kind | Contract |
| --- | --- | --- |
| `group` | module | [Products, identity and equations](algebra/group.md) on endomorphisms in a selected finite category. |

The [finite group example](../../examples/packages/finite-group) supplies
the models and inverse witnesses. Importing the standard library alone
loads none of those tables.
