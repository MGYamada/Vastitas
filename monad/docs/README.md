# `monad` package

Declare a path dependency on [the package manifest](../Vastitas.toml) under
the alias `monad` to use its operational interface. The finite adapter derives
its arrow types and operations from a named, checked
[`std::category::Monad`](../../stdlib/docs/category.md) and its revision.

| Name | Kind | Contract |
| --- | --- | --- |
| `kleisli` | module | Apply the unit, bind, composition and lift of the selected Monad. [API and example](kleisli.md) |
| `kleisli::maybe` | reference module | Construct and sequence partial rational computations. [Reference representation](safediv.md) |
| `safediv` | reference module | Divide exact rationals with a single recoverable error. [API and example](safediv.md) |
