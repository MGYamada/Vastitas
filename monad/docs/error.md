# `monad::error`

| Name | Kind | Contract |
| --- | --- | --- |
| `exit_status` | function | Turn `Ok(code)` into `pure(code)` and any `Err` of type `IOError` into `pure(1)`. |

Pass `exit_status` to `bind` as the last continuation of a fallible
[stream program](io.md). An exhaustive `match` can set a different policy.
The checker also supplies `recover(r, repair)`, which runs the named
repair function on an error, and `unwrap_or(r, fallback)`, which selects
an ordinary value.
