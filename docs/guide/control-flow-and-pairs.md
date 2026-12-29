# Control flow and pairs

This chapter covers the parts of a function that choose and repeat:
conditions, `if`, variables that change, and loops. It shows which loops the
compiler accepts and why a function cannot call itself. It ends with the
pair, a value that holds two numbers.

## Conditions

A condition is an expression of type `Bool`. Comparisons produce one:

| Operators | Operands |
| --- | --- |
| `==` `!=` | Two values of one scalar type |
| `<` `<=` `>` `>=` | Two `Nat` values, or two `Int` values |

The rule of [Chapter 2](values-and-functions.md#nat-and-int-stay-apart)
holds here too: a comparison never mixes a `Nat` with an `Int`.

Three operators combine conditions: `!c` is true when `c` is false,
`a && b` when both are true, and `a || b` when at least one is true.
Arithmetic binds more tightly than a comparison, a comparison more tightly
than `&&`, and `&&` more tightly than `||`. So `low <= x && x <= high`
needs no parentheses.

Comparisons do not chain. In
[`examples/reject/expressions/chained-comparison.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/reject/expressions/chained-comparison.vast)
a function tests whether `b` lies between `a` and `c`:

```vast
{{#include ../../examples/reject/expressions/chained-comparison.vast}}
```

```text
{{#include ../../examples/reject/expressions/chained-comparison.stderr}}
```

`a < b && b < c` says what the function means.

## Conditionals

`if` chooses one of two blocks by a condition.
[`examples/book/values/arithmetic.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/values/arithmetic.vast)
has one:

```vast
{{#include ../../examples/book/values/arithmetic.vast}}
```

```sh
target/lake/release/vastitas build examples/book/values/arithmetic.vast -o target/arithmetic
./target/arithmetic
```

```text
built target/arithmetic
value * 10 = 1234567890123456789012345678900
```

The condition `twice(21) == 42 && !(3 > 4)` is true, so the value of the
`if` is the value of its first block, `0`, and the executable exits with
status 0.

This `if` is an expression. It always has a value, and two rules follow from
that:

- `else` is required. Without it, the `if` has no value when the condition
  is false.
- Both blocks have the same type, which is the type of the `if`.

In
[`examples/reject/expressions/if-without-else.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/reject/expressions/if-without-else.vast)
a function gives a value for negative numbers only:

```vast
{{#include ../../examples/reject/expressions/if-without-else.vast}}
```

```text
{{#include ../../examples/reject/expressions/if-without-else.stderr}}
```

An `if` may stand wherever an expression may stand, such as the right side
of a `let`:

```vast
let size = if n > 2 { 40 } else { 0 };
```

`else if` continues with another condition. It is short for an `else` block
whose result is another `if`:

```vast
{{#include ../../examples/book/expressions/sign.vast:sign}}
```

## Variables that change

A binding of `let` keeps its value. `let mut` binds a
[*mutable variable*](../appendix/glossary.md#mutable-variable), and an
assignment `x = e;` gives it another value. `if` without `else` can then
decide whether to make a change:

```vast
{{#include ../../examples/book/statements/mutable-variables.vast:clamp}}
```

These two `if`s are statements. They have no value, so they need no `else`,
and their blocks end in an assignment and not in an expression.

A mutable variable holds a `Bool`, a `Nat`, an `Int`, an integer pair or a
[represented scalar](../language/types.md#represented-scalar-types). A parameter
does not change. `clamp` copies `x` into the variable `result` for that
reason.

## Loops

`for` repeats a block for each integer of a range. `1..=n` holds 1 to `n`,
and `1..n` stops before `n`. `while` repeats a block as long as a condition
is true.
[`examples/book/statements/loops.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/statements/loops.vast)
has one of each:

```vast
{{#include ../../examples/book/statements/loops.vast}}
```

```sh
target/lake/release/vastitas build examples/book/statements/loops.vast -o target/loops
./target/loops
```

The executable writes `385` to standard output and `5` to standard output,
and it exits with status 0. The sum of the first ten squares is 385, and 5 is
the smallest natural whose square is at least 17.

`loop` repeats a block until a `break` leaves it. `break d;` also gives the
loop a value, here the result of the function:

```vast
{{#include ../../examples/book/statements/leaving-loops.vast:divisor}}
```

`continue` skips the rest of the block and starts the next iteration. This
function counts the primes below `n`:

```vast
{{#include ../../examples/book/statements/leaving-loops.vast:primes}}
```

## Loops that the compiler accepts

Every loop of an accepted program ends. A `for` ends because its range is
fixed before the first iteration. For `while` and `loop`, the compiler looks
for a number that each iteration makes smaller and that a condition keeps from
being negative. In `ceil_sqrt` this number is `n - i`: `i` grows and the
condition `i < n` stops it at `n`.

The number can shrink by more than one at a time. In
[`examples/book/statements/loops-that-end.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/statements/loops-that-end.vast)
Euclid's algorithm replaces `b` by the remainder of a division by `b`, and a
bisection halves the distance `high - low`:

```vast
{{#include ../../examples/book/statements/loops-that-end.vast:gcd}}

{{#include ../../examples/book/statements/loops-that-end.vast:root}}
```

The program prints `21` and `1414`.

In
[`examples/reject/statements/no-progress.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/reject/statements/no-progress.vast)
one path through the loop leaves `i` as it is:

```vast
{{#include ../../examples/reject/statements/no-progress.vast}}
```

```text
{{#include ../../examples/reject/statements/no-progress.stderr}}
```

The diagnostic points at the `continue`. Once `i` is 3, the loop never ends.
`i = i + 1;` before the `continue` repairs the program, and so does a `for`
loop over `0..n`.

The compiler also rejects some loops that end, because it compares only sums of
variables with integer factors.
[Loops that end](../language/statements.md#loops-that-end) gives the exact
rule and an example. A `for` loop with a `break` often does the same work: its range is an
upper bound for the number of steps.

## No recursion

A function cannot repeat a step by calling itself.
[`examples/reject/functions/mutual-recursion.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/reject/functions/mutual-recursion.vast)
tries it with two functions that call each other:

```vast
{{#include ../../examples/reject/functions/mutual-recursion.vast}}
```

```text
{{#include ../../examples/reject/functions/mutual-recursion.stderr}}
```

The compiler finds the cycle in the calls. It does not matter whether a run
of the program would leave the cycle.

Together the rules on loops and on calls mean that every call of every
function ends.

## Pairs

A pair holds two values of one integer type. `Pair<Int>` is the type of a
pair of integers, and `Pair<Nat>` of a pair of naturals. Three built-in
functions work with pairs:

| Call | Value |
| --- | --- |
| `pair(x, y)` | The pair of `x` and `y`, which have the same type |
| `pair_first(p)` | The first component of `p` |
| `pair_second(p)` | The second component of `p` |

A pair lets a function return two results.
[`examples/book/types/pair-result.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/types/pair-result.vast)
returns two numbers in order:

```vast
{{#include ../../examples/book/types/pair-result.vast}}
```

```sh
target/lake/release/vastitas build examples/book/types/pair-result.vast -o target/pair-result
./target/pair-result
```

The executable writes these lines and exits with status 0:

```text
ordered(50, 8) = (8, 50)
pair_second(bounds) - pair_first(bounds) = 42
```

`ordered(50, 8)` is the pair of 8 and 50, and `main` subtracts its first
component from its second. The `if` in `ordered` chooses between two pairs.
A pair can be an argument, a result, the value of a binding and the value of
an `if`.

## Literals in a pair

`pair` finds the type of each argument without looking at the place of the
call. A bare literal is an `Int` there, so `pair(0, 1)` is a `Pair<Int>`,
even where the program asks for a `Pair<Nat>`:

```vast
{{#include ../../examples/reject/types/pair-literals.vast}}
```

```text
{{#include ../../examples/reject/types/pair-literals.stderr}}
```

The note gives the repair. Bind the naturals first, so that each argument
has the type `Nat` on its own:

```vast
let a: Nat = 0;
let b: Nat = 1;
let p: Pair<Nat> = pair(a, b);
```

Pairs are limited. The two components have the same type, and that type is
`Nat` or `Int`. There is no pair of Booleans, no pair of pairs and no pair
of a `Nat` with an `Int`. Pairs have no `==`, so a program compares the
components.

Later chapters use pairs for two results that belong together. In
[Chapter 4](dispatch.md), `promote` returns its two arguments in one common
type. In [Chapter 8](affine-geometry.md), a pair holds the numerator and
the denominator of a fraction.

> **What is checked.** The kernel checks that every condition is a `Bool`,
> that the two blocks of every `if` have one type, that every loop makes
> a number smaller that is not negative, and that no function reaches itself through calls.
> It checks these rules in every function,
> including one that `main` never calls.
> [Termination](../language/guarantees.md#termination) states the guarantee
> that follows and says what is tested and what is proved.

## See also

- [`if` expressions](../language/expressions.md#if-expressions): the rules
  of conditions, branches and `else if`.
- [Operator expressions](../language/expressions.md#operator-expressions):
  comparisons, the Boolean operators and their grouping.
- [Assignments](../language/statements.md#assignments) and
  [`if` statements](../language/statements.md#if-statements): the rules of
  mutable variables and of `if` without a value.
- [`for` statements](../language/statements.md#for-statements),
  [`while` and `loop` statements](../language/statements.md#while-and-loop-statements)
  and [Loops that end](../language/statements.md#loops-that-end): the rules
  of loops.
- [Calls](../language/functions.md#calls): the rule against recursion.
- [Pair types](../language/types.md#pair-types) and
  [Built-in functions](../language/expressions.md#built-in-functions): the
  rules of pairs and of `pair`, `pair_first` and `pair_second`.
- [Literal expressions](../language/expressions.md#literal-expressions): why
  the arguments of `pair` take no expected type.
