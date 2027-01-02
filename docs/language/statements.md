# Statements

A **statement** occurs at the beginning of a
[block expression](expressions.md#block-expressions), before its result.
`let` and `unpack` bind names. An assignment changes a mutable variable, and
`if`, `for`, `while` and `loop` choose and repeat other statements.

In [macros and IO](macros-and-io.md), an expression followed by `;` must
have type `Unit`. Discard an ordinary value explicitly with `let _ = e;`.
Handle a whole `Result` and consume each `StdIO` action on every path.

The grammar below covers statements of indexed callbacks and ordinary
functions. [Stream methods](programs.md#showing-values-with-show) can
write a value in a callback, including a line in a loop.
[Standard IO functions](programs.md#standard-io) also allow a sequence
of `let` bindings that move actions into the final result.
The body of a resource function consists of other
statements, the
[resource statements](../storage/resource-programs.md#resource-statements),
which this chapter does not cover.

> **Syntax**
>
> ```text
> Statement -> LetStatement | AssignmentStatement | IfStatement
>     | ForStatement | WhileStatement | LoopStatement | BreakStatement | ContinueStatement
>     | UnpackStatement | ShowStatement | PrintlnStatement | FloatExpression
> ```

## Scopes of bindings

A **binding** is a name that a statement or a parameter list introduces. A
binding is visible from the end of its statement to the end of the block that
contains the statement, including the blocks nested in it. A parameter is a
binding that is visible in the whole body of its function or lambda. The
index of a [`for` statement](#for-statements) is visible in the body of the
loop. The rules
of this section apply to parameters and to the names that statements bind.

Rules:

- A binding must not reuse a name that is visible at its statement: another
  parameter, or a binding of the same block or of an enclosing block. Reuse is
  an error (`E_DUPLICATE`). The language has no shadowing.
- A lambda is the exception to the code of the previous rule. A parameter or
  a binding of a lambda that reuses a name that is visible outside the lambda
  is an error (`E_SHADOW`), as
  [Lambdas](../stage1b.md#lambdas-and-their-names) says. Among the parameters
  and bindings of one lambda, the previous rule holds (`E_DUPLICATE`).
- A binding with a name of the namespace of its module is an error
  (`E_SHADOW`). [Names of items](items.md#names-of-items) lists that
  namespace: the items with a name, and in manifest mode the child modules,
  the names that `use` binds and the dependency aliases.
- The name `_` binds nothing. `let _ = e;` evaluates `e` and discards its
  value, so a block can contain it more than once. `_` is no expression
  (`E_NAME`).
- [Reserved names](lexical-structure.md#reserved-names) says which names a
  binding must not have.
- Blocks that do not contain one another may bind the same name. The two
  branches of an `if` are such blocks.

[Lambdas](../stage1b.md#lambdas-and-their-names) also gives the rule against
a reference from a lambda to a binding outside it.

In this program the two blocks bind `step` once each:

```vast
{{#include ../../examples/book/statements/bindings.vast}}
```

The executable writes `first + second - base = 42` and exits with status 0.
A block that binds a name of its enclosing block is an error:

```vast
{{#include ../../examples/reject/statements/nested-rebinding.vast}}
```

```text
{{#include ../../examples/reject/statements/nested-rebinding.stderr}}
```

The second binding of `value` repeats a name in the same block.

```vast
{{#include ../../examples/reject/declarations/duplicate-local.vast}}
```

```text
{{#include ../../examples/reject/declarations/duplicate-local.stderr}}
```

## `let` statements

> **Syntax**
>
> ```text
> LetStatement -> `let` `mut`? IDENTIFIER ( `:` Type )? `=` Initializer `;`
> Initializer -> Expression | LoopExpression
> ```

`let x = e;` evaluates `e` once and binds `x` to its value. With a type
annotation, `let x: T = e;` also states the type of `x`. `let mut x = e;`
binds a **mutable variable**, whose value an
[assignment](#assignments) can change.

Rules:

- With an annotation, the expression must have the annotated type. Another type
  is an error (`E_TYPE`). The annotation is the expected type of the
  expression, which decides the type of an
  [integer literal](expressions.md#literal-expressions).
- Without an annotation, the binding has the type of its expression.
- The binding begins after its expression. An expression that refers to the
  name that its own statement binds is an error (`E_NAME`): the name is
  unknown there.
- A binding without `mut` keeps its value.
- A mutable variable must have the type `Bool`, `Nat`, `Int`, `Pair<Nat>`,
  `Pair<Int>` or a [represented scalar](types.md#represented-scalar-types).
  Another type is an error (`E_TYPE`).

```vast
let n: Nat = 2;
let total = n * 3;
```

Here `total` has type `Nat`, the type of `n * 3`.

## Assignments

> **Syntax**
>
> ```text
> AssignmentStatement -> IDENTIFIER `=` Initializer `;`
> ```

`x = e;` evaluates `e` and gives its value to the mutable variable `x`. The
expression reads the old value of `x`.

Rules:

- The name must be a mutable variable. A name that is not visible is an error
  (`E_NAME`). A binding without `mut`, a parameter and the index of a `for`
  statement are errors (`E_TYPE`).
- The expression must have the type of the variable. Another type is an error
  (`E_TYPE`).
- An assignment must stand in the block that declares the variable, in a block
  of an [`if` statement](#if-statements) or of a loop in that block, or in a
  block that is the result of such a block or a branch of an `if` there. An
  assignment to an outer variable inside another expression, such as a block
  after `let y =`, is an error (`E_UNSUPPORTED`).
- A lambda must not assign to a variable outside it (`E_CAPTURE`).
- `x += e;` and the similar forms `-=` and `*=` are errors (`E_UNSUPPORTED`).

```vast
{{#include ../../examples/book/statements/mutable-variables.vast:clamp}}
```

This program assigns to a binding without `mut`:

```vast
{{#include ../../examples/reject/statements/immutable-assignment.vast}}
```

```text
{{#include ../../examples/reject/statements/immutable-assignment.stderr}}
```

## Floating-point statements

A [`float NativeFast` block](expressions.md#floating-point-blocks-with-float)
of type `Unit` can stand before another statement or a block result.
At the start of a statement, a block without a value ends before a following
`(`. The parentheses start a separate expression. The brackets after a block
at the start of a statement follow the rule of an
[`if` with `else`](#if-statements): one expression without a comma reads an
[item](expressions.md#vector-expressions) of the value of the block, and
`[]` or a comma after the first expression begins a vector expression after
the statement. `.len()` and `.get(…)` after the block read its value. Changes to
outer mutable variables survive the block. The floating-point profile and local
bindings end at its closing brace. Inside a loop, `break` and `continue` still
refer to the enclosing loop.

## `if` statements

> **Syntax**
>
> ```text
> IfStatement ->
>     `if` Expression StatementBlock
>     | `if` Expression BlockExpression `else` ( BlockExpression | IfStatement )
> StatementBlock -> `{` Statement* StatementBlock? `}`
> ```

An `if` statement evaluates its condition and runs the block that the
condition selects. Without `else`, it runs nothing when the condition is
`false`. It has no value. The [`if` expression](expressions.md#if-expressions)
has one.

An `if` at the beginning of a statement is the result of the block when the
block ends after it. An `if` with `else` is also an expression when a binary
operator or `(` follows it, unless the token is `-` or `(` and no branch has a
value. In every other case it is a statement. For this rule, a branch has no
value when it ends in one of these forms:

- a statement or `()`;
- a block without a value, or an `if` whose branches have none;
- a `loop` that no `break` with an expression leaves.

After an `if` with `else` at the beginning of a statement, the text between
`[` and `]` decides what the brackets mean:

- One expression without a comma, as in `[i]`, reads an
  [item](expressions.md#vector-expressions) of the value of the `if`. The
  `if` is an expression then, and its branches must have a value.
- No expression, as in `[]`, or a comma after the first expression, as in
  `[i,]` and `[i, j]`, begins a vector expression. The `if` is a statement
  then.

After an `if` without `else`, and after a `for`, a `while` or a `loop`
statement, `[` always begins a vector expression.

No statement begins with `.`. So `.len()` and `.get(…)` after an `if` with
`else` at the beginning of a statement read the value of the `if`, which is
an expression then.

Rules:

- The condition must have type `Bool`. Another type is an error (`E_TYPE`).
- The blocks of an `if` statement must have type `Unit`. Another type is an
  error (`E_TYPE`).
- In an `if` without `else`, a block that ends in an expression other than
  `()`, a block or an `if` is an error (`E_PARSE`), because the compiler
  expects `else` after it.
- The limit on the conditions of a chain is the limit of
  [`if` expressions](expressions.md#if-expressions).

## `for` statements

> **Syntax**
>
> ```text
> ForStatement -> `for` IDENTIFIER `in` Expression ( `..` | `..=` ) Expression BlockExpression
> ```

`for i in a..b { … }` runs its body once for each integer from `a` up to, but
not including, `b`. `a..=b` includes `b`. The integers come in increasing
order. The body does not run when the range holds no integer. The index
`i` is a binding of the body. The name `_` binds nothing.

Rules:

- The loop evaluates `a` and then `b`, each once, before the first iteration.
- Both bounds must have type `Nat`, or both type `Int`. Other types are an
  error (`E_TYPE`). The index has the type of the bounds.
- A `for` statement over anything but a range is an error (`E_UNSUPPORTED`).
  So is a range in parentheses, with or without a method after it. In the body
  of a loop over `0..n`, `n - 1 - i` gives the reversed order, and `k * i` gives
  steps of `k`.

```vast
{{#include ../../examples/book/statements/loops.vast:sum}}
```

## `while` and `loop` statements

> **Syntax**
>
> ```text
> WhileStatement -> `while` Expression BlockExpression
> LoopStatement -> LoopExpression
> LoopExpression -> `loop` BlockExpression
> ```

`while c { … }` evaluates the condition `c` before each iteration and ends
when it is `false`. `loop { … }` runs its body until a `break` leaves it.

Rules:

- The condition must have type `Bool`. Another type is an error (`E_TYPE`).
- `while let` is an error (`E_UNSUPPORTED`).
- Every path to the next iteration must make progress, as
  [Loops that end](#loops-that-end) says.

```vast
{{#include ../../examples/book/statements/loops.vast:root}}
```

A `loop` also gives a value at three places: as the whole value of a `let`,
as the whole value of an assignment, and as the result of a block. There
`break e;` ends the loop with the value of `e`.

- Every `break` of a loop with a value must give a value of one type (`E_TYPE`).
  `break;` gives `()`. The type must be `Bool`, `Nat`, `Int`, `Unit`,
  `Pair<Nat>`, `Pair<Int>` or a [represented scalar](types.md#represented-scalar-types).
- `loop` at another place of an expression is an error (`E_UNSUPPORTED`).

```vast
{{#include ../../examples/book/statements/leaving-loops.vast:divisor}}
```

## `break` and `continue`

> **Syntax**
>
> ```text
> BreakStatement -> `break` Expression? `;`
> ContinueStatement -> `continue` `;`
> ```

`break` leaves the innermost loop that contains it. `continue` ends the
iteration of that loop and begins the next one. `break`, `continue` and `in`
are identifiers at every other place. In a loop, a statement or a result that
begins with `break` or `continue` is always one of these statements, so
`{ break + 1 }` is an error there (`E_PARSE`).

Rules:

- `break` and `continue` must be statements of the body of a loop, of a block
  of an `if` statement in that body, or of a block that is the result of such a
  block. At another place, such as inside the value of a `let`, they are errors
  (`E_UNSUPPORTED`). The word in `break [` is a name there, and brackets that
  hold no index are an error (`E_PARSE`).
- `break e;` in a `for` or `while` statement, or in a `loop` whose value no
  one takes, is an error (`E_TYPE`).
- A statement that no path reaches, because every path before it ends in
  `break` or `continue`, is an error (`E_UNSUPPORTED`).
- A loop has no label. A name with `'` before it is an error (`E_UNSUPPORTED`).

```vast
{{#include ../../examples/book/statements/leaving-loops.vast:primes}}
```

## What a loop body contains

The following rules apply to loop bodies and to the blocks of `if` and
`float NativeFast` statements.

- A body must have type `Unit`. Another type is an error (`E_TYPE`).
- A body must not create a geometric object, and it must not contain
  `unpack`. Both are errors (`E_UNSUPPORTED`). The condition of an `if`
  statement or of a `while` statement and the bounds of a range must not create
  a geometric object either.
- In an [indexed callback](programs.md#indexed-callbacks) with standard
  output, `out.write_line_or_exit(x);` writes a line each time that its
  statement runs. `show_or_exit` needs a top-level binding. A loop or
  conditional body must not contain it (`E_EFFECT`).

A function with [finite binders](functions.md) and the body of a
[resource function](../storage/resource-programs.md) must not contain a
mutable variable or a loop (`E_UNSUPPORTED`). An assignment in the body of a
resource function is the same error. A resource function may call a
function that has them. A function with finite binders calls no function.

## Loops that end

The compiler accepts a loop only when it finds evidence that the loop ends. A
`for` statement always ends, because its index moves through a fixed range.
The evidence for a `while` or `loop` statement is a *measure*, a number that
every iteration makes smaller and that is not negative when the iteration
starts:

- A measure is a sum of variables with integer factors and of an integer, such
  as `n - i`, `high - low` or `b`. Its variables have the type `Nat` or `Int`.
  They are variables that the loop assigns and variables that a statement
  before the loop declares.
- The measures come from the conditions of the loop. The condition `i < n`
  gives `n - i`, and `b != 0` gives `b` for a `Nat` and both `b` and `-b` for
  an `Int`.
- Every path from the start of an iteration to the next iteration must pass a
  condition that keeps the measure from being negative, and the values that
  the path assigns must make the measure smaller. The step can have any size,
  and the condition can stand before or after the assignment.
- A loop can have up to four measures in a fixed order. Each path must make one
  of them smaller and must not make one before it larger. In a loop over the
  cells of a table, the rows that are left come before the cells that are left
  in the row.

The compiler knows this of the numbers on a path:

- the comparisons of integers in its conditions, also under `!`, `&&` and `||`.
  A `Nat` is not negative, so `i != 0` counts as `i > 0` for a `Nat`;
- the values of `+`, `-`, `int` and of a product with a constant. The
  difference of two `Nat` values is zero when the second one is larger.
  `int` of a value of an
  [integer type of a fixed width](types.md#integer-types-of-a-fixed-width)
  is the number of that value;
- the bounds of a quotient by a positive constant. For `x` and `y` that are not
  negative, `x / y` is at most `x`, and at most the half of `x` when `y` is at
  least 2;
- the bounds of a remainder `x - x / y * y`, which is not negative and smaller
  than the absolute value of `y`;
- that a square `x * x` is not smaller than `x` and `-x`.

It knows nothing of other values, such as a product of two variables or the
result of a function. Compute a bound like `f(n)` with `let` before the loop.
Of a variable from outside the loop, the compiler knows the type and no more.
Neither a condition nor the value of a `let` statement before the loop is
evidence. A loop with a variable step `k` needs `k > 0` in a condition of its
own, and a loop that halves a `Nat` declares its divisor `let two: Nat = 2;` in
its block.

Each proof of an inequality reads at most 24 relations. Up to 32 paths of
one iteration count one by one. Where more of them meet, the compiler keeps
what they have in common. For a loop with a guard, it also tries splitting
only where a join supplies a value used to update a variable in the guard.
It tries the first measures that the
conditions give, up to the limit
[`loopProposals`](../appendix/limits.md#functions), and a loop that needs a
later one is an error (`E_LIMIT`).

Both loops of
[`examples/book/statements/loops-that-end.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/statements/loops-that-end.vast)
have a measure. In Euclid's algorithm it is `b`, which becomes a remainder of a
division by `b`. In the bisection it is `high - low`:

```vast
{{#include ../../examples/book/statements/loops-that-end.vast:gcd}}

{{#include ../../examples/book/statements/loops-that-end.vast:root}}
```

A loop without this evidence is an error (`E_TERMINATION`). The diagnostic
names the path that lacks a part of it. The loop may still end; the compiler
does not know. A loop that has no path to a next iteration needs no evidence.

This loop repeats without progress when `i` is 3:

```vast
{{#include ../../examples/reject/statements/no-progress.vast}}
```

```text
{{#include ../../examples/reject/statements/no-progress.stderr}}
```

Newton's method for a square root ends, but the reason is that `n / r` is
smaller than `r` when `r * r` is larger than `n`. That is no relation of the
list above, so the compiler rejects it:

```vast
{{#include ../../examples/reject/statements/square-root.vast}}
```

```text
{{#include ../../examples/reject/statements/square-root.stderr}}
```

The rule covers every function, including one that `main` never calls.
[Termination](guarantees.md#termination) states the guarantee that follows.

> **Implementation note.** The kernel changes a loop into a form of its
> [Core](../appendix/glossary.md#core) in which each assignment binds a fresh
> name. It proposes the measures of each loop. A separate check
> follows every path through the body and trusts no part of the proposal.

## `unpack` statements

> **Syntax**
>
> ```text
> UnpackStatement -> `unpack` Expression `as` `{` UnpackFields `}` `;`
> UnpackFields -> `scheme` `:` IDENTIFIER `,` `point` `:` IDENTIFIER `,`?
>     | `witness` `:` IDENTIFIER `,` `fields` `:` `[` UnpackFieldNames? `]` `,`?
> UnpackFieldNames -> IDENTIFIER ( `,` IDENTIFIER )* `,`?
> ```

`unpack e as { scheme: X, point: p };` opens the
[existential package](geometric-types.md#existential-packages) that `e`
evaluates to. It binds `X` to a fresh object and `p` to the point of the
existential package on `X`.

The second form, with `witness` and `fields`, opens an existential package of
an [indexed profile](../appendix/glossary.md#profile) in manifest mode. It
binds the witness object and then every field, in order.
[Opening](../indexed-source.md#opening) gives its rules.

Rules:

- The expression must have the type of an existential package. Another type is
  an error (`E_TYPE`).
- The fields must appear as `scheme`, then `point`. Another order or another
  field name is an error (`E_PARSE`).
- In flat mode, the `witness` form is an error (`E_PARSE`).
- The names that an `unpack` statement binds follow the rules of
  [Scopes of bindings](#scopes-of-bindings), and they must differ from one
  another (`E_DUPLICATE`).

`main` in this program opens the existential package that `make_origin`
returns. `X` is the object of the opening, and `p` is a point of `X`:

```vast
{{#include ../../examples/book/geometric-types/pointed-origin.vast}}
```

`main` returns 0.
[Opening](../indexed-source.md#opening) shows the form with `witness`.
