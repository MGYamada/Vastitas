# Statements

A **statement** occurs at the beginning of a
[block expression](expressions.md#block-expressions), before its result.
`let` and `unpack` bind names. An assignment changes a mutable variable, and
`if`, `for`, `while` and `loop` choose and repeat other statements. At the
top level of `fn main`, a `let` can
show its value with `show!`. A standalone `println!(e);` can print a
value without binding a name, also in the loops of `fn main`. See the
[output rules](programs.md#showing-values-with-show). There are no general
expression statements. The body of a resource function consists of other
statements, the
[resource statements](../storage/resource-programs.md#resource-statements),
which this chapter does not cover.

> **Syntax**
>
> ```text
> Statement -> LetStatement | AssignmentStatement | IfStatement
>     | ForStatement | WhileStatement | LoopStatement | BreakStatement | ContinueStatement
>     | UnpackStatement | ShowStatement | PrintlnStatement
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
- A mutable variable must have the type `Bool`, `Nat`, `Int`, `Pair<Nat>` or
  `Pair<Int>`. Another type is an error (`E_TYPE`).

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
  `Pair<Nat>` or `Pair<Int>`.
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
  (`E_UNSUPPORTED`).
- `break e;` in a `for` or `while` statement, or in a `loop` whose value no
  one takes, is an error (`E_TYPE`).
- A statement that no path reaches, because every path before it ends in
  `break` or `continue`, is an error (`E_UNSUPPORTED`).
- A loop has no label. A name with `'` before it is an error (`E_UNSUPPORTED`).

```vast
{{#include ../../examples/book/statements/leaving-loops.vast:primes}}
```

## What a loop body contains

These rules apply to the body of a loop and to the blocks of an `if`
statement:

- A body must have type `Unit`. Another type is an error (`E_TYPE`).
- A body must not create a geometric object, and it must not contain
  `unpack`. Both are errors (`E_UNSUPPORTED`). The condition of an `if`
  statement or of a `while` statement and the bounds of a range must not create
  a geometric object either.
- `println!` can stand only in a loop or an `if` of
  [`fn main`](programs.md#showing-values-with-show), where it writes a line
  each time that it runs. `show!` belongs to the top level of `fn main`, so a
  body must not contain it (`E_UNSUPPORTED`).

A function with [finite binders](functions.md) and the body of a
[resource function](../storage/resource-programs.md) must not contain a
mutable variable or a loop (`E_UNSUPPORTED`). An assignment in the body of a
resource function is the same error. A resource function may call a
function that has them. A function with finite binders calls no function.

## Loops that end

The compiler accepts a loop only when it finds evidence that the loop ends. A
`for` statement always ends, because its index moves through a fixed range. A
`while` or `loop` statement needs a counter and a fixed bound:

- The counter is a mutable variable of type `Nat` or `Int`.
- The bound is an integer literal, with or without `-`, or a variable that a
  statement before the loop declares and the loop does not assign.
- Every path from the start of an iteration to the next iteration must pass a
  condition that compares the counter with the bound: `i < n`, `i <= n`,
  `i > n` or `i >= n`, or the same comparison with its sides exchanged or
  negated. For a counter of type `Nat`, `i != 0` counts as `i > 0`.
- The path must pass this condition before it changes the counter. The loop
  `loop { i = i + 1; if i >= 5 { break; } }` has the condition too late.
- On each such path the counter must move one step towards the bound:
  `i = i + 1;` when the condition keeps it below the bound, and
  `i = i - 1;` when the condition keeps it above. `1 + i` and an immutable
  binding of the changed value count too. A path that moves the counter forth
  and back is no evidence, even when it ends one step further.
- A counter of type `Nat` that moves down needs the condition `i > n`, not
  `i >= n`, because a `Nat` stays at zero.
- The compiler tries each comparison of a mutable variable with a fixed bound
  as evidence, in the order of the source, up to the limit
  [`loopProposals`](../appendix/limits.md#functions). A loop whose evidence
  comes after the limit is an error (`E_LIMIT`).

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

Euclid's algorithm ends, but its variable does not move by one, so the
compiler rejects it:

```vast
{{#include ../../examples/reject/statements/euclid.vast}}
```

```text
{{#include ../../examples/reject/statements/euclid.stderr}}
```

The rule covers every function, including one that `main` never calls.
[Termination](guarantees.md#termination) states the guarantee that follows.

> **Implementation note.** The kernel changes a loop into a form of its
> [Core](../appendix/glossary.md#core) in which each assignment binds a fresh
> name. It proposes a counter and a bound for each loop. A separate check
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
