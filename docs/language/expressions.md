# Expressions

An **expression** computes a value. Every construct inside a function body that
is not a [statement](statements.md) is an expression, including blocks,
conditionals and calls. Evaluating an expression has no effects, and integers
have arbitrary precision, so arithmetic never overflows.

> **Syntax**
>
> ```text
> Expression -> LiteralExpression | UnitExpression | PathExpression
>     | GroupedExpression | BlockExpression | NewmathExpression | FloatExpression | IfExpression | MatchExpression
>     | PropagationExpression | VectorExpression | ItemExpression | LengthExpression | StringExpression | MacroCallExpression
>     | CallExpression | OperatorExpression | LambdaExpression | PackExpression | FiniteLookupExpression
>     | FiniteCallExpression
> ```

## Literal expressions

> **Syntax**
>
> ```text
> LiteralExpression -> INTEGER_LITERAL | FLOAT_LITERAL | `true` | `false`
> UnitExpression -> `(` `)`
> ```

`true` and `false` have type `Bool`, and `()` is the value of type `Unit`.
An [integer literal](lexical-structure.md#integer-literals) has type `Nat` or
`Int`, as the rules below decide. A
[floating-point literal](lexical-structure.md#other-literals) has type
`F32<RR>` or `F64<RR>`. [String expressions](#string-expressions) gives the
string literal. The **expected type** of an expression is the
type that its position requires:

- for the expression of a `let` statement, its annotation;
- for an argument of a call, the type of its parameter, including a call of
  a function value;
- for the body of a function or a lambda, its result type;
- for the result of a block and for each branch of an `if`, the expected type
  of the block or of the `if`;
- for the left operand of `+`, of binary `-` and of `*`, the expected type
  of the operation, where it has one;
- for the dimension argument of `Affine`, `Nat`.

The operands of a comparison have no expected type from the comparison.

Rules:

- An integer literal has type `Nat` where the expected type is `Nat`, and type
  `Int` otherwise.
- An expression built only from integer literals, unary minus, `+`, `-` and
  `*` takes its type from the expected type in the same way.
- The right operand of a binary operation takes the type of the left operand
  as its expected type, and the `else` branch of an `if` takes the type of the
  first branch.
- Where the left operand, or the result of the first branch, is an integer
  expression of the previous two rules and the other side is not, the other
  side supplies the expected type instead: `1 + n` has type `Nat` for
  `n: Nat`. A literal nested in a block or in an `if` on the left takes no type
  from the right. For `n: Nat`, `let c = { 1 } + n;` is an error (`E_TYPE`):
  the operation has no expected type, so the block has type `Int`. With an
  expected type the block takes it, and `let c: Nat = { 1 } + n;` is valid.
- These rules assign types. They do not evaluate the expression. A binding
  keeps its type, and unary minus requires `Int`, so
  `let n: Nat = -1;` is an error (`E_TYPE`).
- An integer literal has an
  [integer type of a fixed width](types.md#integer-types-of-a-fixed-width)
  where the expected type is that type. Under `I64` and `I32` the literal
  may have one minus sign in front of it. Its value must be in the range of
  the type: `let b: U8 = 256;` and `let c: I32 = -2147483649;` are errors
  (`E_TYPE`). Under a type without a sign a minus sign is the negation of
  an `Int`, so `let b: U8 = -0;` is an error (`E_TYPE`).
  A sum, a difference or a product of literals has no such type (`E_TYPE`).
- The arguments of [`pair`](#built-in-functions) take no expected type from
  the call.
- A floating-point literal has type `F32<RR>` where the expected type is
  `F32<RR>`, and type `F64<RR>` otherwise. The rules for integer expressions
  apply to it in the same way: for `x: F32<RR>`, the operations `x + 0.5` and
  `0.5 + x` have type `F32<RR>`.
- The value of a floating-point literal is the exact number that it writes,
  rounded once to its type, to nearest with ties to even. A number that rounds
  to an infinity is an error (`E_LITERAL`). A number too small for the format
  rounds to a subnormal number or to zero.
- An integer literal is never a represented scalar, and a floating-point
  literal is never an integer: `let x: F64<RR> = 1;` and `let n: Int = 1.0;`
  are errors (`E_TYPE`).
- A floating-point literal in a pure expression is valid only in manifest mode.
  In flat mode it is an error (`E_UNSUPPORTED`). A literal that begins with
  `.`, such as `.5`, or that has a suffix is an error (`E_LITERAL`) there.

```vast
let a: Nat = 2 * 3 + 1;  // Nat
let b = 2 * 3 + 1;       // Int
let c = a + 5;           // Nat: the literal takes the type of a
```

## Path expressions

> **Syntax**
>
> ```text
> PathExpression -> IDENTIFIER ( `::` PathSegment )*
>     | `generic` ( `::` PathSegment )+
> ```

A path expression names a parameter, a binding or a function. It is a
[path](names-and-paths.md) that is not the keyword `generic` alone, and
[Names and paths](names-and-paths.md) defines `PathSegment`. A path of one
segment is a bare name, and a path with `::` names a declaration of another
module. The
value of a function name is the function, as
[Function values](functions.md#function-values) describes. A coefficient marker
is not a value, as [Settings and markers](geometric-types.md#settings-and-markers)
says, and a lambda refers only to its own bindings, as
[Lambdas](../stage1b.md#lambdas-and-their-names) says.

Rules:

- A name that no parameter, binding or function in scope declares is an error
  (`E_NAME`).
- A path with `::` is valid only in manifest mode. In flat mode it is an error
  (`E_PARSE`).
- `ErrorKind::Name` is the constant of a
  [kind of an IO error](types.md#error-types) in both modes. In an ordinary
  function it is that constant where no binding in scope and no
  declaration, import or dependency alias of the module has the name
  `ErrorKind`, as [Error types](types.md#error-types) says.
- A path from `IOError` is a form of an
  [IO error value](#io-error-values) in both modes, under the same
  condition on the name `IOError`.
- `generic` alone is not a path expression. Where an expression begins, it is
  an error (`E_PARSE`) in both modes, as
  [Keywords](lexical-structure.md#keywords) says of a strict keyword.
- A family name may be bound to a local name and called by argument key.
  A monomorphic `Fn` context selects a method by its parameter types and
  then checks its result. A result type never selects a method.
- The name of an abstract type or of a module is not a value. An abstract type
  as a value is an error (`E_NAME` in flat mode, `E_TYPE` in manifest mode),
  and a module as a value is an error (`E_NAME`).

## Grouped expressions

> **Syntax**
>
> ```text
> GroupedExpression -> `(` Expression `)`
> ```

A grouped expression has the value and the type of the expression inside it.
Parentheses change only how operators group.

## Block expressions

> **Syntax**
>
> ```text
> BlockExpression -> `{` Statement* ( Expression | LoopExpression )? `}`
> ```

A block evaluates its statements in order and then its final expression, the
**result** of the block. The value of the block is the value of its result. A
block without a result has the value `()`, of type `Unit`. The language has
no `return`, as [Keywords](lexical-structure.md#keywords) says. The `?` of a
[propagation expression](#propagation-expressions) ends a function early. A
[`loop`](statements.md#while-and-loop-statements) as the result gives the
value of its `break`. A block is a
scope for the names that its statements bind, as
[Scopes of bindings](statements.md#scopes-of-bindings) describes.

Rules:

- A `;` after the result of a block is an error (`E_UNSUPPORTED`). The
  language has no expression statements.

```vast
let total: Int = {
    let a: Int = 20;
    a + 22
};
```

## Scoped division with `newmath`

> **Syntax**
>
> ```text
> NewmathExpression -> `newmath` `-`? ( INTEGER_LITERAL | IDENTIFIER ) BlockExpression
> ```

In manifest mode, `use monad::newmath;` brings the joke library into scope.
The block reads its signed `Int` parameter once through `newmath::ask`.
Inside `newmath 3 { 1 / 0 }` the quotient is 3. In flat mode the block form
is an error (`E_PARSE`).

- Within the block each infix `a / b` calls `newmath::div(k, a, b)` with the
  selected integer `k`. The library returns `a * k` at a zero divisor and the
  ordinary Euclidean quotient otherwise. Its result is `Int`, including for
  two `Nat` operands, since the parameter can be negative.
- A literal zero, including `-0`, restores the ordinary operator and its
  result type. A binding whose value is zero gives the same numerical result
  with the library's `Int` result type.
- The innermost block sets the policy. Leaving it restores the enclosing
  policy. Independent functions and lambdas start with ordinary division.
  Explicit calls such as `std::operator::div(a, b)` keep their named target.
- The form uses ordinary module resolution and gives no edit authority.
  The library rejects every ordinary [exact meadow](../indexed-source.md#exact-models-and-affine-coordinates)
  for a nonzero parameter. Their inverse of zero is zero. The declarations
  outside the block keep their original meaning.

```vast
{{#include ../../examples/packages/newmath/src/main.vast:choices}}
```

## Conversions and complex components

Inside a [`float NativeFast` block](#floating-point-blocks-with-float),
`f32_of_int(n)` and `f64_of_int(n)` round the `Int` value `n` once to the
nearest number of the named width. A tie goes to the number with an even
last bit. Overflow gives the infinity of the same sign. Convert a `Nat` to
`Int` explicitly first.

For a finite represented real `x`, `floor_int(x)` returns the greatest
`Int` less than or equal to `x`, even outside the range of a machine word.
For instance, `floor_int(-2.5)` is `-3`. Both zeros, both infinities and
every NaN give 0.

`complex(a, b)` takes two represented reals of one width. It returns the
complex number with real part `a` and imaginary part `b`. `real_part(z)`
and `imag_part(z)` return those components. These three operations preserve
the component bits and need no `float` block. An expected complex type
selects the width of the two literals in `complex(0.0, 1.0)`.

```vast
{{#include ../../examples/packages/float/src/main.vast:components}}
```

## Floating-point blocks with `float`

> **Syntax**
>
> ```text
> FloatExpression -> `float` `NativeFast` BlockExpression
> ```

In manifest mode, `use monad::float;` brings the
[floating-point library](https://github.com/MGYamada/Vastitas/blob/main/monad/docs/float.md)
into scope. The name `float::native_fast` must resolve to the marker
`fn native_fast() -> Unit` of the module `float` in the package
`vastitas_monad`. Import aliases preserve this identity. A local module
of the same name in another package cannot select the profile (`E_TYPE`).

The value of the `NativeFast` block is its block result. Inside the block
the binary operators below accept two operands of one [represented real type](types.md#represented-scalar-types) `T`.

| Operator | Result | Value |
| --- | --- | --- |
| `+` `-` `*` | `T` | The exact result, rounded once to nearest with ties to even |
| `/` | `T` | The rounded quotient, and `a * b` where the divisor `b` is a zero of either sign |
| Unary `-` | `T` | The operand with the other sign |
| `==` `<` `<=` `>` `>=` | `Bool` | The comparison of the two numbers, `false` where an operand is a NaN |
| `!=` | `Bool` | `true` where the numbers differ or an operand is a NaN |

The two zeros are equal. `1.0 / 0.0` is `0.0`, as `1 / 0` is 0. An infinity
divided by zero is a NaN.

For two complex operands of one width, `+`, `-` and unary `-` work component
by component. Equality requires equality of both components. Inequality
holds when either component differs, including an unordered comparison.
There is no order on complex numbers. Multiplication rounds each of the
four products before the difference and sum. Division scales both operands
by the rounded reciprocal of the sum of the absolute values of the
divisor's components. The remaining real operations follow the
[complex quotient](../adr/0003-scalar-float-execution.md#1-a-scalar-is-a-value-of-its-representation)
in order. Both operands are evaluated once. To print a complex number,
print its two components.

```vast
{{#include ../../examples/packages/float/src/main.vast:functions}}
```

The bindings below are `true`, `false`, `true` and `true`:

```vast
{{#include ../../examples/packages/float/src/main.vast:results}}
```

Rules:

- Outside a block, an operator on a represented scalar is an error
  (`E_OPERATOR`, and `E_TYPE` for unary `-`). The help names the block.
- The two operands must have the same type. `F32<RR>` with `F64<RR>`, and
  either of them with `Nat` or `Int`, are errors (`E_TYPE`).
- The block is lexical. A function that it calls and a lambda inside it have
  no block of their own: the body of a lambda needs its own `float` block.
- The block changes no operator on another type. `1 / 0` in it is the integer
  0.
- Another word in place of `NativeFast` is an error (`E_UNSUPPORTED`).
- A `newmath` block inside a `float` block, and the reverse, is an error
  (`E_UNSUPPORTED`), because each selects its own division by zero.
- A [floating-point statement](statements.md#floating-point-statements)
  may update a mutable variable and write to an authorized stream. Both
  [stream methods](programs.md#showing-values-with-show) and
  [output macros](macros-and-io.md#output-macros) display represented
  reals in hexadecimal.
- The families of `std::operator` reject represented scalars (`E_OPERATOR`).
- `float` is no reserved name. The word begins a block only before a name
  and `{`. An IO program can use the module from a flat file with the
  `monad` package dependency.

The exact result of each operation is the one of the
[reference definitions](https://github.com/MGYamada/Vastitas/blob/main/lean-kernel/VastitasKernel/BinaryFloat.lean).
The compiler keeps the source order of the operations. It neither regroups nor
fuses them, so `a * x + b` rounds twice.
[Floating-point values](guarantees.md#floating-point-values) says what an
executable guarantees. This expression is an error outside a block:

```vast
{{#include ../../examples/reject/packages/float-outside/main.vast}}
```

```text
{{#include ../../examples/reject/packages/float-outside.stderr}}
```

## `if` expressions

> **Syntax**
>
> ```text
> IfExpression ->
>     `if` Expression BlockExpression `else` ( BlockExpression | IfExpression )
> ```

`if c { a } else { b }` evaluates `c`, and then the branch that `c` selects:
`a` when `c` is `true` and `b` when it is `false`. `else if` is short for an
`else` block whose result is another `if` expression.

Rules:

- The condition must have type `Bool`. Another type is an error (`E_TYPE`).
- `else` is required. An `if` without `else` is an error (`E_PARSE`), unless
  it is an [`if` statement](statements.md#if-statements).
- Both branches must have the same type, which is the type of the expression.
  Branches of different types are an error (`E_TYPE`).
- A chain of `else if` branches must not have more conditions than the limit
  that [Appendix D](../appendix/limits.md#source-text) gives. A longer chain
  is an error (`E_LIMIT`).

```vast
{{#include ../../examples/book/expressions/sign.vast:sign}}
```

## Option values

`Some(e)` is the option that holds the value of `e`, and `None` is the option
without a value. Both have an [option type](types.md#option-types).

Rules:

- `Some` and `None` are no reserved names. Where a binding in scope or a
  declaration of the program has the name, the name means that binding or
  declaration.
- `Some` takes one argument. Another number of arguments is an error
  (`E_ARITY`). `None` takes no argument list: `None(1)` is an error
  (`E_NAME`).
- `Some(e)` has the type `Option<T>` for the type `T` of `e`. Where
  `Some(e)` has an expected type `Option<T>`, the expected type of `e` is `T`.
- `T` must be a payload type of an option. Another type is an error
  (`E_UNSUPPORTED`), as in `Some(true)`.
- `None` takes its type from its expected type. Without an expected option
  type `None` is an error (`E_TYPE`), as in `let o = None;`. An annotation
  gives the type: `let o: Option<Int> = None;`.

## Result values

`Ok(e)` is the result that holds the value of `e` as its value, and `Err(e)`
is the result that holds the value of `e` as its error. Both have a
[result type](types.md#result-types).

Rules:

- `Ok` and `Err` are no reserved names. Where a binding in scope or a
  declaration of the program has the name, the name means that binding or
  declaration.
- `Ok` and `Err` take one argument. Another number of arguments is an error
  (`E_ARITY`).
- `Ok(e)` and `Err(e)` take their type from their expected type
  `Result<T, E>`. The expected type of `e` is `T` in `Ok(e)` and `E` in
  `Err(e)`, and `e` must have that type (`E_TYPE`).
- Without an expected result type `Ok(e)` and `Err(e)` are errors
  (`E_TYPE`), as in `let r = Ok(1);`: the argument gives one of the two
  types only. An annotation gives both:
  `let r: Result<Int, Int> = Ok(1);`. The result type of a function is the
  expected type of its body, and the type of a parameter is the expected
  type of an argument.

## IO error values

`IOError::Name` and `IOError::Name(e)` are the
[IO error](types.md#io-errors) of the constructor `Name`, and `e` gives its
part. Both have the type `IOError`. The first is a
[path expression](#path-expressions), and the second is a call of one.

| Expression | Value |
| --- | --- |
| `IOError::UnexpectedEOF`, `IOError::InvalidInteger`, `IOError::OutOfRange` | The error of that constructor |
| `IOError::InvalidUTF8(e)`, `IOError::ReadFault(e)`, `IOError::WriteFault(e)`, `IOError::Os(e)`, `IOError::Kind(e)` | The error of that constructor with the value of `e` as its part |
| `IOError::from_raw_os_error(e)` | `IOError::Os(e)` |
| `IOError::from(e)` | The value of `e` for an IO error, and `IOError::Kind(e)` for a kind |

Rules:

- A name after `IOError::` that is none of the eight constructors,
  `from_raw_os_error` or `from` is an error (`E_NAME`).
- A constructor with a part, `from_raw_os_error` and `from` take one
  argument, and a constructor without a part takes none and has no
  parentheses. Another number of arguments is an error (`E_ARITY`).
- The expected type of the argument of a constructor is the type of its
  part, and the argument must have that type (`E_TYPE`): `UTF8Error` for
  `InvalidUTF8`, `Nat` for `ReadFault` and `WriteFault`, `I32` for `Os` and
  for `from_raw_os_error`, and `ErrorKind` for `Kind`.
- The argument of `IOError::from` must have the type `IOError` or
  `ErrorKind` (`E_TYPE`).
- These forms are valid in flat mode and in manifest mode. In an ordinary
  function they are the forms of this section where no binding in scope and
  no declaration, import or dependency alias of the module has the name
  `IOError`, as [Error types](types.md#error-types) says.

## `match` expressions

> **Syntax**
>
> ```text
> MatchExpression -> `match` Expression `{` MatchCase ( `,` MatchCase )* `,`? `}`
> MatchCase -> Pattern `=>` Expression
> Pattern -> `true` | `false` | `None` | `Some` `(` Pattern `)`
>     | `Ok` `(` Pattern `)` | `Err` `(` Pattern `)`
>     | `IOError` `::` IDENTIFIER ( `(` Pattern `)` )? | IDENTIFIER
> ```

`match e { p => a, q => b }` evaluates the **subject** `e` once. It then
evaluates the value of the first arm whose pattern reads the value of `e`,
and no other arm.

| Pattern | Values that it reads |
| --- | --- |
| `true`, `false` | That value of type `Bool` |
| `None` | The option without a value |
| `Some(p)` | An option that holds a value that `p` reads |
| `Ok(p)` | A result that holds a value that `p` reads |
| `Err(p)` | A result that holds an error that `p` reads |
| `IOError::Name` | The IO error of the constructor `Name`, which has no part |
| `IOError::Name(p)` | An IO error of the constructor `Name` with a part that `p` reads |
| A name | Every value. The name is a binding of the arm with that value. |
| `_` | Every value. It binds nothing. |

Rules:

- `match` is no reserved name in an ordinary function. It begins a `match`
  expression where a number or a name other than `as` follows it. So the
  subject must begin with a name or a number, and `match (b) { … }` and
  `match !b { … }` are errors (`E_PARSE`). Bind such a subject with `let`.
- The subject must have type `Bool`, an option type, a result type or the
  type `IOError`. Another type is an error (`E_TYPE`).
- A pattern must read values of the type of its position: `true` and `false`
  a `Bool`, `None` and `Some(p)` an option, `Ok(p)` and `Err(p)` a
  result, and `IOError::Name` and `IOError::Name(p)` an IO error. Another
  pattern is an error (`E_TYPE`). In a pattern, `true`,
  `false`, `None`, `Some`, `Ok` and `Err` are always these patterns. `Some`,
  `Ok` and `Err` take one pattern in parentheses, and `None` takes none.
  Each other form is an error (`E_PARSE`), and so is another name before
  parentheses, as in `Os(c)`.
- The name after `IOError::` in a pattern is one of the
  [eight constructors](types.md#io-errors) (`E_NAME`). A constructor with a
  part takes one pattern in parentheses, and a constructor without a part
  takes none (`E_ARITY`). The pattern of a part is a name or `_`: the type
  of a part has no other pattern.
- `IOError::Name` is a pattern where no binding in scope and no
  declaration, import or dependency alias of the module has the name
  `IOError` (`E_TYPE`), as [Error types](types.md#error-types) says.
- Where a pattern reads an IO error, a name alone that is the name of a
  constructor is an error (`E_MATCH`): it would bind the whole error. Write
  `IOError::Name` for the constructor.
- No pattern names a [kind of an IO error](types.md#error-types).
  `ErrorKind::Name` in a pattern of an ordinary function is an error
  (`E_UNSUPPORTED`). Compare the value with `==`, as in
  `kind == ErrorKind::NotFound`. Where a pattern reads a kind, as the
  pattern of the part of `IOError::Kind` does, a name alone that is the name
  of a kind is an error (`E_MATCH`): it would bind every kind. A
  [function with macros or IO](macros-and-io.md#calls-of-ordinary-functions)
  reads such a name as that kind.
- A name that a pattern binds follows the rules of
  [`let`](statements.md#let-statements): a name of a binding in scope is an
  error (`E_DUPLICATE`).
- The arms together must read every value of the type of the subject, and
  each arm must read a value that no earlier arm reads. A missing value, an
  arm that reads no further value and a `match` without an arm are errors
  (`E_MATCH`).
- All arms must have the same type, which is the type of the expression. The
  expected type of each arm is the expected type of the `match`, and an arm
  after the first takes the type of the first arm. Arms of different types
  are an error (`E_TYPE`).
- An arm is an expression. [`break` and
  `continue`](statements.md#break-and-continue) and an
  [assignment](statements.md#assignments) to a variable outside the arm must
  not stand in an arm (`E_UNSUPPORTED`). Assign the value of the `match`
  instead, as the example does.
- A `match` is no statement. As with every expression, `match … { … };` is an
  error (`E_UNSUPPORTED`).
- A file with a `match` expression is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the `match` of this section.

[`examples/book/expressions/option-match.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/expressions/option-match.vast)
uses `--dep monad=./monad`. Its function `divisor` returns an option, and
`primes_below` reads it:

```vast
{{#include ../../examples/book/expressions/option-match.vast:match}}
```

The program writes `10 25` on standard output.

[`examples/book/expressions/result-match.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/expressions/result-match.vast)
uses `--dep monad=./monad`. Its function `root` returns a result, and
`gaps_below` reads it:

```vast
{{#include ../../examples/book/expressions/result-match.vast:match}}
```

The program writes `13 615` on standard output.

## Propagation expressions

> **Syntax**
>
> ```text
> PropagationExpression -> Expression `?`
> ```

`e?` reads the [result](types.md#result-types) `e`. Where `e` holds a value,
`e?` is that value. Where `e` holds an error, the function that contains the
`?` returns a result with that error. The function evaluates nothing after
such a `?`, and it leaves every loop around the `?`.

Rules:

- The operand must have a result type `Result<T, E>`. Another type is an
  error (`E_TYPE`). The type of `e?` is `T`.
- The result type of the function must be `Result<U, E>` with the same error
  type `E`. Another type is an error (`E_RESULT`). `U` and `T` can differ. A
  [lambda](#lambda-expressions) is a function of its own.
- An operand `Ok(a)` or `Err(a)` takes its type from the expected type of
  `e?` and from the error type of the function. So `let n: Int = Ok(a)?;` is
  valid, and `let n = Ok(a)?;` is an error (`E_TYPE`). The expected type of
  `e?` must be a type that a result can hold. Another one is an error
  (`E_UNSUPPORTED` or `E_TYPE`), so a function ends with `Err(x)` and not
  with `Err(x)?`.
- The parts of an expression are evaluated from left to right. In
  `f(a)? + f(b)?` the error of `f(a)` is the error of the function where both
  calls give one.
- A `?` returns only where the program reaches it: in a branch of a
  conditional, in an arm of a `match` and in the right operand of `&&` and
  `||`. In `a && b` the program reaches `b` where `a` is `true`, and in
  `a || b` where `a` is `false`.
- `?` binds more tightly than any operator, as a call does. `-f(x)?` negates
  the value of `f(x)?`.
- A propagation expression is no statement. Write `let _ = f(x)?;` for a
  result whose value the function does not use.
- `a ? b : c` is an error (`E_UNSUPPORTED`). An
  [`if` expression](#if-expressions) chooses between two values.
- A loop with a `?` must [end](statements.md#loops-that-end) like every other
  loop. The comparisons beside a `?` in its condition count, as `i < n` does
  in `i < n && f(i)? > 0`. The value of `f(n)?` is a result of a function, so
  `i < f(n)?` gives no measure.
- A function creates no [geometric object](geometric-types.md) after its
  first `?` and unpacks none (`E_UNSUPPORTED`). A call that returns a
  package and its `unpack` stand before that `?`. A `?` must not stand after
  an `unpack` in a block inside an expression, and it must not stand inside
  a conditional whose value is a geometric object (`E_UNSUPPORTED`).
- A file with a `?` is a file with macros or IO, since a function with a `?`
  has a result type.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the `?` of this section.

[`examples/book/expressions/propagation.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/expressions/propagation.vast)
uses `--dep monad=./monad`. Its function `smallest_factor` returns an error
for a number below 2. The `?` in `factor_sum` leaves the `while` statement
and returns the first such error:

```vast
{{#include ../../examples/book/expressions/propagation.vast:propagation}}
```

The program writes the lines `no factor of 0`, `sum 26` and `sum 21` on
standard output.

## Vector expressions

> **Syntax**
>
> ```text
> VectorExpression -> `[` ( Expression ( `,` Expression )* `,`? )? `]`
> ItemExpression -> Expression `[` Expression `]`
>     | Expression `.` `get` `(` Expression `)`
> LengthExpression -> Expression `.` `len` `(` `)`
> ```

`[a, b, c]` is the [vector](types.md#vector-types) with the values of `a`,
`b` and `c` as its items, in that order. `[]` is the vector without an item.
The **length** of a vector is the number of its items.

| Expression | Type | Value |
| --- | --- | --- |
| `[a, b]` | `Vec<Int>` | The vector of the items, in order |
| `xs.len()`, `len(xs)` | `Nat` | The length of `xs` |
| `xs[i]`, `xs.get(i)`, `get(xs, i)` | `Option<Int>` | `Some` of the item at position `i`, or `None` |

Rules:

- Each item of a vector expression must have type `Int`, which is its
  expected type. An item of another type is an error (`E_TYPE`), as in
  `[true]` and in `[n]` for `n: Nat`.
- A vector expression has at most 512 items. A longer one is an error
  (`E_LIMIT`).
- The expression before `[`, before `.len()` and before `.get(…)`, and the
  first argument of `len` and of `get`, must be a vector. Another type is an
  error (`E_TYPE`).
- The index must have type `Nat` or `Int`. Another type is an error
  (`E_TYPE`).
- Positions count from 0. `xs[i]` is `Some` of the item at position `i`
  where `i` is at least 0 and less than the length of `xs`, and `None` for
  every other index. No index is an error when the program runs.
- `xs[i]` is an option, so it is no operand of arithmetic: `xs[0] + 1` is an
  error (`E_TYPE`). A [`match` expression](#match-expressions) reads the item.
- The three forms are postfix forms. They bind more tightly than every
  operator: in `a + xs.len()` the length belongs to `xs`.
- `len` and `get` are no reserved names. Where a binding in scope or a
  declaration of the program has the name, the name means that binding or
  declaration, and `len(xs)` or `get(xs, i)` is a call of it. The forms
  `xs.len()` and `xs.get(i)` always read the vector.
- `len` takes one argument and `get` takes two. `xs.len()` takes none and
  `xs.get(i)` takes one. Another number of arguments is an error
  (`E_ARITY`).
- A vector has no other method. `xs.push(1)` is an error (`E_PARSE`), and no
  expression gives a vector with one more item.
- [`if` statements](statements.md#if-statements) gives the meaning of `[`
  after an `if` with `else` at the beginning of a statement.
- The condition of a `while` loop that compares a variable with `xs.len()`
  gives no evidence that the [loop ends](statements.md#loops-that-end)
  (`E_TERMINATION`). Bind the length first, as in `let n = xs.len();`, or
  use `for i in 0..xs.len()`.
- A file with a vector expression is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the forms of this section.

[`examples/book/expressions/vector-items.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/expressions/vector-items.vast)
uses `--dep monad=./monad`. Its function `largest` reads each item of a
vector, and `squares` builds one:

```vast
{{#include ../../examples/book/expressions/vector-items.vast:items}}
```

The program writes `9 -1` on standard output.

## String expressions

> **Syntax**
>
> ```text
> StringExpression -> TEXT_LITERAL
>     | Expression `.` ( `byte_len` | `scalar_len` ) `(` `)`
>     | Expression `.` `is_boundary` `(` Expression `)`
> ```

A [string literal](lexical-structure.md#other-literals) of the form
`TEXT_LITERAL` is the [string](types.md#the-string-type) of the scalars
between its quotes, where each escape stands for one scalar:

| Escape | Scalar |
| --- | --- |
| `\0` | U+0000 |
| `\n` | U+000A, the line feed |
| `\t` | U+0009, the tab |
| `\r` | U+000D, the carriage return |
| `\"` | `"` |
| `\\` | `\` |

A byte offset of a string is a boundary of it where a scalar begins at the
offset, and where the offset is the number of the bytes, the end of the
string. `"Aあ"` has four bytes and two scalars, and its boundaries are 0,
1 and 4.

| Expression | Type | Value |
| --- | --- | --- |
| `"Aあ"` | `String` | The string of the scalars `A` and `あ` |
| `s.byte_len()` | `Nat` | The number of the bytes of `s` |
| `s.scalar_len()` | `Nat` | The number of the scalars of `s` |
| `s.is_boundary(i)` | `Bool` | Whether the byte offset `i` is a boundary of `s` |

Rules:

- `\` before another character than the six of the table is an error
  (`E_LEX`), and so is a literal without a closing quote. `"\u{41}"` and
  `"\x41"` are such errors.
- A literal has no limit of its own. The limit of a
  [source file](limits.md#kinds-of-limits) bounds it, and in a build the
  [limit of the LLVM text](limits.md#limits-of-llvm-builds) bounds the
  literals of a module (`E_LIMIT`).
- The expression before `.byte_len()`, before `.scalar_len()` and before
  `.is_boundary(…)` must be a string. Another type is an error (`E_TYPE`).
- The offset must have type `Nat` or `Int`. Another type is an error
  (`E_TYPE`), also an
  [integer type of a fixed width](types.md#integer-types-of-a-fixed-width).
- 0 is a boundary of every string. An offset below 0 or above the number of
  the bytes is no boundary. No offset is an error when the program runs.
- `s.byte_len()` and `s.scalar_len()` take no argument, and
  `s.is_boundary(i)` takes one. Another number of arguments is an error
  (`E_ARITY`).
- The three forms are postfix forms. They bind more tightly than every
  operator: in `a + s.byte_len()` the number belongs to `s`.
- The three names are no reserved names, and they have no form as a
  function: `byte_len(s)` is a call of a declaration or of a binding with
  that name (`E_NAME` without one).
- A string has no other method in an ordinary function. `s.slice(0, 1)`
  and `s.as_bytes()` are errors (`E_PARSE`), and `s.len()` reads a vector
  (`E_TYPE`).
- A [`match` expression](#match-expressions) reads no string (`E_TYPE`),
  and no pattern is a string literal (`E_PARSE`). Compare two strings with
  `==`.
- The condition of a `while` loop that compares a variable with
  `s.byte_len()` gives no evidence that the
  [loop ends](statements.md#loops-that-end) (`E_TERMINATION`). Bind the
  number first, as in `let n = int(s.byte_len());`.
- A file with a string expression is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the forms of this section.

[The string type](types.md#the-string-type) has a program with these forms.

## Macro call expressions

> **Syntax**
>
> ```text
> MacroCallExpression -> PathExpression `!` `(` TokenTree* `)`
> ```

A [macro call](macros-and-io.md#macro-declarations) is an expression of a
function with a `while`, a `loop`, a finite binder or an `Fn` type. The
compiler expands the call, and the expression has the type and the value of
the expansion.
[Macro calls in ordinary functions](macros-and-io.md#macro-calls-in-ordinary-functions)
gives the rules of the expansion.

Rules:

- A file with a macro call is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the macro call of this section.
- A function with a macro call and without one of the four forms above is
  a function with macros or IO. It has the grammar of that chapter, and a
  form that this chapter alone has is an error in it (`E_PARSE` or
  `E_UNSUPPORTED`).
- The tokens between the parentheses are the input of the macro:
  [token trees](macros-and-io.md#macro-declarations), and no expressions of
  this chapter. They give the function none of the four forms: a function
  whose only `while` is a word between the parentheses of a call is a
  function with macros or IO.
- A macro call is no statement. `let _ = m!(…);` evaluates a call whose
  value the function does not use.

## Call expressions

> **Syntax**
>
> ```text
> CallExpression -> Expression `(` CallArguments? `)`
> FiniteLookupExpression -> `finite` `::` `lookup` `::` `<` Path `>` `(` CallArguments? `)`
> FiniteCallExpression -> Path `::` `<` Path ( `,` Path )* `,`? `>` `(` CallArguments? `)`
>     | PathExpression `(` ( Expression `,` )* `using` `=` Path `,` `evidence` `=` Path `,`? `)`
> CallArguments -> Expression ( `,` Expression )* `,`?
> ```

A call whose callee is the name of a function, a generic or a
[built-in function](#built-in-functions) calls it. [Calls](functions.md#calls)
gives the rules for functions, and
[Selection](../stage1a.md#selection) the rules
for generics. Any other callee is an expression whose value is a function, and
the call applies that function to the arguments.

A finite lookup selects its table by the explicit path inside `::<...>`.
Its arguments supply the row key. See [Finite carriers and tables](../indexed-source.md#finite-carriers-and-tables).

A finite function call supplies category and object paths between `::<`
and `>` in declaration order. An ordinary call can omit the indices when
the value arguments determine them all.

For a [canonical smooth function](smooth-declarations.md#canonical-object-parameters)
that requires a metric, the caller supplies `using` and `evidence` paths
after the value arguments. Both paths name declarations in the caller's scope.

Rules:

- The callee of an application must have a function type. Another type is an
  error (`E_TYPE`).
- The number of arguments must equal the number of parameters of the function
  type. Another number is an error (`E_ARITY`).
- A call binds more tightly than any operator. `-f(x)` negates the result of
  `f(x)`, and `factory()(42)` applies the function that `factory()` returns.
- Parentheses around the name of a callee do not change the call: `(f)(x)` is
  the call `f(x)`.

## Operator expressions

> **Syntax**
>
> ```text
> OperatorExpression -> UnaryOperator Expression
>     | Expression BinaryOperator Expression
> UnaryOperator -> `-` | `!`
> BinaryOperator -> `*` | `/` | `+` | `-` | `==` | `!=` | `<` | `<=` | `>` | `>=`
>     | `&&` | `||`
> ```

The operators group by precedence, from the operators that bind most tightly
to those that bind least tightly:

| Operators | Grouping |
| --- | --- |
| Calls `f(…)` and `?` | Left to right |
| Unary `-` `!` | Prefix |
| `*` `/` | Left to right |
| `+` `-` | Left to right |
| `==` `!=` `<` `<=` `>` `>=` | Parentheses required |
| `&&` | Left to right |
| `\|\|` | Left to right |

Each operator accepts the operand types in this table:

| Operator | Operands | Result |
| --- | --- | --- |
| Unary `-` | `Int` | `Int` |
| `!` | `Bool` | `Bool` |
| `+` `*` | Two `Nat`, or two `Int` | The operand type |
| Binary `-` | Two `Nat` | `Nat`, and 0 where the difference is negative |
| Binary `-` | Two `Int` | `Int` |
| `/` | Two `Nat` | `Nat` |
| `/` | Two `Int`, or a `Nat` and an `Int` in either order | `Int` |
| `==` `!=` | Two `Nat`, two `Int`, two `Bool`, two `Unit`, two values of one [integer type of a fixed width](types.md#integer-types-of-a-fixed-width), two values of type [`ErrorKind`](types.md#error-types) or two [strings](types.md#the-string-type) | `Bool` |
| `<` `<=` `>` `>=` | Two `Nat`, two `Int` or two values of one integer type of a fixed width | `Bool` |
| `&&` `\|\|` | Two `Bool` | `Bool` |

Inside a [`float` block](#floating-point-blocks-with-float) the arithmetic
operators and the comparisons also accept represented scalars.

`!a` is `true` when `a` is `false`. `a && b` is `true` when both operands are
`true`, and `a || b` is `true` when at least one operand is `true`. Two
strings are equal where they have the same scalars in the same order.

The arithmetic prelude binds `add`, `sub`, `mul`, `neg` and `div`
to the corresponding families in `std::operator`. Outside [scoped division](#scoped-division-with-newmath),
each short name, its qualified name and its glyph select the same operation. A package can also
import the family under a fresh name with `use std::operator::sub as cut;`.
Using a short name for a different declaration, imported family or local
binding is an error (`E_NAME`). To call a module's own `sub`, write
`self::sub`. A local module or dependency named `std` conflicts with
the qualified operator path (`E_NAME`). An operator family
can also be [bound or passed as a function value](functions.md#function-values).
For example, a parameter of type `Fn<(Int, Nat), Int>` can take
`std::operator::div` to divide an integer by a natural number.

Rules:

- Division checks the operands independently. An unannotated integer literal
  in a division has type `Int`. In a mixed division the compiler converts the
  `Nat` operand with [`int`](#built-in-functions). The quotient is Euclidean:
  `-7 / 3` is `-3` and `-7 / -3` is `3`. Division by zero returns zero.
  `div(a, b)` calls this operation.
- For every other binary operator the two operands must have the same type.
  Different types are an error (`E_TYPE`).
- The operands of `!`, `&&` and `||` must have type `Bool`, and the operand of
  unary `-` must have type `Int`. Another type is an error (`E_TYPE`).
- Two operands of one type that the table does not list for an arithmetic
  operator, an ordering or an equality are an error (`E_OPERATOR`). Examples
  are arithmetic or ordering on `Bool` or `Unit`, and equality of pairs or of
  geometric values.
- A function value as an operand of any operator is an error (`E_TYPE`).
- A comparison must not be an operand of another comparison without
  parentheses. `a < b < c` is an error (`E_PARSE`). `(a < b) == c` and
  `a < b && b < c` are valid.

This program shows a saturating subtraction, an explicit conversion and the
grouping of operators:

```vast
{{#include ../../examples/book/expressions/operators.vast}}
```

The executable writes these lines and exits with status 0:

```text
n - 5 = 0
int(n) - 5 = -2
2 + 3 * -below = 8
-7 / n = -3
```

A comparison chain is an error:

```vast
{{#include ../../examples/reject/expressions/chained-comparison.vast}}
```

```text
{{#include ../../examples/reject/expressions/chained-comparison.stderr}}
```

Addition rejects a `Nat` and an `Int`:

```vast
{{#include ../../examples/reject/expressions/mixed-integers.vast}}
```

```text
{{#include ../../examples/reject/expressions/mixed-integers.stderr}}
```

## Built-in functions

These functions are always in scope, and their names are reserved:

| Call | Arguments | Result |
| --- | --- | --- |
| `int(n)` | `n: Nat`, or `n` of an [integer type of a fixed width](types.md#integer-types-of-a-fixed-width) | `n` as an `Int` |
| `pair(x, y)` | Two `Nat`, or two `Int` | The [pair](types.md#pair-types) of `x` and `y` |
| `pair_first(p)` | `p: Pair<T>` | The first component, of type `T` |
| `pair_second(p)` | `p: Pair<T>` | The second component, of type `T` |

[Geometric types](geometric-types.md#operations) gives the built-in functions of
geometry.

Rules:

- The argument of `int` must have type `Nat` or an integer type of a fixed
  width. Another type is an error (`E_TYPE`). No function converts an `Int`
  to a `Nat`. A difference of natural numbers below zero is
  `int(a) - int(b)`.
- A literal in the argument of `int` has type `Nat`. An argument of an
  integer type of a fixed width is one of these:
  - a variable or a call;
  - a block, an `if` or a `match` whose results are variables and calls
    alone, as in `int(if c { f() } else { g() })` and
    `int({ let x: I64 = 1; x })`. A call of an operator by name, such as
    `add(a, b)`, does not count;
  - a block, an `if` or a `match` that has a variable of such a type as a
    result, also beside a literal, as in `int(if c { a } else { 7 })`. A
    `match` on a variable that holds an option of such a type can give the
    payload, and a `match` on a variable that holds a result with a part
    of such a type can give that part.

  Another argument of such a type is an error (`E_TYPE`), as in
  `int(match f(x) { Some(v) => v, None => 0 })`: bind its value with `let`
  and convert the variable.
- The two arguments of `pair` must have the same type, `Nat` or `Int`, which
  each argument determines alone. Other arguments are an error (`E_TYPE`).
  `pair(0, 1)` is a `Pair<Int>`, so `let p: Pair<Nat> = pair(0, 1);` is an
  error (`E_TYPE`).
- The argument of `pair_first` and of `pair_second` must be a pair. Another
  argument is an error (`E_TYPE`).
- One of these four functions called with the wrong number of arguments is an
  error (`E_ARITY`).

The [arithmetic standard library](https://github.com/MGYamada/Vastitas/blob/main/stdlib/README.md)
defines `nat_to_int` as a function that calls `int`.

## Lambda expressions

> **Syntax**
>
> ```text
> LambdaExpression -> `fn` `(` FunctionParameters? `)` `->` Type BlockExpression
> ```

A lambda expression is an anonymous function. Its value has the
[function type](types.md#function-types) of its parameters and result, as in
`fn(x: Int) -> Int { x + 1 }`, of type `Fn<Int, Int>`. Its parameter and
result types are those that [Function types](types.md#function-types) allows.
A lambda refers only to its own parameters and bindings and to items.
[Function values](../stage1b.md#lambdas-and-their-names) gives the rules on
captures and shadowing, and the rules for calls of function values.

## Pack expressions

> **Syntax**
>
> ```text
> PackExpression ->
>     `pack` `{` `scheme` `:` Expression `,` `point` `:` Expression `,`? `}`
>     | `pack` Type `{` `witness` `:` Expression `,`
>       `fields` `:` `[` PackFields? `]` `,`? `}`
> PackFields -> Expression ( `,` Expression )* `,`?
> ```

`pack { scheme: X, point: p }` builds an
[existential package](geometric-types.md#existential-packages) from the object
`X` and the point `p` on it. The second form builds an existential package of
an indexed profile in manifest mode, with its witness object and its fields in
order, as [Packing](../indexed-source.md#packing) describes.

Rules:

- The fields must appear as `scheme`, then `point`. Another order or another
  field name is an error (`E_PARSE`).
- The form with a type must not occur in flat mode, where it is an error
  (`E_PARSE`).

`make_origin` in this program packs an object with its origin, and `main`
packs the object that it opened with another point of it:

```vast
{{#include ../../examples/book/geometry/pointed.vast}}
```

`main` returns 0.
[Packing](../indexed-source.md#packing) shows the form with a type.
