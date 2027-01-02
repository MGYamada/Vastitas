# Types

Every expression, parameter and binding has a **type**. The checker infers the
types of expressions, and parameters and results declare theirs. This chapter
describes the types of pure programs. [Geometric types](geometric-types.md)
describes objects, points, morphisms and existential packages, and
[Resource programs](../storage/resource-programs.md#storage-types) describes
the types of storage.

> **Syntax**
>
> ```text
> Type -> ScalarType | FixedWidthType | ErrorType | StringType | RepresentedType | PairType | OptionType
>     | VectorType | ResultType | FunctionType | GeometricType | IndexedType
> ```

Rules:

- A type name that the syntax of this chapter or
  [Geometric types](geometric-types.md) does not admit is an error
  (`E_UNSUPPORTED`), unless it names an
  [indexed type](#indexed-types) in manifest mode.
- Parameters of a method have selectors, such as `Number` and `Any`, which
  [Method declarations](../stage1a.md#method-declarations) describes. A
  selector that is not a scalar type is not a type: as a type of a value it
  falls under the previous rule.

## Public type names

Public type names begin with an uppercase letter by convention, preferably
in `UpperCamelCase`. Mathematical acronym and model names, such as `ZZ`,
`QQ`, `RR`, `CC` and `GF`, retain their spelling. Modules, functions and
value bindings use `snake_case` by convention. These conventions do not
restrict the [identifier grammar](lexical-structure.md#identifiers).

The following names are the sole canonical vocabulary for bounded machine
integer types. Their implementation is separate from this naming contract;
they are not alternatives in `ScalarType`, and a name of the table alone
does not make a bounded integer type usable in a program.
[Integer types of a fixed width](#integer-types-of-a-fixed-width) lists the
names that are types.

| Signed name | Unsigned name | Width |
| --- | --- | --- |
| `I8` | `U8` | 8 bits |
| `I16` | `U16` | 16 bits |
| `I32` | `U32` | 32 bits |
| `I64` | `U64` | 64 bits |
| `I128` | `U128` | 128 bits |
| `ISize` | `USize` | The selected target's pointer width |

Rules of the naming contract:

- Public bindings for these machine types must use the names of the table.
  Lowercase Rust spellings, such as `i32`, `u32`, `isize` and `usize`, and
  alternatives such as `Int32` and `UInt32`, must not be public aliases for
  these types. Rust and Lean implementation identifiers keep their own
  spellings.
- A signed name denotes its signed two's-complement value range; an
  unsigned name denotes its nonnegative range. The target determines the
  width of `ISize` and `USize`; no host-width assumption determines it.
- These identities must remain distinct from the unbounded `Nat` and `Int`.
  The naming contract changes neither integer-literal typing nor the
  explicit conversion `int(n)`.
- A width, a signedness or a name grants no conversion, arithmetic operation
  or overflow policy. Such operations require their own admitted contract.
  `U8`, a finite field of 256 elements, a residue ring modulo 256 and a bit
  sequence of length 8 have distinct mathematical meanings.

[Scalar types](#scalar-types) lists the executable pure scalar types.
[Literal expressions](expressions.md#literal-expressions) specifies their defaults.
[Integer types of a fixed width](#integer-types-of-a-fixed-width) gives the
contract of the five names that are types: their literals, their
comparisons and the conversion to `Int`.

## Scalar types

> **Syntax**
>
> ```text
> ScalarType -> `Nat` | `Int` | `Bool` | `Unit`
> ```

| Type | Values |
| --- | --- |
| `Nat` | The natural numbers 0, 1, 2, …, without an upper bound |
| `Int` | The integers, without a lower or an upper bound |
| `Bool` | `true` and `false` |
| `Unit` | The single value `()` |

`Nat` and `Int` are distinct types. Only division of a `Nat` and an `Int`
converts its `Nat` operand implicitly. `int(n)` converts a `Nat` to an `Int`, and no function converts
back. [Operator expressions](expressions.md#operator-expressions) give the
operations on scalars. [The string type](#the-string-type) is the type of a
text, and no type holds one character.

## Integer types of a fixed width

> **Syntax**
>
> ```text
> FixedWidthType -> `I64` | `I32` | `U8` | `USize` | `U64`
> ```

A value of an **integer type of a fixed width** is an integer of the range
of the type.

| Type | Values |
| --- | --- |
| `I64` | The integers from -9223372036854775808 to 9223372036854775807 |
| `I32` | The integers from -2147483648 to 2147483647 |
| `U8` | The integers from 0 to 255 |
| `U64` | The integers from 0 to 18446744073709551615 |
| `USize` | The integers of `U64`: each supported target has 64-bit addresses |

An [integer literal](expressions.md#literal-expressions) has one of these
types where the expected type is that type. The
[comparisons](expressions.md#operator-expressions) take two values of one of
these types, and [`int`](expressions.md#built-in-functions) gives the value
as an `Int`.

Rules:

- Each of the five types is distinct from the others, from `Nat` and from
  `Int`. There is no implicit conversion (`E_TYPE`). No function converts a
  `Nat` or an `Int` to one of these types.
- These types have no arithmetic. `+`, `-`, `*` and `/` between two values
  of one of them are errors (`E_OPERATOR`), and so is unary minus of a value
  that is no literal (`E_TYPE`). `int(a) + int(b)` adds the two values as
  integers.
- A type of this section may be the type of a parameter, a result, a
  binding, a variable that a loop changes, the branches of an `if`, the arms
  of a `match`, the payload of an option or a part of a
  [result type](#result-types).
- The [rank of a loop](statements.md#loops-that-end) is a number of type
  `Nat` or `Int`. `int(limit)` in the condition of a loop bounds the loop as
  a variable of type `Int` does. A comparison of two values of these types
  bounds no loop (`E_TERMINATION`).
- A type of this section is no element of a pair (`E_TYPE`) and no item of
  a vector (`E_UNSUPPORTED`). It is no parameter and no result of a
  [function type](#function-types), and a function that takes or returns a
  function has no parameter and no result of such a type (`E_TYPE`).
- The five names are not reserved. A module whose declaration, import or
  dependency alias has one of these names has that declaration under the
  name and no integer type of that name (`E_TYPE`). A parameter `x: U8` of
  a module that declares the abstract type `U8` selects the
  [methods](../stage1a.md#method-declarations) of that abstract type. In
  every other module the name is the type of this section where a type
  stands.
- A binding of an ordinary function may have one of the five names. A
  [function with macros or IO](macros-and-io.md#calls-of-ordinary-functions)
  has no declaration and no binding of such a name (`E_RESERVED`).
- A file with one of these types is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the types of this section. Such a file
  defines each function once (`E_DUPLICATE`), so a function with more than
  one [method](../stage1a.md#method-declarations) has no parameter of one of
  these types.

[`examples/book/types/fixed-width.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/types/fixed-width.vast)
counts with a limit of type `I64` and compares two values of type `U8`.
The program uses `--dep monad=./monad`:

```vast
{{#include ../../examples/book/types/fixed-width.vast:widths}}
```

For the limits 1000, 9223372036854775807 and -5 and for the bytes 200 and 7
the program writes `10 63 -1 7`.

## Error types

> **Syntax**
>
> ```text
> ErrorType -> `ErrorKind` | `UTF8Error` | `IOError`
> ```

A value of an **error type** says what failed. A value of type `ErrorKind`
is a kind of an IO error, a value of type `UTF8Error` is the error of
bytes that are no UTF-8 text, and a value of type `IOError` is an
**IO error**: the error of an operation of IO.
[Macros, IO and UTF-8](macros-and-io.md) describes the operations that give
such values.

`ErrorKind::Name` is the kind with the name `Name`. The 39 names are
`NotFound`, `PermissionDenied`, `ConnectionRefused`, `ConnectionReset`,
`HostUnreachable`, `NetworkUnreachable`, `ConnectionAborted`, `NotConnected`,
`AddrInUse`, `AddrNotAvailable`, `NetworkDown`, `BrokenPipe`, `AlreadyExists`,
`WouldBlock`, `NotADirectory`, `IsADirectory`, `DirectoryNotEmpty`,
`ReadOnlyFilesystem`, `StaleNetworkFileHandle`, `InvalidInput`, `InvalidData`,
`TimedOut`, `WriteZero`, `StorageFull`, `NotSeekable`, `QuotaExceeded`,
`FileTooLarge`, `ResourceBusy`, `ExecutableFileBusy`, `Deadlock`,
`CrossesDevices`, `TooManyLinks`, `InvalidFilename`, `ArgumentListTooLong`,
`Interrupted`, `Unsupported`, `UnexpectedEof`, `OutOfMemory` and `Other`.

Rules:

- The three types are distinct from each other, from `Nat` and from `Int`.
  There is no literal of an error type and no conversion (`E_TYPE`): an
  integer literal has no error type, and
  [`int`](expressions.md#built-in-functions) takes no value of one.
- `==` and `!=` take two values of type `ErrorKind` and compare the kinds.
  A kind has no order and no arithmetic (`E_OPERATOR`). A value of type
  `UTF8Error` or `IOError` has no operator (`E_OPERATOR`). A
  [`match`](expressions.md#match-expressions) reads an IO error.
- A name after `ErrorKind::` that the list does not have is an error
  (`E_NAME`). The constant is valid in flat mode and in manifest mode.
- An error of the system can have a kind without a name of the list. Such a
  kind is equal to no constant.
- An error type may be the type of a parameter, a result, a binding, a
  variable that a loop changes, the branches of an `if`, the arms of a
  `match`, the payload of an option or a part of a
  [result type](#result-types).
- A comparison of two kinds bounds no loop (`E_TERMINATION`).
- An error type is no element of a pair (`E_TYPE`) and no item of a
  [vector](#vector-types). It is no parameter and no result of a
  [function type](#function-types), and a function that takes or returns a
  function has no parameter and no result of such a type (`E_TYPE`).
- No stream shows a value of an error type. `show_or_exit` and
  `write_line_or_exit` of [Standard IO](programs.md#standard-io) refuse one
  (`E_TYPE`).
- In an ordinary function the three names are not reserved. A module whose
  declaration, import or dependency alias has one of these names has that
  declaration under the name and no error type of that name (`E_TYPE`), and
  a path from the name is a path of that declaration. The imports
  `use monad::io::ErrorKind;`, `use monad::io::IOError;` and
  `use std::utf8::UTF8Error;` name the types of this section. In every
  other module the name is the type of this section where a type stands.
- A binding of an ordinary function may have one of the three names.
  `ErrorKind::Name` and `IOError::Name` in the scope of such a binding are
  errors (`E_NAME`), and so is a pattern `IOError::Name` there (`E_TYPE`).
- A [function with macros or IO](macros-and-io.md#calls-of-ordinary-functions)
  reads `ErrorKind`, `UTF8Error`, `IOError`, `ErrorKind::Name` and
  `IOError::Name` as the forms of its chapter, whatever the module declares.
  A macro and a function with macros or IO take none of the names from an
  ordinary function. A function with macros or IO has no declaration and no
  binding of the name `UTF8Error` or `IOError` (`E_RESERVED`).
- A file with one of these types is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the types of this section. Such a file
  defines each function once (`E_DUPLICATE`), so a function with more than
  one [method](../stage1a.md#method-declarations) has no parameter of one of
  these types.

[`examples/book/types/error-kinds.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/types/error-kinds.vast)
adds the waits before the attempts that follow an error, and it gives the
kind of the error of a step. The program uses `--dep monad=./monad`:

```vast
{{#include ../../examples/book/types/error-kinds.vast:kinds}}
```

For the steps 3, 4 and 5 and for three attempts after an error of kind
`TimedOut` the program writes `0 31 0 7`.

### IO errors

An IO error has one of eight constructors. Five of them hold one value, the
part of the error:

| Constructor | Part | Error |
| --- | --- | --- |
| `IOError::UnexpectedEOF` | None | The input ended before a value. |
| `IOError::InvalidUTF8(e)` | `UTF8Error` | The bytes of a token are no UTF-8 text. |
| `IOError::InvalidInteger` | None | A token is no integer. |
| `IOError::OutOfRange` | None | A number is outside the range of its type. |
| `IOError::ReadFault(n)` | `Nat` | A read failed with the code `n`. |
| `IOError::WriteFault(n)` | `Nat` | A write failed with the code `n`. |
| `IOError::Os(code)` | `I32` | The system failed with the code `code`. |
| `IOError::Kind(k)` | `ErrorKind` | An error of the kind `k` without a code of the system. |

[IO error values](expressions.md#io-error-values) gives the expressions
that make an IO error, and a [`match`](expressions.md#match-expressions)
reads one with a pattern for each constructor.

Rules:

- An IO error follows the rules of an error type above.
- The ordinary checker reads an IO error with `match` alone. The methods
  `kind()` and `raw_os_error()` and the type `&IOError` are forms of a
  [function with macros or IO](macros-and-io.md#calls-of-ordinary-functions)
  (`E_PARSE` in an ordinary function).
- An IO error that a function with macros or IO makes is the same value in
  an ordinary function, with the same constructor and the same part, and an
  IO error that an ordinary function makes is that value in a function with
  macros or IO.

[`examples/book/types/io-errors.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/types/io-errors.vast)
gives the number of attempts that an operation gets after an error, and it
gives the error of a step. The program uses `--dep monad=./monad`:

```vast
{{#include ../../examples/book/types/io-errors.vast:errors}}
```

The program writes `3 0 1 12` on standard output.

## The string type

> **Syntax**
>
> ```text
> StringType -> `String`
> ```

A value of type `String` is a **string**: a finite sequence of Unicode
scalar values, which the program holds as the bytes of its UTF-8 encoding.
A scalar has one to four bytes, so a string has a number of bytes and a
number of scalars. [String expressions](expressions.md#string-expressions) gives
the literal and the three methods of a string, and
[Operator expressions](expressions.md#operator-expressions) gives its two
comparisons.

Rules:

- `String` is distinct from every other type. There is no conversion
  (`E_TYPE`): [`int`](expressions.md#built-in-functions) takes no string,
  and a number is no string.
- `==` and `!=` take two strings. A string has no order, no sum and no other
  operator (`E_OPERATOR`).
- A string may be the type of a parameter, a result, a binding, a variable
  that a loop changes, the branches of an `if`, the arms of a `match`, the
  payload of an option or a part of a [result type](#result-types).
- A comparison of two strings bounds no loop (`E_TERMINATION`).
- A string is no element of a pair (`E_TYPE`). The type `Vec<String>` is an
  error (`E_UNSUPPORTED`), and a string is no item of a
  [vector expression](expressions.md#vector-expressions) (`E_TYPE`). A
  string is no parameter and no
  result of a [function type](#function-types), and a function that takes or
  returns a function has no parameter and no result of type `String`
  (`E_TYPE`).
- `main` returns no string (`E_MAIN`), and no stream shows one:
  `show_or_exit` and `write_line_or_exit` of
  [Standard IO](programs.md#standard-io) refuse a string (`E_TYPE`). A
  [function with macros or IO](macros-and-io.md#output-macros) writes one.
- An ordinary function has no reference to a string. `&String` as the type
  of a parameter is an error (`E_PARSE`).
- In an ordinary function the name is not reserved. A module whose
  declaration, import or dependency alias has the name `String` has that
  declaration under the name and no string type of that name (`E_TYPE`), and
  a path from the name is a path of that declaration. A string literal is a
  string in a module with such an import or such a dependency alias too. The
  import `use std::utf8::String;` names
  the type of this section. In every other module the name is the type of
  this section where a type stands.
- A binding of an ordinary function may have the name `String`.
- A [function with macros or IO](macros-and-io.md#calls-of-ordinary-functions)
  reads `String` as the type of its chapter and `String::new()` as the empty
  string, whatever the module declares. A function with the path
  `String::new` is a function with macros or IO, so under a dependency alias
  `String` that path names no function of the dependency. A function with
  macros or IO has no binding of the name `String`, and a file with macros
  or IO has no function and no module of that name (`E_RESERVED`).
- A string that a function with macros or IO makes is the same string in an
  ordinary function, and a string that an ordinary function makes is that
  string in a function with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which strings pass.
- A file with the type or with a string literal is a file with macros or
  IO, also where each of its functions is ordinary.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the type of this section. Such a file
  defines each function once (`E_DUPLICATE`), so a function with more than
  one [method](../stage1a.md#method-declarations) has no parameter of type
  `String`.

[`examples/book/types/strings.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/types/strings.vast)
counts the boundaries of a string and the steps that give a word. The
program uses `--dep monad=./monad`:

```vast
{{#include ../../examples/book/types/strings.vast:strings}}
```

The program writes `3 9 1 3` and then `Aあ 2` on standard output.

## Represented scalar types

> **Syntax**
>
> ```text
> RepresentedType -> ( `F32` | `F64` ) `<` ( `RR` | `CC` ) `>`
> ```

A **represented scalar** holds one or two IEEE 754 binary floating-point
numbers. Its type names the format and the number system it represents,
the reals `RR` or the complex numbers `CC`.

| Type | Values |
| --- | --- |
| `F32<RR>` | The binary32 numbers, with both zeros, the subnormal numbers, the infinities and the NaNs |
| `F64<RR>` | The binary64 numbers, with the same special values |
| `F32<CC>` | A real part and an imaginary part, both binary32 |
| `F64<CC>` | A real part and an imaginary part, both binary64 |

[Floating-point blocks](expressions.md#floating-point-blocks-with-float) give
the operations on these types, and
[Floating-point literals](expressions.md#literal-expressions) their literals.
A represented scalar has the format of a cell of a
[storage element](../storage/resource-programs.md#storage-types) of the same
name. A [resource statement](../storage/resource-programs.md#cells-and-expressions)
can load that value or write the result of a pure function to the cell.
Both directions preserve all component bits.

Rules:

- These types are available in a manifest package and in a flat IO program
  with the `monad` dependency. The flat pure language rejects them
  (`E_UNSUPPORTED`).
- Another name than `RR` and `CC`
  between the brackets is an error (`E_TYPE`). A bare `F32` or `F64` as a
  result type is an error (`E_UNSUPPORTED`). In a parameter list, a bare name
  can also be a dispatch selector. An unknown selector gives `E_NAME`.
- Each of the four types is distinct. There is no implicit conversion.
  [Explicit operations](expressions.md#conversions-and-complex-components)
  convert between a represented real and `Int` and give access to the
  components of a complex number.
- A represented scalar may be the type of a parameter, a result, a binding,
  a mutable variable or the branches of an `if`, and it may stand in a
  function type. It must not be the element of a pair (`E_TYPE`).
- `F32`, `F64`, `RR` and `CC` are not reserved. A program may declare
  them as names. In a type, `F32` or `F64` directly before `<` always begins a
  represented scalar type.

## Pair types

> **Syntax**
>
> ```text
> PairType -> `Pair` `<` ( `Nat` | `Int` ) `>`
> ```

A value of type `Pair<T>` holds two values of type `T`, in order.
[`pair`](expressions.md#built-in-functions) builds a pair, and `pair_first`
and `pair_second` return its components.

Rules:

- The element type must be `Nat` or `Int`. Another element type is an error
  (`E_TYPE`). The language has no pairs of other types, no nested pairs and no
  general tuples.
- A pair type may be the type of a parameter, a result, a binding or the
  branches of an `if`. [Function types](#function-types) excludes pair types
  from function types, and [Function values](functions.md#function-values)
  from the signature of a function that takes or returns a function.
- A pair type must not stand in a key of the domain of a generic, a pair type
  must not be a method selector, and a pair must not be an argument of a
  generic. Each is an error (`E_TYPE`). A method may return a pair, as
  [promotion](../stage1a.md#promotion) does.

[`examples/book/values/pairs.vast`](https://github.com/MGYamada/Vastitas/blob/main/examples/book/values/pairs.vast)
passes pairs to functions and returns them:

```vast
{{#include ../../examples/book/values/pairs.vast}}
```

The executable writes these lines and exits with status 0:

```text
reverse(pair(big, zero)) = (0, 123456789012345678901234567890)
choose(false, pair(0, 0), pair(-7, 42)) = (-7, 42)
offset(40) = 42
```

## Option types

> **Syntax**
>
> ```text
> OptionType ->
>     `Option` `<` ( `Nat` | `Int` | FixedWidthType | ErrorType | StringType | PairType | OptionType
>         | VectorType ) `>`
> ```

A value of type `Option<T>` holds one value of type `T`, or no value.
[`Some` and `None`](expressions.md#option-values) build an option, and a
[`match` expression](expressions.md#match-expressions) reads it.

Rules:

- The payload type must be `Nat`, `Int`, an
  [integer type of a fixed width](#integer-types-of-a-fixed-width), an
  [error type](#error-types), [`String`](#the-string-type), a pair type, a
  [vector type](#vector-types) or an option type. Another payload type is
  an error (`E_UNSUPPORTED`).
- An option type has at most 63 options around its innermost payload. A
  deeper type is an error (`E_LIMIT`), in the text of a type and as the type
  of `Some(e)`. [Limits](../appendix/limits.md) lists `typeNesting`.
- An option type may be the type of a parameter, a result, a binding, a
  variable that a loop changes, the branches of an `if`, the arms of a
  `match` or a part of a [result type](#result-types).
- An option has no operator. `==` between two options is an error
  (`E_OPERATOR`).
- A stream shows no option. `show_or_exit` and `write_line_or_exit` of
  [Standard IO](programs.md#standard-io) refuse one (`E_TYPE`).
- [Function types](#function-types) excludes option types from function
  types, and [Function values](functions.md#function-values) from the
  signature of a function that takes or returns a function. Each is an error
  (`E_TYPE`).
- `Option` is no reserved name. Before `<` in a type it is the option type,
  and elsewhere it is an identifier.
- A file with an option type is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the option type of this section.

## Vector types

> **Syntax**
>
> ```text
> VectorType -> `Vec` `<` `Int` `>`
> ```

A value of type `Vec<Int>` is a finite sequence of integers, the **items** of
the vector. [Vector expressions](expressions.md#vector-expressions) build a
vector and read its length and its items.

Rules:

- The item type must be `Int`. `Vec<Nat>` and `Vec<Bool>` are errors
  (`E_UNSUPPORTED`), and so is every other item type.
- A vector is a value, and no operation changes one. An
  [assignment](statements.md#assignments) gives a variable another vector.
- A vector type may be the type of a parameter, a result, a binding, a
  variable that a loop changes, the branches of an `if`, the arms of a
  `match`, the payload of an option or a part of a
  [result type](#result-types).
- A vector has no operator. `==` between two vectors and `+` between two
  vectors are errors (`E_OPERATOR`).
- No stream shows a vector. A file with a vector is a file with macros or
  IO, and a function of such a file has no `show_or_exit` and no
  `write_line_or_exit` of [Standard IO](programs.md#standard-io) (`E_NAME`).
- [Function types](#function-types) excludes vector types from function
  types, and [Function values](functions.md#function-values) from the
  signature of a function that takes or returns a function. Each is an error
  (`E_TYPE`).
- `Vec` is no reserved name. Before `<` in a type it is the vector type, and
  elsewhere it is an identifier.
- A file with a vector type is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the vector type of this section.

## Result types

> **Syntax**
>
> ```text
> ResultType -> `Result` `<` ResultPart `,` ResultPart `>`
> ResultPart -> `Nat` | `Int` | FixedWidthType | ErrorType | StringType | PairType | OptionType | VectorType
> ```

A value of type `Result<T, E>` holds one value of type `T` or one error of
type `E`, and never both. [`Ok` and `Err`](expressions.md#result-values)
build a result, and a [`match` expression](expressions.md#match-expressions)
reads it.

Rules:

- Each of the two types must be `Nat`, `Int`, an
  [integer type of a fixed width](#integer-types-of-a-fixed-width), an
  [error type](#error-types), [`String`](#the-string-type), a pair type, an
  [option type](#option-types) or a [vector type](#vector-types).
  Another type is an error (`E_UNSUPPORTED`), as in `Result<Bool, Int>` and
  `Result<Unit, Int>`.
- A result type is no part of another result type and no payload of an
  option. `Result<Result<Int, Int>, Int>` and `Option<Result<Int, Int>>`
  are errors (`E_UNSUPPORTED`).
- A result type has two types. `Result<Int>` is an error (`E_PARSE`).
- The levels of a result type are one more than the levels of its deeper
  part, and a type has at most 64 levels. A deeper type is an error
  (`E_LIMIT`). [Limits](../appendix/limits.md) lists `typeNesting`.
- A result type may be the type of a parameter, a result, a binding, a
  variable that a loop changes, the branches of an `if` or the arms of a
  `match`.
- A result has no operator. `==` between two results is an error
  (`E_OPERATOR`).
- No stream shows a result. `show_or_exit` and `write_line_or_exit` of
  [Standard IO](programs.md#standard-io) refuse one (`E_TYPE`).
- [Function types](#function-types) excludes result types from function
  types, and [Function values](functions.md#function-values) from the
  signature of a function that takes or returns a function. Each is an error
  (`E_TYPE`).
- `Result` is no reserved name. Before `<` in a type it is the result type,
  and elsewhere it is an identifier.
- A file with a result type is a file with macros or IO.
  [Calls of ordinary functions](macros-and-io.md#calls-of-ordinary-functions)
  says which of its functions have the result type of this section.

## Function types

> **Syntax**
>
> ```text
> FunctionType -> `Fn` `<` FunctionInputs `,` Type `>`
> FunctionInputs -> Type | `(` ( Type ( `,` Type )* `,`? )? `)`
> ```

A value of type `Fn<A, R>` is a function from `A` to `R`. Parentheses in the
first position list several parameter types. They describe a parameter list,
and they are not a tuple type.

| Function | Type |
| --- | --- |
| One `Int` parameter | `Fn<Int, Int>` |
| Two `Int` parameters | `Fn<(Int, Int), Int>` |
| No parameters | `Fn<(), Int>` |
| One `Unit` parameter | `Fn<Unit, Int>` |
| A function parameter and a function result | `Fn<Fn<Int, Int>, Fn<Int, Int>>` |
| No parameters, returning a finite arrow | `Fn<(), Hom<C, X, Y>>` |

Rules:

- Its parameter and result types may be scalars, finite Hom fibers or function
  types. A Hom in an ordinary function is resolved in its declaration scope.
  Passing its value across a package boundary preserves the category identity
  and both endpoints. Another type, such as a pair or a geometric type, is an error
  (`E_TYPE`). The body of a lambda may still use pairs and geometric values.
  The diagnostic points to the innermost `Fn` whose parameter or result
  breaks this rule, including in an indexed package.
- `fn(Int) -> Int` is not a type. Written as a type, it is an error
  (`E_PARSE`).
- A function value is not data: it has no equality, as
  [Operator expressions](expressions.md#operator-expressions) says.

[Function values](functions.md#function-values) and
[lambda expressions](expressions.md#lambda-expressions) are the values of
function types.

## Indexed types

> **Syntax**
>
> ```text
> IndexedType -> IDENTIFIER ( `::` PathSegment )* `<` IndexedArguments? `>`
>     | `Object` `<` Path `,` Path `>`
>     | `Hom` `<` Path `,` HomEndpoint `,` HomEndpoint `>`
> HomEndpoint -> Path | Path `::` `T` `<` HomEndpoint `>`
> IndexedArguments -> IndexedArgument ( `,` IndexedArgument )* `,`?
> IndexedArgument -> INTEGER_LITERAL | Path
> ```

In manifest mode, a program declares its own families of types with `indexed`
declarations. An **indexed type** applies such a family to its arguments, as in
`geo::Point<X, geo::Base>`. Its family and its arguments are
[paths](names-and-paths.md), which defines `Path` and `PathSegment`. `Object<D, K>` is the type of an object of the
[classification](../appendix/glossary.md#classification) or implementation
`D` with the coefficient marker `K`.
[Object types](../indexed-source.md#object-types) gives the rules of
`Object<D, K>`, and [Families](../indexed-source.md#families) the rules of the
indexed family applications. `Hom<C, Obj::x, Obj::y>` is the type of arrows
from `x` to `y` in a named finite category. A Monad parameter may supply the
category and an endpoint. For example, `Hom<M::category, X, M::T<Y>>`
denotes arrows from `X` to the image of `Y` under the selected
endofunctor. Repeated application such as `M::T<M::T<Y>>` is a bounded
static lookup. See
[Finite carriers and tables](../indexed-source.md#finite-carriers-and-tables).
[Smooth affine declarations](smooth-declarations.md) and
[Presented affine declarations](../affine-geometry.md) give further families.

Rules:

- Indexed types include the explicit forms `Object<…>` and `Hom<…>`,
  qualified paths and applications of a name followed by `<`. The latter
  form requires a name other than the type names of this chapter or of
  [Geometric types](geometric-types.md). `Point<>` and `Object<>` are errors
  (`E_PARSE`).
- Indexed types are valid only in manifest mode. In flat mode an indexed type
  is an error (`E_UNSUPPORTED`). A path whose first segment is a type name of
  this chapter or of [Geometric types](geometric-types.md), such as
  `Nat::F<a>` or `Point::F`, is an error (`E_PARSE`) in flat mode instead,
  because the type name begins its own type. In manifest mode such a path
  resolves as any other path.
- The path of the family must not begin with the keyword `generic`. A type
  such as `generic::Point<X, generic::Base>` is an error (`E_PARSE`). A later
  segment of that path may be `generic`, and so may a segment of an
  argument or of the two paths of `Object<…>`.
