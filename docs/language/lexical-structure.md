# Lexical structure

The compiler reads each source file as a sequence of tokens. This chapter
defines the source text, the tokens and the words that the language reserves.

## Source text

A source file is UTF-8 text. Its lines end with LF (U+000A) or with CR LF
(U+000D U+000A). The characters in this table are **line separators** of other
conventions, which the language does not use:

| Characters | Names |
| --- | --- |
| U+000D without a following U+000A | Carriage return alone |
| U+000B, U+000C | Line tabulation, form feed |
| U+001C to U+001E | Information separators |
| U+0085, U+2028, U+2029 | Next line, line separator, paragraph separator |

**Whitespace** is any other character with the Unicode `White_Space` property.
Whitespace and comments separate tokens. The
[`stringify!` macro](macros-and-io.md#stringifying-tokens) records a
single space for a gap between tokens.

Rules:

- A source file must not begin with a byte order mark (U+FEFF). A byte order
  mark is an error (`E_LEX`).
- A line separator of the table must not appear anywhere in a file, including
  comments and string literals. Each is an error (`E_LEX`).
- A source file must be valid UTF-8. Another file is an error (`E_INPUT`).
- Outside comments and string literals, every character is ASCII or
  whitespace. Another character is an error (`E_LEX`).
- An ASCII character that begins no token is an error (`E_LEX`). Examples are
  `@`, `#`, `~`, a single quote, a backslash and the control
  characters.
- `&` introduces a borrow. In the indexed language the stream borrow
  follows `:` in a callback. `&&` denotes logical and.
- In [macros and IO](macros-and-io.md) `$` introduces a macro parameter,
  repetition or splice. `?` [propagates an error](expressions.md#propagation-expressions).
  `|` alone is an error (`E_UNSUPPORTED`). `||` denotes logical or.

## Comments

A line comment runs from `//` to the end of the line. It may contain Unicode
text, apart from the characters that the rules exclude. This section gives
the form of a comment in prose and not as a production, because the
[notation](notation.md#grammar) has no class for the characters that a
comment may hold.

Rules:

- A comment must not contain the bidirectional controls U+061C, U+200E,
  U+200F and U+202A to U+202E, or the invisible characters U+200B, U+2060 to
  U+206F and U+FEFF. Each is an error (`E_LEX`), because it can make the
  comment display differently from how the compiler reads the file.
- `/*` outside a comment is an error (`E_UNSUPPORTED`). The language has no
  block comments.

```vast
{{#include ../../examples/book/lexical-structure/comment.vast:comment}}
```

## Identifiers

> **Syntax**
>
> ```text
> IDENTIFIER_OR_KEYWORD ->
>     ( ASCII_LETTER | `_` ) ( ASCII_LETTER | ASCII_DIGIT | `_` )*
> IDENTIFIER -> IDENTIFIER_OR_KEYWORD except STRICT_KEYWORD
> ASCII_LETTER -> [`a`-`z`] | [`A`-`Z`]
> ASCII_DIGIT -> [`0`-`9`]
> ```

An identifier names a function, a binding, a type, a module or another
declaration. Identifiers are case sensitive. They have no length limit other
than the [input limits](../appendix/limits.md#inputs).

[Public type names](types.md#public-type-names) gives the type-naming
convention and the canonical bounded-integer vocabulary. A naming convention
does not add a type to the admitted syntax.

## Keywords

> **Syntax**
>
> ```text
> STRICT_KEYWORD -> `abstract` | `as` | `domain` | `else` | `false` | `fn`
>     | `for` | `generic` | `if` | `let` | `loop` | `method` | `mut` | `pack`
>     | `requires` | `return` | `subtype` | `true` | `type` | `unpack` | `while`
> ```

A **strict keyword** has a fixed meaning, and it is never an identifier.
`return` is reserved; a loan ends at the closing brace of its
[block](edit-authority.md#assemblies). `generic` is also a segment of a
[path](names-and-paths.md#resolution) in manifest mode. Other words act as
keywords only at the places where a construct's syntax spells them, and they
are identifiers elsewhere. Examples are `indexed`, `resource`, `scheme`,
`point`, `witness`, `fields`, `in`, `break` and `continue`.

Rules:

- Where only an expression may begin, `return`, `while`, `for`, `loop` and
  `mut` are each an error (`E_UNSUPPORTED`).
  [`while` and `loop` statements](statements.md#while-and-loop-statements)
  names the places where `loop` has a value.
- Where the syntax expects a name, `return` is an error (`E_UNSUPPORTED`), and
  `while`, `for`, `loop` and `mut` are each an error (`E_RESERVED`).
- In every other case, a strict keyword at a place where the syntax does not
  allow it is an error (`E_PARSE`). Examples are `return` at the top level of a
  file and `let fn = 1;`.

## Reserved names

A **reserved name** is an identifier that a declaration or a binding must not
use, apart from the exceptions that the rules give. These names are reserved:

| Names | Reserved for |
| --- | --- |
| `Nat`, `Int`, `Bool`, `Unit`, `Pair`, `Fn`, `Any`, `Number` | [Types](types.md) and [dispatch selectors](../stage1a.md#method-declarations) |
| `Scheme`, `CInfScheme`, `Point`, `Morphism`, `Pointed` | [Geometric types](geometric-types.md) |
| `CInfReal` | [Coefficient markers](geometric-types.md#settings-and-markers) |
| `int`, `pair`, `pair_first`, `pair_second` | [Built-in functions](expressions.md#built-in-functions) |
| `f32_of_int`, `f64_of_int`, `floor_int`, `complex`, `real_part`, `imag_part` | [Floating-point operations](expressions.md#conversions-and-complex-components) |
| `Affine`, `Base`, `origin`, `id`, `compose`, `apply`, `dim` | [Geometric operations](geometric-types.md#operations) |
| Every name that begins with `__vastitas_` | Names that the compiler generates |
| `mod`, `use`, `pub`, `self`, `super` | [Modules](modules.md) and [paths](names-and-paths.md). The names are reserved in flat mode too |
| `package`, as the name of a module or as a name that `use` binds | [Names and paths](names-and-paths.md#resolution) |

Rules:

- A reserved name as the name of a declaration or of a binding, or as a name
  that `use` binds, is an error (`E_RESERVED`).
- An `indexed` declaration may use one of the thirteen reserved names of the geometric
  core: the names of the geometric types, `CInfReal` and the seven
  geometric operations. A `use` without `as` that imports such a declaration
  binds that name too. This is how a package declares its own `Point` or
  `origin`, as [Indexed declarations](../indexed-source.md) describes.
- A function with [finite binders](functions.md) may use the name
  `compose`. A `use` that imports this function may keep its name.
- A [module](modules.md) may take the name of one of the seven geometric
  operations or the name `complex`. Both `mod dim;` and `mod complex;` are
  valid. A [dependency alias](../packages.md#manifests)
  must use a different name. A `use` of such a module
  therefore needs `as`, as in `use units::dim as measure;`. A path through
  the module names its items, and the bare name in a call stays the
  operation, as [Resolution](names-and-paths.md#resolution) says.
- In a [function with macros or IO](macros-and-io.md#calls-of-ordinary-functions),
  `match` and `macro` are also reserved. In an ordinary function they are
  identifiers, as in `let match = 1;`. There `match` before a name or a
  number begins a [`match` expression](expressions.md#match-expressions).
- A function with macros or IO has no declaration and no binding with the
  name of a type or of a constructor of its grammar, such as `Option`,
  `Vec`, `Result`, `String`, `Some`, `None`, `Ok`, `Err` and the five
  [integer types of a fixed width](types.md#integer-types-of-a-fixed-width)
  (`E_RESERVED`). In an ordinary function each of these names is an
  identifier.
- `dimension` is no reserved name. A function, a module, a dependency alias
  and a name that `use` binds may be `dimension`, as in
  `use nature::dimension;`.
- An expression that names an identifier beginning with `__vastitas_` is an
  error (`E_RESERVED`).
- [Places](diagnostics.md#places) gives the place of the diagnostic.

In this package the root module declares the file module `dim`, names
its functions through paths and calls the geometric operation `dim`:

```vast
{{#include ../../examples/packages/core/module-names/main.vast}}
```

`dim.vast` holds the items of the module:

```vast
{{#include ../../examples/packages/core/module-names/dim.vast}}
```

`main` returns 0.

In this package `units.vast` declares a module `dim`:

```vast
{{#include ../../examples/reject/packages/geometric-use/units.vast}}
```

A `use` without `as` of that module binds the reserved name:

```vast
{{#include ../../examples/reject/packages/geometric-use/main.vast}}
```

```text
{{#include ../../examples/reject/packages/geometric-use.stderr}}
```

A function must not take the name, even inside a module of that name:

```vast
{{#include ../../examples/reject/packages/geometric-function/main.vast}}
```

```text
{{#include ../../examples/reject/packages/geometric-function.stderr}}
```

## Integer literals

> **Syntax**
>
> ```text
> INTEGER_LITERAL -> ASCII_DIGIT+
> ```

An integer literal denotes a natural number in decimal notation, without a
bound on its size. Leading zeros do not change the value: `007` denotes 7.
A literal has no sign. `-1` applies [negation](expressions.md#operator-expressions)
to the literal `1`. [Literal expressions](expressions.md#literal-expressions)
say which type a literal has.

Rules:

- A letter or `_` directly after the digits of a literal is an error
  (`E_LEX`). Literals have no digit separators and no type suffixes. The
  letters `e` and `E` and the suffixes `f32` and `f64` are exceptions: they
  continue a [floating-point token](#other-literals).
- The digits before `..` or `..=` are an integer literal, so `0..5` is a
  range and not the number `0.` before `.5`.
- `0x` or `0X` begins a hexadecimal floating-point literal. A hexadecimal
  literal without a binary exponent `p` is an error (`E_LEX`). Integer literals
  have no radix prefixes.

## Other literals

> **Syntax**
>
> ```text
> FLOAT_LITERAL -> DECIMAL_FLOAT | HEX_FLOAT
> DECIMAL_FLOAT -> ASCII_DIGIT+ `.` ASCII_DIGIT* EXPONENT?
>     | ASCII_DIGIT+ EXPONENT
>     | `.` ASCII_DIGIT+ EXPONENT?
> EXPONENT -> ( `e` | `E` ) ( `+` | `-` )? ASCII_DIGIT+
> HEX_FLOAT -> ( `0x` | `0X` ) ( HEX_DIGIT+ ( `.` HEX_DIGIT* )? | `.` HEX_DIGIT+ )
>     ( `p` | `P` ) ( `+` | `-` )? ASCII_DIGIT+
> HEX_DIGIT -> ASCII_DIGIT | [`a`-`f`] | [`A`-`F`]
> STRING_LITERAL -> `"` STRING_CHARACTER* `"`
> STRING_CHARACTER -> [` `-`!`] | [`#`-`[`] | [`]`-`~`]
> TEXT_LITERAL -> `"` ( STRING_CHARACTER | TEXT_SCALAR | TEXT_ESCAPE )* `"`
> TEXT_SCALAR -> [U+0080-U+0084] | [U+0086-U+2027] | [U+202A-U+D7FF] | [U+E000-U+10FFFF]
> TEXT_ESCAPE -> `\` ( `0` | `n` | `r` | `t` | `"` | `\` )
> ```

A **floating-point literal** is a decimal number with a decimal point or an
exponent, such as `1.5` or `125e-3`, or a hexadecimal number with a binary
exponent, such as `0x1.8p0`. A **string literal** is text between double
quotes, which may hold any character apart from the line separators. Each is
a token. `STRING_LITERAL` gives recorded text, restricted to printable
ASCII other than `"` and `\`. A `TEXT_LITERAL` denotes a UTF-8 `String`
in a [value expression](macros-and-io.md#expressions-and-failure) and in a
[string expression](expressions.md#string-expressions).
It admits non-ASCII scalars and the escapes `\0`, `\n`, `\r`, `\t`, `\"`
and `\\`. The lexer retains the source spelling for macro expansion.
An escape that names no character is an error (`E_LEX`).
Between the quotes of such a literal, a line end and a control character
that is no line separator are characters of the string too, which the
production does not derive. A line end is the bytes of the file: one byte
for LF and two for CR LF.

The lexer also reads some malformed numbers as one floating-point token: a
number with the suffix `f32` or `f64`, such as `1.5f64`, and a number whose
exponent has no digits, such as `1e` or `0x1p`. Such a token matches no
production, and [Payloads](../storage/resource-programs.md#payloads) gives its
error in a payload. A letter after the digits of an exponent is no error of
the lexer: `1e5x` has the errors of a floating-point literal. A string
literal without a closing quote runs to the end of the file, and it has the
errors of a string literal.

Rules:

- A floating-point literal is valid as an
  [expression](expressions.md#literal-expressions) in manifest mode, and as a
  number of `f32(…)`, `complex32(…)`, `f64(…)` or `complex(…)` in a
  [payload](../storage/resource-programs.md#payloads) of a resource program.
  In flat mode it is an error (`E_UNSUPPORTED`) where an expression begins, and
  at any other place it is an error (`E_PARSE`).
- A string literal is a [string](expressions.md#string-expressions) as an
  expression, and it can supply the format for
  [`println!`](macros-and-io.md#output-macros). The four
  [recorded texts](physical-models.md#recorded-texts) are the regime
  of a model, the reference and the revision of a calibration and the
  fingerprint of a comparison.
- At those four places, a string literal that `STRING_LITERAL` does not
  derive is an error (`E_PARSE`): a literal without a closing quote, or with
  a character that is not printable ASCII, or with `\`. The literal is never
  decoded, and [Recorded texts](physical-models.md#recorded-texts) gives its
  bound on length.
- [Payloads](../storage/resource-programs.md#payloads) gives the errors of
  both literals in and in place of a payload.

## Punctuation

> **Syntax**
>
> ```text
> PUNCTUATION -> `+` | `-` | `*` | `/` | `!` | `&&` | `||` | `&`
>     | `==` | `!=` | `<` | `<=` | `>` | `>=`
>     | `->` | `=>` | `::` | `<:`
>     | `(` | `)` | `{` | `}` | `[` | `]`
>     | `,` | `:` | `;` | `=` | `.` | `^` | `..` | `..=` | `$` | `?`
> ```

The tokens below are punctuation. The lexer reads the longest token that
matches, so `<=` is one token, not `<` followed by `=`.

| Tokens | Use |
| --- | --- |
| `&` | Mutable borrow of a [standard stream](programs.md#standard-io) |
| `+` `-` `*` `/` `!` `&&` `\|\|` | [Operators](expressions.md#operator-expressions) |
| `==` `!=` `<` `<=` `>` `>=` | Comparisons, and `<` `>` around type arguments |
| `->` | Result types, image bindings and resource calls |
| `=>` | The output member of a [finite table row](../indexed-source.md#finite-carriers-and-tables) |
| `::` | [Paths](names-and-paths.md) |
| `<:` | [Abstract types and subtypes](../stage1a.md#abstract-types) |
| `(` `)` `{` `}` `[` `]` | Delimiters |
| `,` `:` `;` `=` | Separators |
| `.` | Ports of a [tensor network](../linalg/networks-and-packing.md) |
| `..` `..=` | Ranges of a [`for` statement](statements.md#for-statements) |
| `$` | [Macro substitution](macros-and-io.md) |
| `?` | [Propagation of an error](expressions.md#propagation-expressions) |
| `^` | Exponents in [polynomials](smooth-declarations.md#polynomial-expressions) |

Rules:

- `/` denotes division in a value expression. `%` and `/=` are errors
  (`E_UNSUPPORTED`).
- After the type arguments of a type, such as `Pair<Int>`, the parser reads the
  token `>=` as `>` followed by `=`. `let p: Pair<Int>= pair(1, 2);` is a valid
  binding.
