# The driver

This chapter describes the [driver](../appendix/glossary.md#driver): what the
compiler does between the command line and the kernel, and
between the kernel's response and the output file. It covers reading and
parsing the inputs, loading packages, writing the request, starting
the kernel, rendering diagnostics, the native build, output files, signals,
locks and the proof workers. Each section names the source file that holds the code and the
tests that pin it.

The rules that a user relies on are elsewhere, and this chapter does not
restate them. [Appendix A](../guide/cli.md) gives the commands, the options
and the environment variables. [Diagnostics](../language/diagnostics.md)
gives the form, the place, the number and the order of diagnostics and the
exit status. [Limits](../language/limits.md) and
[Appendix D](../appendix/limits.md) give the limits.
[Compiler architecture](../development/architecture.md) places the driver
among the other components.

## The command line

The [Lean entry point](https://github.com/MGYamada/Vastitas/blob/main/cli/Main.lean)
receives the bytes of each Unix argument through a small
[ABI adapter](https://github.com/MGYamada/Vastitas/blob/main/cli/argv.c).
The installed command runs as a native executable. No interpreter or build
tool handles its arguments.

1. Lean answers `--help`, `-h` and `--version` on standard output. The version
   includes the compiler version and the kernel's schema epoch, for example
   `vastitas 0.1.8 (wire protocol 10)`.
2. Lean validates the entire command, including verification and LLVM modes.
   An invalid combination produces `E_USAGE` on standard error and status 1.
3. Lean installs the [signal handlers](#subprocesses-and-signals). It sends
   `audit-lean` directly to [the proof-audit command](#the-proof-audit-command).
4. For other commands `CLI.parse` makes a `Request` for `CLI.run` in
   `cli/Driver.lean`. It holds the action, the options and the paths. The
   parser keeps a name that is not UTF-8 as bytes.
5. For `build` it checks the output path
   ([Output files](#output-files)).
6. It reads and parses the inputs and writes the request.
7. It locates and starts the kernel.
8. For `build` it runs the native build and installs the output.

The modules `cli/Platform.lean`, `cli/Process.lean` and `cli/Files.lean`
declare the operations of the system. A C file beside each of them defines
its operations. Lake compiles the two in one unit, so the C compiler compares
each definition with the declaration that Lean generates.

The steps before step 7 need no kernel. The driver therefore reports a wrong
output path and a syntax error without one.

Tests:

- `tests/driver_issues.lean::subcommand_help_succeeds_without_inputs_or_backend`
  and `version_reports_package_and_the_wire_protocol`;
- `tests/packages.lean::manifest_validation_and_cli_modes_are_explicit`, for
  the options that exclude one another;
- `tests/driver_issues.lean::invalid_output_paths_fail_before_starting_the_backend`
  and `output_protection_still_precedes_source_parsing`, for the order of
  steps 5 to 7.

## Reading inputs

`Inputs` in `cli/Frontend/Inputs.lean` is the one table of the files that a
compilation reads. Every manifest, entry file, library and module file has
one entry. It holds the path that diagnostics show, the name of the file in
the request, the canonical path, the device and inode numbers, the text and a
byte offset.

`Inputs.add` calls `Files.readBounded` in `cli/Files.lean` to read one file.

- It opens the canonical path without blocking and inspects the open
  descriptor. A descriptor that is not a regular file is `E_INPUT`. The
  driver therefore reads no byte of a FIFO or a device.
- It compares the size of the file with what is left of the budgets of
  `maxFileBytes` and `maxInputBytes`, before it reads and again for each
  block that it reads, because a file can grow. `maxFiles` bounds the
  number of entries. A file that two modules load has two entries and counts
  twice. An exceeded budget is `E_LIMIT`.
- Each input must contain UTF-8 text (`E_INPUT`).
- It checks for a signal before each block.
- An input that is the output of the command, by its path or by its device
  and inode numbers, is `E_OUTPUT` as soon as the file is read. The driver
  compares both again before it replaces the output
  ([Output files](#output-files)).

The byte offset of an entry is the offset of the entry before it, plus the
length of that entry's text, plus one. The files of one compilation therefore
occupy disjoint ranges of byte offsets. A **span** is the position of one
node of the request: a start and an end as such byte offsets, and a line and
a column that are local to the file. A span holds no path. The kernel returns
spans, and the start offset of a span gives its file.

The entry label in `file` preserves the command's spelling in
[flat mode](../appendix/glossary.md#flat-mode). With libraries, the
`root_source.files` table also records each path, byte offset and library
text, in input order. A single non-UTF-8 path also needs this table,
which preserves its Unix bytes. The entry text occurs once, in
`root_source.text`. In [manifest mode](../appendix/glossary.md#manifest-mode)
the request uses package-relative labels such as `name@version/Vastitas.toml`,
and diagnostics use the canonical path.

In flat mode `compileFlat` in `cli/Frontend.lean` reads the entry file and then
the libraries, in the order of the command. It rejects a
name that does not end in `.vast`, and a file that the command names twice,
which it finds by the canonical path (`E_INPUT`).
[Flat mode](../language/programs.md#flat-mode) gives both rules.

The table stays in memory after the request is complete.
`Inputs.diagnostic` finds the place of a kernel diagnostic in it, and
`Files.protect` keeps its files from the output.

Tests:

- `tests/input_safety.lean::blocking_and_device_sources_are_rejected_without_reading`;
- `tests/input_safety.lean::oversized_regular_input_is_rejected_before_parsing`,
  `reused_source_bytes_are_charged_for_each_logical_module` and
  `input_file_count_is_bounded_before_the_backend`;
- `tests/usability.lean::library_identity_notes_keep_library_source_locations`,
  for the place of a kernel diagnostic in a library.

## Parsing

The parser is in `cli/Frontend/` and serves both input forms.
[Lexical structure](../language/lexical-structure.md) gives the rules of
source text.

- The lexer admits ASCII identifiers. It counts positions in UTF-8 bytes and
  columns in Unicode scalar values. It rejects a byte order mark, a line
  separator other than LF and CRLF, and a character in a comment that can
  hide text (`E_LEX`).
- The parser bounds the nesting of types, expressions and blocks with
  `parseNesting`, and the depth of an expression tree with `astDepth`, both
  from `lean-kernel/compiler-limits.json`. The second bound covers a chain of
  binary operators, which the parser reads in a loop.
- The parser stops at its first error.

`compileFlat` and `compilePackages` in `cli/Frontend.lean` receive the paths of
the command as Unix bytes, and return the request or the diagnostics. A failed
input is never parsed a second time by other rules.

A flat unit goes through five steps:

1. `Lexer.lean` scans one file on demand. It skips runs of ASCII spaces,
   tabs and printable comment text, stopping before a line break or a
   non-ASCII character. If the parser stops early it
   checks the rest of that file for lexical errors, which take precedence.
2. `Parser.lean`, `Expressions.lean` and `Declarations.lean` parse that
   file independently. A construct must end in the file where it began.
3. `Families.lean` groups headers, bodies and contracts by name across
   the whole unit. A call can refer to a declaration in a later file.
4. `Resolve.lean` checks the lexical scopes and direct calls of the unit.
   A log of bindings restores each scope on exit. An explicit stack
   tracks the current call path, so a long chain does not consume the
   process stack. The kernel checks calls between specialized methods.
   The frontend reports all name errors it finds, then rejects a `main`
   supplied by a library (`E_LIBRARY`) if name resolution succeeded.
5. `Wire.lean` writes the request. On failure the frontend renders the
   positioned diagnostics against the table of the inputs.

`parseModule` in `Modules.lean` parses one module file of a package with the
same steps 1 and 2 and with the package syntax: `mod`, `use`, `pub` and the
declarations that only packages have. It runs no resolver. Every path of the
source reaches the request unresolved, and the kernel resolves it. The result
holds one record for the module and for each inline module, and the list of the
`mod name;` declarations whose files the loader has to read.

These files hold the syntax that only packages have:

- `Indexed.lean` and `Polynomial.lean` parse indexed declarations, indexed type
  annotations and typed `pack` expressions. They mark a module that uses one,
  which decides the field `legacy_geometry` of the request.
- `Resource.lean` parses resource functions and their
  statements. It checks that the kernel's decoder can read the statements of
  each function within its bound. `Packages.load` adds up the `value`
  blocks of all resource functions and compares the sum with the bound of
  the kernel. A program beyond one of the two bounds is `E_RESOURCE_LIMIT`
  at the function.
- `ExactFloat.lean` converts the literal of an `f64(…)` payload
  to its bits. It accepts a decimal literal only when an integer
  reconstruction of the bits equals the literal.
- `Authority.lean` parses grants, delegations, transfers, contributions and
  `assemble` blocks.

`Syntax.lean` defines the records that the parser writes and `Wire.lean`
encodes. The list `primitives` of `Indexed.lean` gives the fields of each
indexed primitive and how the source spells them.
`scripts/check_primitive_table.py` compares it with the families of the
kernel, and CI fails when they differ. No identifier of a
source file becomes Lean code: the kernel names every generated definition
itself.

Tests:

- `cli/Frontend/Tests.lean`, imported by `cli.Tests`, for lexical precedence,
  byte offsets, cross-file declarations, scope, recursion, exact literals,
  manifests, the names of files and the size limit;
- `tests/package_frontend.lean`, which compares the requests and diagnostics of
  497 programs with those of the previous frontend;
- `tests/resolver_scaling.lean` for 90,000 local bindings, and
  `tests/package_scaling.lean` for tables, dependencies, statements and nested blocks;
- `tests/frontend_diagnostics.lean::source_cases_produce_the_recorded_frontend_diagnostics`;
- `tests/compiler.lean::excessive_source_nesting_is_a_diagnostic_not_a_process_abort`
  and `tests/stabilization.lean::else_if_limit_names_the_chain_and_accepts_the_documented_boundary`;
- `tests/promotion.lean::stdlib_ir_matches_proof_fixture`, which compares the
  whole request of three library files with a recorded file;
- `tests/usability_kernel.lean::frontend_and_kernel_use_the_same_name_violation_codes`.

## Loading packages

`cli/Frontend/Packages.lean` loads the packages of manifest mode.
[Packages](../packages.md) and [Modules](../language/modules.md) give the
rules. `Packages.load` starts at the root manifest.

It handles one manifest as follows:

- It rejects a manifest whose file name is not `Vastitas.toml` (`E_INPUT`),
  as [Manifests](../packages.md#manifests) requires. After it reads the
  name and version, it relabels the manifest `name@version/Vastitas.toml`,
  the `source` of the package in the request. Another manifest with that
  label is `E_DUPLICATE`.
- A dependency that names a manifest on the current chain of dependencies
  is `E_CYCLE`. The loader loads a manifest once, by its canonical path, so
  two dependency aliases of one location yield one package. `packageNesting` bounds the depth
  of the dependencies. The loader keeps, for each loaded package, the number
  of packages on the longest chain that starts at it, so a package that a
  chain reaches after it was loaded counts with all its descendants.
- `cli/Frontend/Toml.lean` reads TOML 1.0, and `cli/Frontend/Manifest.lean`
  decodes the manifest into records that admit no unknown
  key. An error of the manifest is `E_MANIFEST`.
- The loader loads the dependencies in the order of their aliases and then
  the modules of the package. The packages of the request are therefore in
  an order in which a package follows its dependencies.

It handles one module file as follows:

- It compares the canonical path of the file with the directory of the
  manifest, so it rejects a symbolic link that leaves the package
  (`E_INPUT`).
- The device and inode numbers of the files on the current chain of `mod`
  declarations form a set. A file that is in the set is `E_CYCLE`.
- For each `mod name;` the loader looks for `name.vast` and `name/mod.vast`
  below the directory of the root file. `existence` compares each component
  with the names that the directory lists, so a file whose name differs only
  in case does not count on a file system that ignores case, and a path that
  ends at a directory does not count. The loader rejects a declaration for
  which neither file or both files exist (`E_INPUT`).
- The loader counts every module record, including inline modules and a file
  that two `mod` declarations load, against the limit of 4096 modules.

[Module declarations](../language/modules.md#module-declarations) gives the
rules on module files that these checks enforce.

The loader loads no package for a path of the source, and every path stays in
the request as the source writes it, the recipient of a grant included. When
all packages are loaded, `prepare` follows the imports for two purposes: it
writes a function without a header that another declaration edits as a family
with one method, and it rejects an import that binds a module to a reserved
name. The kernel resolves every reference again and alone decides over
visibility and edit authority.

Tests:

- `tests/packages.lean::manifest_validation_and_cli_modes_are_explicit`,
  `dependency_cycles_collisions_and_main_selection_are_checked`,
  `one_name_and_version_is_one_package` and
  `filesystem_escape_and_module_loading_cycles_are_rejected`;
- `tests/verification_modes.lean::packages_at_two_locations_give_one_proof_input`,
  for the labels of a request;
- `tests/driver_hardening.lean::module_files_must_match_module_names_exactly`;
- `tests/input_safety.lean::symlink_module_fanout_is_bounded_across_the_package_closure`.

## Writing the request

The frontend writes one request of the wire protocol, the schema epoch
`protocol` of `cli/Frontend/Wire.lean`. A `#guard` in that file compares the number with
`currentProtocol` in `lean-kernel/VastitasKernel/Protocol.lean` and fails the
build of the compiler when the two differ. Every request is a package request without the field
`input`.
[Flat programs and the legacy geometry](../protocol.md#flat-programs-and-the-legacy-geometry)
gives the requests that carry the field `legacy_geometry`.

- In indexed flat mode the request has the public root module of the package
  `legacy_flat`. Every function, generic and abstract type is public.
  The request always carries `legacy_geometry`.
- In manifest mode `Packages.legacyGeometry` sets `legacy_geometry` unless a module of the program
  has a record of that list, or a manifest has a `geometry_compat` export.

The driver shows the diagnostics of the kernel for a flat unit without the
package prefix `legacy_flat::` (`cli/Checker.lean`), so they name the flat
unit's declarations as its source does. The driver adds a note about
`geometry_compat` when a package with indexed stream output needs the
legacy geometry.

For an ordinary program that uses macros, IO or strings, the driver
captures the spelled tokens before any expansion. `Surface.lean` selects
this path from the tokens of a file. A name such as `fs` or `File` counts
only if its path or import leads to a dependency with macros or IO, or if
no declaration of the program has the name. When a file uses such a name
before the loader reaches its declaration, the loader reads the package once
more with all its declared names.

In a package each file takes the path that its own tokens select
(`completeModules` in `cli/Frontend/Packages.lean`). A file of the indexed
language that names, through a path, a function, a macro or an import of
a captured file is captured too, and so on for the files that name its
declarations. `lead` follows each path through the modules of the package
and of its dependencies, and through the `use` items that name a module,
of the file and of the modules on the way. For each package from which a
path can reach a captured file, the loader keeps the modules, the names
that each captured module declares or imports, the `use` items of each
module and the names of the dependencies. One path follows at most 64
names, and `use` items inside `use` items to a depth of 8. A file with an
inline module or a declaration that is no function has no captured form
and stays in the indexed language. The
loader reads each file a fixed number of times and follows each path
once. A captured file passes its grammar on along the recorded uses, so
the work is linear in the size of the sources.
Where a file of the indexed language names a macro or a function with
macros or IO of a captured file, the kernel reports `E_NAME`. It follows
the path at that place in its index of the captured files, and adds a note
with the declaration when the path leads to one.
The [reference](../language/macros-and-io.md#calls-of-ordinary-functions)
states the rule.

For a captured file the driver proposes the ordinary functions
(`Surface.shared` in `cli/Frontend/Routes.lean`). A function is in the
proposal when it has no effect contract, the scan that selects the path of
a file finds no macro call and no IO form in its text, and the parser of
the indexed language reads it as one function with a body. A macro call in
a function with one of the four forms below is no such form. The proposal is
the text of the file with blanks for every other item. It keeps the
`mod name;` items, the proposed functions and the `use` items that a
proposed function or another module can use. The parser of the indexed
language reads that text, and its functions and imports are the
declaration table of the module in the request. The
[kernel](../protocol.md#token-bearing-modules) decides which checker reads
each function. A function with `while`, `loop`, a finite binder or a type
`Fn<…>` has no other reading. So an error of the parser of the indexed
language in such a function is the error of the file. A function without
these forms that this parser refuses stays out of the proposal, and the
kernel reads it from its tokens. A form of a program without a manifest
that keeps a function with one of these forms out of the proposal is an
error too (`E_UNSUPPORTED`).

Both grammars have `match`, `Option<T>`, `Result<T, E>`, `Vec<Int>`, the
brackets of a vector, the integer types of a fixed width `I64`, `I32`,
`U8`, `USize` and `U64`, the error types `ErrorKind`, `UTF8Error` and
`IOError`, the type `String` and the string literal, and each selects the
path of a file. For a function
with one of the four forms above the scan counts none of them (`options` of
`Surface.chooser`), so such a function is in the proposal with its `match`
expressions, its options, its results, its vectors, its integers of a
fixed width, its error types and its strings. The scan does not count an
expression statement of such a function either, so the parser of the
ordinary grammar gives its error. The names `Some`, `None`,
`Option`, `Ok`, `Err`, `Result`, `Vec`, `len`, `get`, `byte_len`,
`scalar_len` and `is_boundary` in it do not count as names of the
macro and IO language either. A function without these forms that has a
`match`, an option type, a result type, a vector type, a bracket, an integer
type of a fixed width, an error type, the type `String` or a string literal
stays out of the proposal. `String::new()` is a form of the macro and IO
language alone, so a function with it and one of the four forms has no
checker.

The parser of the ordinary grammar reads each of the five names, each of
the three names of an error type and the name `String` as a type where a
type stands alone (`namedType` of `Frontend/Parser.lean`), and it reserves
none of them. Such
a type is no dispatch selector (`Decl.dispatch`), so a function with a
parameter of one of them is a direct function. A module whose abstract
type, import, function or contract has one of these names has no such type
of that name (`bound` of `group` in `Frontend/Families.lean`): the name is
a selector there, and the function is a method. The kernel applies the same
rule to every type that the ordinary checker reads. The proposal of a file
with macros or IO has no method, so the name of an error type or of the
string type (`libraryType`) is the type there also where a function of the
proposal has the name (`proposal` of `group`), and the kernel refuses the
type.

The lexer gives a string literal as one token with its spelling, from the
first quote through the last (`literal` of `Frontend/Lexer.lean`). In a file
with macros or IO a literal without a closing quote is the error of the
lexer (`E_LEX`). In every other file such a literal is a token without a
spelling to the end of the file, and the parser of its place gives the
error: that of a recorded text (`E_PARSE`), or that of an expression
(`E_LEX`). The parser of the
ordinary grammar makes the node `text` of `Frontend/Syntax.lean` with the
spelling. It decodes no escape: the kernel reads the spelling from the
source again and decodes it. `.byte_len()`, `.scalar_len()` and
`.is_boundary(i)` after a value are the node `method`, as `.len()` and
`.get(i)` are (`textMethods` of `Frontend/Expressions.lean`), and the parser
counts their arguments (`E_ARITY`).

A `?` after an operand is the node `propagate` of `Frontend/Syntax.lean`
(`operators` of `Frontend/Expressions.lean`), with the same precedence as a
call. After a conditional with `else` and after a floating-point block it
takes their value, because no statement begins with `?`. The parser refuses
`a ? b : c` itself: `ternary` looks for the `:` after the operand that
follows the `?`, over 64 tokens at most. The scan that selects the path of a
file does not count a `?`: a function with one has a result type in its
signature.

In the proposal of a file with macros or IO, a path before `!` and `(` is
a macro call of the ordinary grammar (`macroCall` of
`Frontend/Expressions.lean`, with `macros` of the cursor). The parser reads
the tokens to the closing parenthesis with the lexer alone and counts the
three kinds of brackets, and it makes the node `macroCall` of
`Frontend/Syntax.lean` with the path and the place of the call. The tokens
between the parentheses are in no tree: the kernel reads them from the
token table when it expands the call. In every other text the same tokens
are the error of a macro call in an ordinary module (`macroError`). The
scan counts a macro call only for a function without one of the four forms
(`options`), so a function with one of them is in the proposal with its
calls. The tokens between the parentheses of a call choose nothing: the
scan passes over them in such a function, and `ordinaryForm` of
`Frontend/Routes.lean` finds no loop and no `Fn` type there, so the word
`while` in an argument makes no function a function of the ordinary grammar
alone. The resolver of names reads nothing of a call
(`Frontend/Resolve.lean`): the kernel resolves the macro and the names of
the expansion.

`ErrorKind::Name` and `IOError::Name` are paths of the ordinary grammar in
both modes (`reference` of `Frontend/Expressions.lean`), and the kernel
decides whether the first is the constant of a kind and the second a
constructor of an IO error. A pattern `IOError::Name` or `IOError::Name(p)`
is the pattern `fault` of `Frontend/Syntax.lean` with the name as the source
has it, and the kernel reads the name. In the scan, `ErrorKind` or
`IOError` before `::` selects the macro and IO language for a function
without one of the four forms alone, and in a function with one of them the
path keeps the function in the proposal (`foreignPath` of
`Frontend/Routes.lean`). An import of an error type or of the string type
of a file with macros or IO, such as `use monad::io::ErrorKind;`,
`use monad::io::IOError;` and `use std::utf8::String;`,
binds no name in the proposal (`proposal` of `Items.close`), so the name
stays the type for the proposed functions. The kernel leaves an import of a
declaration of the macro and IO language out of the view of the ordinary
checker as well.

After an `if` with `else` or a floating-point block at the start of a
statement, `blockForm` of `Frontend/Expressions.lean` reads the brackets by
their text (`brackets`): one expression and `]` make an index of the value
of the `if` or of the block, and `]` at once or a comma make a vector after
the statement. The kernel reads the same text again (`afterControl` of
`MethodBodyText.lean`) and refuses a tree with the other reading.

The names that a captured file gives to `lead` leave out the functions
that stay ordinary for sure (`Shared.sure`): no name in such a function can
mean a macro, a function outside the proposal, an import or an operation of
the macro and IO language, and the same holds for the proposed functions
that it names. The driver decides that from the tokens. A name that the
function binds as a parameter, with `let` or with `for` means that binding,
`self::name` means the declaration `name` of the module,
`ErrorKind::Name` is a kind and `IOError::Name` a constructor where no item
and no dependency of the file has the name before the `::`
(`errorOwners` of `Frontend/Routes.lean`), and any other path can lead
anywhere. A file that names such a function alone is not
captured. A file of the ordinary grammar that is captured gets the same
set when the loader captures it, so a file that names only its sure
functions keeps its grammar.

A flat entry with
`--dep` has a synthetic manifest and an ordered module per source file.
The files share one scope and are modules of their own in the tables. So
the driver proposes ordinary functions for a program of one file alone,
and leaves out a function with a path from `package` or `super`. A program
without `--dep` is one module, and the driver proposes the ordinary
functions of all its files unless a file has a `use` or a `mod` item. It
leaves out a `pub` function and a function with a path there, because the
grammar of such a unit has neither.
The loader resolves the real manifests from the command's paths and
checks their identities. `--lib` files share the entry namespace. The
kernel independently checks the synthetic records and actual inputs
under the [token table rules](../protocol.md#token-bearing-modules).
The originals are used for diagnostics, revision matching and output
protection. The compiler creates no manifest on disk for this operation.

`Wire.request` first counts the bytes and stops at the limit `requestBytes`
of `lean-kernel/compiler-limits.json`, which also bounds the requests that the
kernel reads. A request beyond it is `E_LIMIT` at `FILE:1:1`, and the driver
never holds it. A second pass writes a request within the limit into a buffer
of its size. Every consumer reads that buffer. Only
`--expect-function-revision` makes a copy, to append the original receipt. The
driver sends the same request for `check` and for `build`. It requires the
version of a successful response to be `protocol` of
`cli/Frontend/Wire.lean` (`E_PROTOCOL`). Lean compares that number with the one
of the kernel when it compiles the module. The driver shows the diagnostics of a failure
response of another version and adds a note. A kernel of another build
answers a request of another version with the diagnostic of
[Other versions](../protocol.md#other-versions).

Tests:

- `tests/flat_frontend.lean`, which compares the bytes sent by `check` and
  `build` with the previous frontend's request, replays them through the
  independent kernel and checks rejection after changes to the source,
  offsets or expression. It also checks the previous function revision
  against a native build and the executable's two output streams;
- `tests/package_frontend.lean`, which compares the same requests and the
  previous function revision for three packages, checks that a changed body is
  refused and the output kept, and compares the requests and diagnostics of
  small programs that together use each kind of declaration;
- `tests/protocol_epoch.lean`, for the one version of the driver, the kernel
  and `--version`, and the requests of every other version;
- `tests/packages.lean::package_requests_do_not_fall_back_to_a_protocol_two_backend`;
- `bounded` in `cli/Frontend/Tests.lean`, for the size limit, and the
  ignored `tests/input_safety.lean::request_bound_is_a_limit_of_the_program`;
- `tests/driver_issues.lean::mismatched_failure_version_preserves_diagnostics_but_success_is_rejected`;
- `tests/edit_authority.lean` and `tests/protocol_shape.lean`, which read the
  version and the fields of requests that the driver writes for packages;
  `tests/protocol_shape.lean::package_requests_carry_legacy_geometry_exactly_without_indexed_records`
  and `flat_requests_carry_legacy_geometry` pin the requests with
  `legacy_geometry`.

## Starting the kernel

`Kernel.locate` in `cli/Kernel.lean` uses `VASTITAS_KERNEL` when set.
Otherwise it looks for `.lake/build/bin/vastitas-kernel` in the
[kernel root](../appendix/glossary.md#kernel-root). `Kernel.root` resolves
`VASTITAS_KERNEL_ROOT` or the `lean-kernel` directory of the build tree.
An explicit executable needs no root.
A missing default executable gives `E_BACKEND` and build instructions.
[The kernel and its build identity](../guide/cli.md#the-kernel-and-its-build-identity)
gives the rules.

`Kernel.invoke` passes the mode and, for a targeted request, the triple
and data layout. It writes the request in blocks to standard input. It keeps
up to 256 MiB of standard output and rejects a larger response. For small responses the
buffer grows on demand. After 512 KiB it reserves up to 8 MiB. After 8 MiB
it reserves the full response limit, initializing only the bytes received.
This bounds the last resize to copying at most 8 MiB.

### The build identity

The number of the wire protocol is a schema epoch and need not change
between releases. A kernel of another revision can therefore answer a
request of the same version. The
[build identity](../appendix/glossary.md#build-identity) ties a kernel
executable to a driver. This section says how each side computes it.

- The kernel computes the digest while Lean elaborates `Main.lean`
  (`kernel_source_digest%` in `VastitasKernel/BuildIdentity.lean`). The
  digest covers `Main.lean`, every module that it imports and whose source
  lies in the kernel package, and `compiler-limits.json`. Every response
  carries the identity in the field `kernel`.
- `kernelInputs` in `cli/Identity.lean` finds the same files among the sources
  that the driver is built from. Lake runs the program `vastitas-identity` on
  every build. It writes the digest with the version of the compiler to a file
  that `cli/Embedded.lean` embeds. When the text of the file is the same, Lake
  links nothing again.
- The digest is FNV-1a with 64 bits over the path, the size and the bytes
  of each file, in the order of the paths.
- `lean-kernel/lakefile.toml` names each digested file as an input of the
  executable. Lake therefore elaborates `Main` again, with its digest, when
  a file changes that changes no compiled module.

`Checker.run` in `cli/Checker.lean` decodes the response and preserves the
spelling of the function revision. `Kernel.verdict` checks the status, wire version and identity.
The checks run in this order.

1. A kernel that does not start, and a failure of the capture other than
   an interruption, are `E_BACKEND`.
2. Standard output that is not one JSON value is `E_PROTOCOL`, followed by
   the standard error of the kernel. A kernel that exits without a response
   has this form, whatever its exit status.
3. For a failure response, one whose `ok` is `false`, the driver renders the
   diagnostics. It adds a note for another version, and a note that the
   diagnostics may come from a stale or foreign kernel when the identity is
   missing or differs. A failure response without a diagnostic is
   `E_PROTOCOL`.
4. Any other response of another version than the request is `E_PROTOCOL`.
5. A response of the version of the request whose `ok` is not `true`, and a
   kernel that exits with an unsuccessful status, are `E_BACKEND`.
6. A success response whose identity is missing or differs is `E_BACKEND`.

The identity covers the kernel executable. It does not cover the files that
a native build compiles, which [The native build](#the-native-build)
compares.

Tests:

- `tests/compiler.lean::backend_is_required_and_failure_has_no_frontend_fallback`;
- `tests/driver_issues.lean::explicit_kernel_check_does_not_require_a_kernel_root`
  and `unbuilt_default_kernel_names_its_absolute_root`;
- `tests/driver_hardening.lean::kernel_build_identity_fails_closed`,
  `kernel_build_identity_covers_the_compiler_limits` and
  `kernel_executable_needs_every_file_of_its_identity`;
- `tests/driver_hardening.lean::subprocess_output_is_bounded`.

## Rendering diagnostics

A diagnostic of the frontend and a diagnostic of the kernel take the same
form. `Inputs.diagnostic` finds the file of the span, and writes the path, the
line, the column, the code and the message.
[Diagnostic lines](../language/diagnostics.md#diagnostic-lines) gives the
form.

- For a kernel diagnostic `cli/Checker.lean` reads `code`, `message` and `span`
  from the response. It renders each entry of `notes` as a line with the
  code `note` and the place of the note.
- `shownText` in `cli/Platform.lean` writes every path, and the message of every
  diagnostic with a place and of its notes. It writes some characters as
  their code points.
  [Names and text in diagnostics](../language/diagnostics.md#names-and-text-in-diagnostics)
  gives the rule and the characters.
- The driver writes three texts as the child process wrote them: the
  standard error of the kernel after an `E_PROTOCOL` for a response that is
  not JSON and after an `E_BACKEND` for a failed kernel, and the output of
  Lake after `E_BUILD`.
- `Manifest.parse` renders an error of a manifest. It shows
  the quoted line of the manifest through `shownText` and moves the marks
  under the line by the width that the names add.
- An error without a place is the code and the message alone. The errors of
  the command line, of the output path, of the kernel process and of the
  native build have this form.

Tests:

- `cli/Tests.lean` and `cli/Frontend/Tests.lean`;
- `tests/input_safety.lean`: the six tests whose names end in
  `no_terminal_controls`;
- `tests/packages.lean::package_diagnostics_preserve_main_and_identify_the_declaring_manifest`
  and `namespace_diagnostics_render_source_names_and_keep_locations`.

## The native build

The driver gets the native target triple and layout from libLLVM.
The kernel action `llvm-build` requires an entry and checks the module.
A program beyond a [limit](../language/limits.md#limits-of-llvm-builds)
produces `E_LIMIT`. The driver rejects a
library, another target, a malformed report and obsolete Lean source fields.
With `--mode` it compares the complete LLVM report with that of the proof
input before replay. An error at any stage prevents installation.

`build` in `cli/Build.lean` stages the assembly in a private directory.
`emitObject` in `cli/LLVM.lean` compares every byte of the file with the
module that the kernel returned, checks the target and layout and asks LLVM to
verify the module before it emits an object in the process of the driver.
The modules under `cli/Build/` copy the selected runtime inputs to the private
directory and write their digests, with that of the object, to the
[build record](../guide/cli.md#numerical-builds). The driver links there and
installs only the finished executable.
[LLVM builds](../guide/cli.md#llvm-preview) describes the runtime choices.

### The generated runtime

For example, a program that computes with an `Int` in a resource function
can need two modules. The kernel emits the program, with calls to the
versioned integer and storage interfaces. The driver builds the definitions
of those calls from `cli/Runtime.lean` for the same target.
Only the program belongs to the [proof input](../verification.md).
The source of the runtime is fixed in the compiler.

| Component | What the object supplies |
| --- | --- |
| `exact` | Arithmetic and comparison on borrowed operands, conversion, pairs, retain and release, and the process status |
| `extent` | Conversion from a boxed integer to a word for an arena operation |
| `output` | Formatting, buffering, writes and final flush for indexed output |
| `stdio` | The `monad::io` and `monad::fs` host, including actions, UTF-8, byte vectors, formatting, files and buffered transfers |
| `primitive` | Translation between the variable argument list of a checked call and the operand list of `PrimitiveRuntime` |
| `storage` | The arena, views, byte transfers, packing, diagonal operations and diagnostics |
| `gemm` | Coefficient and layout checks, the scalar dot product, diagonal pairing and calls to OpenBLAS |

A literal exit status can need no runtime object. A storage program can use
one without linking Lean. The GEMM adapter shares the program's arena.
Only a program that uses GEMM needs the [OpenBLAS header checks and static
archive](numerical-backend.md#build-and-dependency-boundary). Indexed primitives
use a separate Lean archive. The test emitter also supplies `scalar` for
quotient comparisons. Public scalar expressions use the kernel's LLVM instructions.

The single-threaded stream host borrows its arguments and retains references
stored in constructors. A vector builder consumes its array on each push.
Input keeps incomplete UTF-8 sequences across reads. Output retries interrupted
writes from the first undelivered byte. A failure while flushing stdout before
stderr remains available to the next stdout operation.

A file has one Lean external object. Its 48-byte state contains a reference
to the byte buffer, the descriptor, capacity, cursor, initialized length
and mode, each in an eight-byte slot. Moving the handle into a buffer
changes the same state. A slice keeps the byte allocation alive. It has no
reference to the descriptor. Moving an owner out of a local clears its
slot so the old binding cannot delay the final flush. Releasing the last
owner attempts a flush, calls `close` once and releases the buffer and
state. The caller needs an explicit `flush` to observe a write error.

`FileHandle.lean` selects the Unix flags and captures the OS error before
releasing temporary path storage. `FileRead.lean` uses `fstat` to reserve
space for a whole regular file of up to 128 MiB plus a byte for the EOF
probe. It reads until EOF even if the size changes. On macOS a single
`read` or `write` asks for at most 2³¹ − 1 bytes, since the host rejects a
larger request. The loops continue after the short count. `FileTransfer.lean`
reuses a reader's empty buffer of at least 64 KiB for `io::copy`. Other
copies use one 64 KiB allocation. `FileSeek.lean` accounts for unread
bytes in a reader and pending writes in a writer. The
[file tests](../development/validation.md#file-io) check the ABI and
the behavior at transfer boundaries.

`cli/Runtime/IR.lean` gives the operations and types.
`cli/Runtime/Emit.lean` checks the arguments, results, scopes and calls while
it prints each definition. Branches have separate scopes. The check visits
both arms, including unused results. A pointer into a record keeps the
remaining byte count. Only a declared pointer field can expose another region.
The checker rejects a wrong right, an access past a fixed extent, a type
mismatch, an unsupported promise or an unknown callee. When a diagnostic
or output helper takes a local buffer and its capacity separately, the
checker requires a constant capacity within the buffer. Only an allocation
base can be passed to `free`. A loan, an offset and a stack slot lack that
type. The arena separately checks the lifetime of each slot.

#### What the memory proofs cover

`cli/Runtime/Memory.lean` represents a byte by an optional value. A missing
byte is uninitialized. A loan names an allocation, an offset, an extent and
a right. Allocation reserves a fresh slot and checks the live byte budget.
A failed operation returns a status. A successful free retires its identity.
Zero bytes consume a slot and require no payload allocation.

The memory events describe one path after the program has computed the
operands and selected the branches. In `cli/Runtime/Safety.lean`,
`run_safe` proves that every access in a successful trace has the right and
bounds of a live loan at that step. A read sees only initialized bytes.
A transfer has equal lengths and disjoint ranges. For a failed trace,
`run_error` identifies the first failing event and proves safety of the
preceding events in their execution order. A store leaves other
allocations unchanged. `store_bytes` gives the content of the written range
and preserves every byte outside it, including uninitialized gaps.
`load_bytes` and `copy_bytes` relate each result byte to its source before
the transfer, including separate views of the same allocation.
`dense_word_bounds` bounds both products of dimensions before scaling and
the byte end after the division guard. `cell_in_view` proves the bound
on the last byte of a cell for both orientations of a rectangle over
natural numbers. It shares the offset and end expressions with the
generator. `complex_pair_in_view` bounds the 16-byte store of two adjacent
complex binary32 cells. `complex_tail` places an odd final cell directly
after the pairs.

For the tagged integer ABI, `Exact.tagMask_iff` proves over 64-bit words
that testing two low bits together is equivalent to testing each operand.
`Exact.sum_bound` proves that adding the two untagged natural numbers fits
one word. It also proves when the result can be tagged again. Larger sums
use the arbitrary-precision runtime.

The checker uses the same `Claim.check` as the memory model.
`checkFunction_safe` proves that its recorded byte accesses have the
requested rights and respect every fixed limit. For each fixed claim,
`Claim.Valid.resolve_fixed` proves that the access resolves if the caller
supplies a live loan with the declared rights and extent at the chosen
offset. A dynamic limit leaves a preflight obligation. These theorems
do not prove that execution of the emitted LLVM has the modeled trace.
Native tests exercise that boundary.

`lake build cli.Tests` checks the axiom dependencies of the imported
runtime theorems, including private ones. It allows only `propext`,
`Quot.sound` and `Classical.choice`. The kernel and oracle have their own
[axiom audit](../verification.md).

#### Scalar transfers and conversions

The [resource entry](resource-checking.md#reading-and-writing-scalar-values)
passes the address of a private 16-byte temporary to `vq_storage_exchange`.
The mode word selects a fill (0), a single write (1) or a read (2).
The adapter checks the words before narrowing the handle, transpose flag,
representation and mode. A fill requires zero coordinates. A read or write
checks logical coordinates against the view. Only the 4, 8 or 16 bytes of
the selected scalar move. Neither padding nor the rest of the temporary
is part of the result.

For [explicit conversions](../language/expressions.md#conversions-and-complex-components),
the generated runtime reads the integer magnitude and rounds once to the
binary format. The inverse extracts the exponent and significand from the
bits and adjusts an inexact negative value downwards. Only integer operations
and bitcasts are needed. The [native checks](../development/validation.md)
compare both widths with an independent integer reference.

#### Checks before memory operations

The [resource checker](resource-checking.md) supplies the loan order,
initialized ranges and representation of the scheduled operands. The native
arena stores a data pointer, capacity, representation and slot state. It
needs no second array of initialization bits. The host supplies valid
descriptors and heap objects for the duration of the synchronous call.
A foreign caller has the same obligations.

Before a nonempty transfer, the runtime checks live handles, physical
dimensions, leading dimensions, byte arithmetic and the capacity of each
region. It checks the component alignment and the address of the last byte.
An identical copy needs no movement. Distinct views of one allocation can
share a call when their accessed envelopes are disjoint. A transfer checks
the write counters before changing the destination. Packing writes to the
destination in the schedule and allocates no hidden buffer. A regrouping
copies a whole run when both views have the same contiguous axis. The
cell path follows the destination order. It specializes runs of one or
two cells and issues one transfer per cell on this path.

A complex scaling with a uniform weight and an adjoint with a uniform
source diagonal use 128 bits for two binary32 cells or one binary64 cell.
The first case reads two separate cells at the input stride and handles
an odd final cell separately. Conjugation flips the imaginary sign bit
in each binary32 pair and in the second word of a binary64 pair. The
adjoint keeps multiplication and division separate in the precision of
each component. Tests compare the resulting bits with scalar operations
on padded and transposed views and check guards around short columns.
The memory theorems above concern the byte ranges. They give no
floating-point error bound.

| LLVM operation | Premise and its check |
| --- | --- |
| Address and integer arithmetic | The printer emits no `inbounds` or `nuw`. The runtime checks dimensions and products before forming the data address. |
| Ordinary byte loads and stores | The alignment is one byte. The generator refuses a stronger promise. |
| Copy | No parameter claims `noalias`. The transfer checks disjointness, or copies between separate scratch and data regions. A fill reads only an earlier initialized block. |
| Local pointer slots | The generator allocates the slot at alignment eight. Only a slot can supply its address. |
| Variadic primitives | `va_start`, `va_arg` and `va_end` require a variadic signature and a 24-byte local slot aligned to 16. An offset into a byte array cannot supply it. |
| Shared reference count | The pinned Lean header gives the field. The runtime checks alignment four before the atomic decrement of a shared count. |
| Indirect arguments and results | The host ABI passes large records indirectly. Linux x86-64 copies arguments by value. Both targets supply an aligned result area for statistics. The C header comparison and layout tests check sizes, offsets and alignments. |

`scripts/emit_runtime.lean --header` prints the declarations derived from the
signatures. `cli.Tests.Runtime` checks the copy in
`lean-kernel/native/runtime_abi.h`. The ABI covers Linux x86-64 and macOS
arm64 with the pinned Lean toolchain. Layout of heap objects, the foreign
functions, the assembler and LLVM optimization remain assumptions.

#### Object identity

The driver stages `runtime.ll` and compares every byte with the generated
buffer. LLVM checks the target and verifies the module before and after
`default<O2>`. The driver links `runtime.o` beside `program.o`. The program
retains its own code generation settings. A failed comparison, verification
or link leaves the installed output intact.

A program with macros or IO that calls functions of ordinary modules has
a second checked module, [`callees`](../protocol.md#token-bearing-modules).
The driver stages it as `callees.ll`, compiles it with the settings of the
program module and links `callees.o` beside `program.o`. The native build
record holds its text in `llvm.callees`, and `link_inputs.sha256` includes
`callees.o`. `check --llvm-preview` prints the program module alone and
writes a note about the second module to standard error.

The native build record preserves the checked module's `llvm.originals`
mapping and `llvm.unreachable` names. A program can reproduce the same
instructions after an edit confined to an unused body. The function
revision still covers that edit.

The build record holds the implementation identifier, components, pipeline
and file names under `runtime`. Its value is `null` when the program needs
no runtime object. `link_inputs.sha256` includes both `runtime.ll` and
`runtime.o`. On Linux the record uses a nonallocated ELF section with
`SHF_GNU_RETAIN` so the linker keeps it during section garbage collection.
The hashes identify the inputs to one build. A proof of program bytes
does not certify the runtime object or the linked executable.

### The connection generated from Lean

`vastitas build` and the program `vastitas-llvm`, which the checks of the
native toolchain use, call LLVM through `cli/LLVM.lean`.

- `cli/LLVM/API.lean` declares each function of the LLVM C API with its type.
  It selects the functions that initialize the LLVM target of the platform
  that builds the compiler.
- `cli/LLVM/Generate.lean` reads these declarations and the representation
  that the Lean compiler recorded for each argument. It writes `lib.rs`, one
  constant of the exact type for each function of `llvm-sys`, and `llvm.c`,
  which converts between Lean and C values. An unknown type stops the build.
- `llvm/connection` holds the Cargo manifest, whose one direct dependency is
  the pinned `llvm-sys`, and its lock file. Its features leave out the C code
  of `llvm-sys`, so Cargo does not read the SDK. Lake builds the package with
  the generated `lib.rs` and links the static LLVM libraries that
  `llvm-config` lists. The path of the SDK can contain a space.

Rust rejects a declaration whose arguments, result or enumeration values
differ from `llvm-sys`, and the C compiler compares `llvm.c` with the code
that Lean generates for the declarations.
`emitObject` keeps the bytes that it compared at their address until LLVM has
made the object.

```sh
lake build vastitas-llvm
```

Tests:

- `scripts/check_llvm_connection.py` and
  `scripts/test_check_llvm_connection.py`;
- `experiments/compiler_validation/llvm/check_handoff.py`.

## Output files

The driver replaces the output file in one step and leaves an existing file
as it is until that step.

- `Files.target` runs before the driver reads an input. It rejects a
  path that names no file, a path whose directory does not exist, and an
  existing output that is neither a regular file nor a symbolic link to one
  (`E_OUTPUT`).
- A **staging file** is a file beside the final place of the output, to
  which the driver copies the executable before it renames the file onto
  that place. `Files.probe` creates and removes one before the
  driver reads an input, so a directory that admits no file fails before
  the kernel runs.
- The driver rejects an output that is an input (`E_OUTPUT`).
  `Files.Identity` holds the canonical path and the device and inode numbers
  of an existing output, and the driver compares each entry of `Inputs`
  with both. Manifest mode compares each file when the loader reads it.
  Flat mode compares the files after it reads them and before it parses
  them.
- `Files.install` runs after the host linker. It validates the path and compares the
  inputs again. It creates a staging file beside the target, which only the
  user can read and write, and copies the executable in blocks, with a
  check for a signal before each block. It gives the staging file the mode
  of the executable, flushes it to disk and closes the writable file handle.
  It repeats the two checks and renames the staging file onto the target.
  Closing the handle before the rename lets another process run the
  executable immediately on Linux.
- For an output that is a symbolic link the target is the file that the
  link names. The link stays, and the driver fails when the link names
  another file after the copy.
- `mkstemps` creates a unique staging file. Lean checks its identity
  and link count before the rename and removes the file on failure.

[The output of `build`](../guide/cli.md#the-output-of-build) gives the rules
that these checks enforce.

Tests:

- `tests/driver_hardening.lean::output_symlink_is_written_through_to_its_target`,
  `staging_names_are_retried_and_output_directory_is_probed_first` and
  `existing_output_is_replaced_with_new_bytes_and_mode`;
- `tests/driver_issues.lean::output_cannot_replace_any_input_or_alias`;
- `tests/packages.lean::all_manifests_and_module_sources_are_protected_from_output`;
- `tests/input_safety.lean::special_outputs_and_their_symlinks_are_preserved`;
- `tests/compiler.lean::failed_compilation_preserves_existing_output` and
  `native_toolchain_failure_preserves_existing_output`.

## Subprocesses and signals

`Process.capture` in `cli/Process.lean` runs the kernel, the toolchain
probes, the linker and the independent audit. The
[proof workers](#proof-workers-and-the-export-audit) use the same interrupt
and process group checks. They have their own time limits and measurements.

`installHandlers` registers handlers for SIGINT, SIGTERM, SIGHUP and SIGQUIT.
Each handler stores only the signal number. Lean checks it between blocks,
during lock acquisition and during each turn of the capture loop.
An interrupted compilation or an interrupted write of the audit configuration
reports `E_INTERRUPTED`. An interrupt while the audit checker runs reports
`E_LEAN_AUDIT`. The CLI returns 128 plus the signal number.

- Each child leads a separate process group. The parent uses nonblocking
  pipes. Each turn bounds both reads and writes. When no byte moves,
  `poll` waits up to 10 ms for a pipe to become ready. When the last
  output pipe closes and no input remains, the parent sets a 1 ms
  timeout for the next exit check. If the child stays alive, later
  waits use the normal interval.
- `Retention.complete` fails at the first byte beyond the limit.
  `Retention.tail` retains the last bytes and counts omitted bytes.
  Standard error retains at most 1 MiB plus the omission count.
- After a signal the loop forwards it to the group. After the leader
  exits, surviving descendants and open pipes have 250 ms to finish.
  If they remain, the driver sends SIGTERM and fails the capture.
  In either case it allows one second before SIGKILL and one more
  second for pipe cleanup.
- `waitid` with `WNOWAIT` keeps the leader's number reserved. The
  driver signals only a group it still owns and skips an exited leader
  with no group members. It sends no signal after the terminal wait.
- A failed macOS group listing reports an I/O error and triggers cleanup.
  Linux may lack a mounted `/proc`. If the leader has exited and all pipes
  have closed, an unavailable listing alone leaves the status and output
  intact. The driver keeps the group number reserved and applies the same
  grace periods and signals in case a silent descendant remains. Without a
  listing, every capture therefore ends about 1.25 seconds after its leader.

A live compiler has no time limit. Only the steps after a signal and after
the exit of the child have one. The verification modes pass a limit for the
short commands that identify the pinned tools and export the standard axioms.
At that limit the driver kills the group of the command.

Tests:

- `tests/process.lean`;
- `tests/driver_issues.lean::interrupted_build_reaps_children_and_removes_temporary_files`,
  `exited_compilers_cannot_leave_pipe_holders_or_silent_descendants` and
  `interrupted_backend_has_no_spawn_failure_or_rebuild_hint`.

## Locks

Native builds use separate private directories. `Files.lock` and
`scripts/proof_worker.py` use `.vastitas/proof-slot.lock` in the account
home directory from the operating system. Changing `HOME` or `TMPDIR`
keeps the same slot. Both open the file relative to the descriptor of
the user-owned `.vastitas` directory with mode 0700. Neither open follows
a symlink. The compiler checks the file owner, permissions, type and
link count, then polls an exclusive `flock`. The proof
worker inherits the descriptor. Closing the parent handle leaves the
slot occupied until all holders close their copies.

There is no second location. When the lock cannot be opened, for example in
a read-only home, both callers start no worker. The message names the path of
the lock and the error of the operating system.

## Proof workers and the export audit

[Public verification modes](../verification.md#public-verification-modes)
describes what `--mode=fast` and `--mode=official` prove. The Lean modules in
`cli/Verification` generate the proof modules, run every worker, check the
pinned tools, and audit and replay the certificate. `cli/Verification.lean`
calls these stages in order and prints the receipt. `cli/Driver.lean` calls it
with the request and the publication that the kernel returned.

- `cli/Verification.lean` writes the publication to a private directory and
  refuses a program outside the certified fragment. It then compiles the files
  again and requires the same request, so the certificate covers the files as
  they are at that moment. It removes the directory before it returns, also
  after an error or a signal.
- `Oracle.lean` finds the proof oracle and the kernel library beside it. The
  library must have the source digest that the compiler requires of its kernel
  executable. Both checks come before the first proof worker. The file also
  checks the digest that the capture worker reports.
- `lean/VastitasOracle/Capture.lean` is the capture worker. It recovers the
  checked model from the publication and traces package manifests and source
  texts. The driver compares the LLVM bytes of the model with those of the
  publication. The module is part of the oracle, and it imports every module
  that a generated proof imports. So `lake -d lean build VastitasOracle.Capture`
  builds all that the modes need.
- `lean/VastitasOracle/SourceIdentity.lean` computes the digest that the
  capture worker embeds. It covers every Lean file of
  `lean-kernel/VastitasKernel` and `lean/VastitasOracle`, and the compiler
  limits. `cli/Identity.lean` computes the same digest. The source archive has no
  directory `lean/`, so `scripts/package_source.py` adds a file with the digest
  to it. A compiler that is built with neither refuses every oracle.

- `Sources.lean` reads the physical files and the package graph from the request
  that the kernel published. It decides which texts the kernel scans and
  enforces their common budget of 24,576 bytes.
- `Models.lean` turns the instruction model of the capture worker into Lean
  terms. An unknown instruction, type or field is an error.
- `Declarations.lean`, `Texts.lean`, `Physical.lean` and `Authority.lean`
  generate the modules of the stage proof: the checked declarations, the source
  texts, the layout of the files and the printed LLVM module.
- `Manifest.lean`, `Scan.lean` and `Program.lean` generate the proof of the public
  source program. They read the traces of the capture worker one line at a
  time. A trace only proposes the steps of a scan. The generator checks the form
  of each step, and the Lean kernel checks the step itself.
- `Modules.lean` copies the traced files to the private directory and writes the
  generated modules there. It joins up to four consecutive modules into one
  file for one Lean process.
- `Worker.lean` runs one proof worker at a time under the
  [lock](#locks). The worker reads `/dev/null`, writes to files in the private
  directory and leads its own session. The driver looks every 20 ms whether
  the worker has ended, a signal has arrived or the time limit has passed. It
  then kills the group of the worker before it reaps the leader. So no member
  of the group remains after success, a signal, the time limit or a memory
  failure. A process that started a session of its own keeps the lock until
  it ends. The record of a worker holds the time and the largest resident
  set that `wait4` reports.
- `Toolchain.lean` finds the pinned toolchain in the elan home. An empty
  `ELAN_HOME` or `HOME` counts as unset. Each tool must be an executable file
  in the toolchain's own directory, and `lean` and `nanoda_bin` must state the
  pinned identities. The export of the three standard axioms must equal
  `config/lean-4.35.0-standard-axioms.ndjson`.
- `Coverage.lean` reads `config/fast-coverage.json`, which names the
  certificate for each kind of LLVM publication. A ledger for another tool,
  policy or set of axioms is an error.
- `Closure.lean` audits an export in blocks of 64 KiB. Every index refers to an
  earlier record, every declaration is safe and occurs once, and only the
  three standard axioms occur. The memory is linear in the records of the
  export. In a sealed certificate the proof of the goal is the only
  declaration after the authority.
- `Certificate.lean` exports the authority and repeats the export with missing
  members of mutual blocks, at most eight times. It then appends the proof to
  the file of the authority. It compares every earlier byte first, and any
  failure restores the file. An export has at most 1 GiB.
- `Replay.lean` seals and audits the certificate and starts the checker of the
  mode. It accepts only the checker's exact success message, with the number
  of declarations that the audit counted for Fast.

`cli/Json.lean` reads the JSON of the ledger and of the exports, and writes the
receipt. It rejects a repeated field at every depth and writes the fields of
an object in the order of their names. `cli/Sha256.lean` computes the digests of the
receipt while the driver seals the file. Both read blocks of a stream or a
range of a buffer, so no stage holds a whole export in memory.

Tests:

- `cli/Tests/Generator.lean`, imported by `cli.Tests`, for the generated modules
  of the [recorded programs](https://github.com/MGYamada/Vastitas/blob/main/tests/fixtures/verification/README.md)
  and for malformed models, requests and traces;
- `cli/Verification/Tests.lean`, imported by `cli.Tests`, for the digest, the
  JSON reader and writer, the ledger, the certified fragment, the groups of
  traced files, the identities and the audit of altered exports;
- `tests/verification.lean`, for the files of the private
  directory, time limits, signals, memory limits, the lock, the oracle and an
  audit with substitute tools;
- `tests/verification_modes.lean`, for both modes with the pinned tools.

## The proof-audit command

`vastitas audit-lean` is a separate command of the same executable, in
`cli/Audit.lean`. It runs the checker `nanoda_bin` of the pinned
Lean toolchain on an export of Lean proofs, under `Process.capture`. It shares
the pins in `cli/Toolchain.lean` with the verification modes. It
reads no `.vast` source and starts no kernel, and its result is no part of
the acceptance of a program. [Appendix A](../guide/cli.md) describes the
command, and
[Independent internal Lean export audit](../verification.md#independent-internal-lean-export-audit)
states what it establishes. `tests/internal_lean_audit.lean` tests it.

## History

- The driver wrote the wire protocols 2 to 9, then protocol 9 alone, until
  the cutover of [#533](https://github.com/MGYamada/Vastitas/issues/533) to
  the single schema epoch 10. The version line listed every protocol that the
  kernel accepted; [#521](https://github.com/MGYamada/Vastitas/issues/521)
  asked for one number, which the driver and the kernel share.
- The build identity of the kernel and the check of the Lean version before
  Lake come from [#550](https://github.com/MGYamada/Vastitas/issues/550).
  [#724](https://github.com/MGYamada/Vastitas/issues/724) added
  `compiler-limits.json` to the digest and the digested files to the inputs
  of the kernel executable.
- The comparison of the runtime inputs comes from
  [#679](https://github.com/MGYamada/Vastitas/issues/679), and the storage
  requirement of a resource entry from
  [#681](https://github.com/MGYamada/Vastitas/issues/681).
- [#519](https://github.com/MGYamada/Vastitas/issues/519) made the driver
  write through an output that is a symbolic link.
  [#522](https://github.com/MGYamada/Vastitas/issues/522) gave the generated
  Lake configurations the escapes of their own syntax.
- [#564](https://github.com/MGYamada/Vastitas/issues/564) covers the private
  build directory, the staging names, the bounds on captured output, the
  lock file and the byte-exact match of module names.
- [#680](https://github.com/MGYamada/Vastitas/issues/680) and
  [#718](https://github.com/MGYamada/Vastitas/issues/718) cover the names of
  control characters in paths, manifests and messages.
- The macro call of the ordinary grammar comes from step 3a of
  [#1323](https://github.com/MGYamada/Vastitas/issues/1323), and its `?`
  from step 3b.
- [#704](https://github.com/MGYamada/Vastitas/issues/704) gave the two
  bounds on resource functions a place at the function.
