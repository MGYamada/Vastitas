# Packages

A **package** is a directory with a manifest, `Vastitas.toml`, a root source
file and the [modules](language/modules.md) under it. In
[manifest mode](language/programs.md#manifest-mode) the compiler checks the
package of one manifest together with every package that it depends on. The
standard library is the package of `stdlib/Vastitas.toml`. Its
[README](https://github.com/MGYamada/Vastitas/blob/main/stdlib/README.md)
lists its packages and modules.

For a [single file](language/programs.md) use `--dep alias=directory` to
make a package available by name. For example, `--dep monad=./monad`
lets a program import `monad::io::println`. Files supplied with `--lib`
share the entry file's namespace. The dependency keeps its own package
identity and visibility rules. In manifest mode, put the alias and
directory in `[dependencies]` instead.

## Manifests

A manifest is a TOML file with these tables and keys:

| Table and key | Value |
| --- | --- |
| `[package]` `name` | The name of the package: ASCII letters, digits, `_` and `-` |
| `[package]` `version` | The version of the package, in Semantic Versioning |
| `[package]` `edition` | The source edition, the string `"2026"` |
| `[package]` `root` | The root source file. A relative path starts at the directory of the manifest |
| `[dependencies]` *alias* `= { path = "…" }` | A dependency under an alias: the directory of its manifest. A relative path starts at the directory of the declaring manifest |
| `[geometry_compat]` | The [geometry compatibility export](#geometry-compatibility-exports), optional |

Rules:

- The manifest file must be named `Vastitas.toml`. Another name is an error
  (`E_INPUT`).
- `name`, `version`, `edition` and `root` are required. A missing key, an unknown key or
  table, and a dependency in another form than `{ path = "…" }` are errors
  (`E_MANIFEST`).
- An empty `name` or a `name` with another character, such as `/` or a space,
  is an error (`E_MANIFEST`), and so is a `version` that is not a Semantic
  Versioning version.
- `edition` must be the string `"2026"` in every package, including dependencies.
  The loader reports another value as `E_MANIFEST`. The Lean checker reads
  `package.edition` from the manifest text supplied for each package, even
  when the program uses none of its exports. It checks the edition, package
  name and version against the corresponding wire record. It also requires
  one nonempty `package.root` string and recognizes only the declared
  top-level and package keys. A table introduced by a dotted key cannot be
  redeclared with a header. An inline table is complete at its closing brace.
  For example, `[dependencies.dep]` may precede the first `[dependencies]`
  header. A second `[dependencies.dep]` is an error even if it adds no keys.
  Flat programs, including `--lib` inputs, use edition 2026 through their
  protected synthetic package. [TOML tables](https://toml.io/en/v1.0.0#table)
- `root` must name a file inside the package directory whose name ends in
  `.vast`. Another file is an error (`E_INPUT`).
- A dependency alias must be an ASCII
  [identifier](language/lexical-structure.md#identifiers) that is not a
  [reserved name](language/lexical-structure.md#reserved-names) and not
  `package`. Another alias, such as a keyword, is an error (`E_MANIFEST`).
- A dependency path must name a directory that holds a `Vastitas.toml`.
  Another path is an error (`E_INPUT`).
- Every module of a package may begin a path with a dependency alias of the
  package. An alias must not collide with a declaration or a `use` of any
  module of its package (`E_DUPLICATE`).

This manifest declares the package `demo`, which depends on the package in
`../arithmetic` under the alias `arithmetic`:

```toml
{{#include ../examples/packages/core/demo/Vastitas.toml}}
```

## The package graph

The manifest that a command names is the **root manifest**, and its package is
the [root package](language/programs.md#manifest-mode). The packages that the
root manifest reaches through its dependencies form the
**package graph** of the program. The identity of a package is its name
together with its version. One manifest that two aliases reach is one package.
Two packages with one name and different versions are different packages.
The location of a package is not part of its identity: a package moved to
another directory gives the same request and the same certificate.

Rules:

- Two manifests with the same name and version in one package graph are an
  error (`E_DUPLICATE`), even when their texts are equal.
- The package graph must not have a cycle. A cycle is an error (`E_CYCLE`).
- The depth of dependencies has a limit, which
  [Appendix D](appendix/limits.md#inputs) gives (`E_LIMIT`). It holds for
  every chain of dependencies, also for a chain that reaches a package
  through another alias after the package has been read.
- Only path dependencies exist. There is no registry, no download from Git, no
  version solving, no choice of several build targets and no compilation
  cache.
- The compiler reads every input and checks every package of the graph on
  every command, including packages and declarations that the program never
  uses.

> **Implementation note.** The frontend loads the manifests and source files
> and sends the package graph to the Lean kernel. The kernel rebuilds the
> graph, assigns every owner and resolves every path itself; the frontend
> supplies no trusted owner or target.
> [Package namespace acceptance](verification.md#package-namespace-acceptance)
> states what is proved about these checks.

## Commands

`vastitas check --manifest-path DIR/Vastitas.toml` checks the program of a
manifest, and `vastitas build --manifest-path DIR/Vastitas.toml -o OUTPUT`
builds it.

Rules:

- `--manifest-path` must name the root manifest. The compiler searches for no
  manifest.
- [The entry point](language/programs.md#the-entry-point) gives the entry
  point of a build. A `main` of a dependency is not the entry point, even
  when a `use` of the root module imports it.

```sh
target/lake/release/vastitas check --manifest-path examples/packages/core/demo/Vastitas.toml
target/lake/release/vastitas build --manifest-path examples/packages/core/demo/Vastitas.toml -o target/demo
./target/demo
```

The executable writes `pipeline::twice(callback, package) = 42` and exits
with status 0.

## Geometry compatibility exports

The optional `[geometry_compat]` table of a manifest maps the
[core syntax](indexed-source.md#core-geometry-syntax), such as
`Point<X, Base(QQ)>` and `origin(X)`, to `indexed` declarations, for a
program in manifest mode.
Its `scheme` and `smooth` subtables map the two settings. Each path of the
table is resolved in the root module of the exporting package, so it may name
a declaration of a dependency.
[Core geometry syntax](indexed-source.md#core-geometry-syntax) gives the
entries of the table and the meaning of the core syntax under an export, and
[Entries of an export](indexed-source.md#entries-of-an-export) shows the
table of the standard library.

Rules:

- A program whose package graph holds no `indexed` declaration, resource
  function, grant, delegation, transfer or export uses the built-in geometric
  core, as in flat mode.
- Every other program must have exactly one export in its package graph to
  use the core syntax. With no export or with several, the core syntax is an
  error (`E_TYPE`). The `unpack` statement with `scheme` and
  `point` is the exception: it needs no export, as
  [Opening](indexed-source.md#opening) says.
- The compiler checks every export, even one that no program uses. An invalid
  export is an error (`E_TYPE`), and a path of the table that names nothing is
  an error (`E_NAME`).
- An error in an export entry points to the start of its TOML value in the
  declaring manifest, including a dependency's manifest. The message names
  the package, the manifest and the entry, such as `scheme.origin`. When both
  settings name the same marker, the diagnostic points to `smooth.marker`.
- Qualified `indexed` syntax needs no export.

> **Implementation note.** The kernel resolves every path of the table and
> checks every export itself. It trusts no owner, capability or validity claim
> from the manifest. The kernel returns the manifest label and role in the
> diagnostic. The driver uses the locations it saved when parsing the manifest.
