import tests.common

/-! End-to-end path packages, logical modules, source protection and native code. -/
namespace Vastitas.Test.Packages

open Lean (Json toJson)
open System (FilePath)

def GEOMETRIC_OPERATIONS : Array String :=
  #["Affine", "Base", "origin", "id", "compose", "apply", "dim"]

/-- Every package of these tests is named `same-name`, so each directory has a
version of its own: two manifests with one name and version are one
package identity, `E_DUPLICATE` (#1046). -/
def version (path : String) : IO String := do
  match path with
    | "app" => return "0.1.0"
    | "lib" => return "0.2.0"
    | "dep" => return "0.3.0"
    | "leaf" => return "0.4.0"
    | "left" => return "0.5.0"
    | "right" => return "0.6.0"
    -- The chains `p1`, `p2`, … of the nesting test.
    | _ => return s!"1.{← ((path.after? "p").bind (·.toNat?)).must}.0"

def package (s : Scratch) (path : String) (source : String) (deps : String) : IO Unit := do
  let version ← version path
  discard <| s.write s!"{path}/Vastitas.toml"
      s!"[package]\nedition = \"2026\"\nname = 'same-name'\nversion = '{version}'\nroot = 'src/main.vast'\n[dependencies]\n{deps}\n"
  discard <| s.write s!"{path}/src/main.vast" source

def check (s : Scratch) : IO Output := do
  s.checkManifest "app/Vastitas.toml"

def rejects (s : Scratch) (code : String) : IO String := do
  let output ← check s
  expect! !output.success, "accepted invalid package"
  expectCode output code

def native (s : Scratch) (expected : Run) : IO Unit := do
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == expected

@[test] def edition_is_explicit_and_exact_in_root_and_dependency_manifests : IO Unit := do
  let s ← Scratch.empty "package edition"
  package s "lib" "pub fn value() -> Int { 42 }" ""
  package s "app" "fn main() -> Int { dep::value() }" "dep = { path = '../lib' }"
  success (← check s)
  for package in #["app", "lib"] do
    let path := s!"{package}/Vastitas.toml"
    let original ← read (s.path / path)
    for (replacement, expected) in #[
      ("", "missing field `edition`"),
      ("edition = '2025'\n", "package edition must be \"2026\""),
      ("edition = '2027'\n", "package edition must be \"2026\""),
      ("edition = '2026 '\n", "package edition must be \"2026\""),
      ("edition = 2026\n", "expected a string"),
      ("edition = true\n", "expected a string")] do
      discard <| s.write path (original.replace "edition = \"2026\"\n" replacement)
      for mode in #["check", "build"] do
        let mut command ← s.command mode "app/Vastitas.toml"
        if mode == "build" then
          command := command.args #["-o", "program"]
        -- Admission must fail before any kernel or native build runs.
        let output ← command.env "VASTITAS_KERNEL" (s.path / "absent kernel") |>.output
        let message ← expectCode output "E_MANIFEST"
        expect! message.contains path, message
        expect! message.contains expected, message
        expect! !(← (s.path / "program").pathExists)
    discard <| s.write path original

@[test] def package_modules_report_the_edition_2026_migration_for_retired_functions : IO Unit := do
  let s ← Scratch.empty "retired package functions"
  package s "app" "mod old_api; fn main() -> Int { 42 }" ""
  let path := "app/src/old_api.vast"
  discard <| s.write path "pub fn value() -> Int { 42 }"
  success (← check s)
  for declaration in #[
    "pub generic f(x) { domain (Int); }",
    "pub method f(x: Int) -> Int { x }",
    "pub abstract method f(x: Int) -> Int { domain (Int); }"] do
    discard <| s.write path declaration
    let output ← (← s.command "check" "app/Vastitas.toml").env "VASTITAS_KERNEL"
            (s.path / "absent kernel")
        |>.output
    let message ← expectCode output "E_PARSE"
    expect! message.contains path, message
    expect! message.contains "edition 2026 uses `fn`", message

@[test] def path_aliases_reexports_and_higher_order_dispatch_execute : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "lib"
      "mod inner { pub fn add(x, y) domain((Int, Int)); fn add(x: Int, y: Int) -> Int { x + y } pub fn next(x: Int) -> Int { self::add(x, 1) } } pub use inner::next; pub fn invoke(f: Fn<Int, Int>, x: Int) -> Int { f(x) }"
      ""
  package s "app"
      "use math::next as increment; fn main() -> Int { let package = 40; let f: Fn<Int, Int> = if true { increment } else { alias::next }; math::invoke(f, f(package)) }"
      "math = { path = '../lib' }\nalias = { path = '../lib/.' }"
  native s (exits 42)

/-- The names of the IO modules and types of `monad` and `std` stay available
to a program that uses neither library (#1281). -/
@[test] def library_module_names_are_ordinary_in_other_packages : IO Unit := do
  let twice := "pub fn twice(f: Fn<Int, Int>, x: Int) -> Int {
    let mut y = x; let mut i = 0; while i < 2 { y = f(y); i = i + 1; } y }"
  let step := "fn step(x: Int) -> Int { x + 1 }"
  for name in #["io", "utf8", "error", "fs"] do
    let s ← Scratch.empty "ordinary module names"
    package s "app" s!"mod {name}; use self::{name}::twice; {step} fn main() -> Int \{ twice(step, 40) }" ""
    discard <| s.write s!"app/src/{name}.vast" twice
    if name == "fs" then native s (exits 42) else success (← check s)
    -- `first` names the module before the loader reaches its declaration.
    package s "app" "mod first; mod net; fn main() -> Int { first::run() }" ""
    discard <| s.write "app/src/first.vast"
        s!"use package::net::{name}::twice; {step} pub fn run() -> Int \{ twice(step, 40) }"
    discard <| s.write "app/src/net.vast" s!"pub mod {name};"
    discard <| s.write s!"app/src/net/{name}.vast" twice
    success (← check s)
    package s "lib" s!"pub mod {name} \{ {twice} }" ""
    package s "app" s!"use lib::{name}::twice; {step} fn main() -> Int \{ twice(step, 40) }"
        "lib = { path = '../lib' }"
    success (← check s)

@[test] def library_type_names_are_ordinary_for_declared_carriers : IO Unit := do
  for name in #["File", "Path", "ErrorKind", "SeekFrom"] do
    let s ← Scratch.empty "ordinary type names"
    let carrier := s!"pub indexed finite {name} \{ a; b; }"
    let use := s!"fn same(x: {name}<>) -> {name}<> \{ x }
fn main() -> Int \{ if same({name}::a) == {name}::a \{ 42 } else \{ 1 } }"
    package s "app" s!"mod board; use self::board::{name}; {use}" ""
    discard <| s.write "app/src/board.vast" carrier
    if name == "File" then native s (exits 42) else success (← check s)
    package s "app" s!"{use} {carrier}" ""
    success (← check s)
    package s "lib" carrier ""
    package s "app" s!"use lib::{name}; {use}" "lib = { path = '../lib' }"
    success (← check s)

@[test] def distinct_versions_never_merge_owners : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "left" "pub fn value() -> Int { 10 }" ""
  package s "right" "pub fn value() -> Int { 32 }" ""
  package s "app" "fn main() -> Int { left::value() + right::value() }"
      "left = { path = '../left' }\nright = { path = '../right' }"
  native s (exits 42)
  discard <| s.write "app/src/main.vast"
      "fn main() -> Int { let f = if true { left::value } else { right::value }; f() }"
  discard <| rejects s "E_STATIC_CALL"
  let manifest := (← read (s.path / "right/Vastitas.toml")).replace "0.6.0" "1.0.0-beta.2+test"
  discard <| s.write "right/Vastitas.toml" manifest
  discard <| rejects s "E_STATIC_CALL"

/-- A package's identity is its name and version, not its location (#1046).
Two manifests of one name and version are an error, even with equal
texts. One manifest that two aliases reach is one package. -/
@[test] def one_name_and_version_is_one_package : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "left" "pub fn value() -> Int { 21 }" ""
  package s "app" "fn main() -> Int { one::value() + two::value() }"
      "one = { path = '../left' }\ntwo = { path = '../left' }"
  native s (exits 42)
  let manifest ← read (s.path / "left/Vastitas.toml")
  discard <| s.write "copy/Vastitas.toml" manifest
  discard <| s.write "copy/src/main.vast" "pub fn value() -> Int { 21 }"
  package s "app" "fn main() -> Int { one::value() + two::value() }"
      "one = { path = '../left' }\ntwo = { path = '../copy' }"
  let error ← rejects s "E_DUPLICATE"
  expect! error.contains "package same-name 0.5.0 is also loaded from", error
  -- A name holds only ASCII letters, digits, '_' and '-'.
  for name in #["a/b", "a b", "a@b", "é"] do
    discard <| s.write "left/Vastitas.toml"
        (manifest.replace "name = 'same-name'" s!"name = '{name}'")
    let error ← rejects s "E_MANIFEST"
    expect! error.contains "ASCII letters, digits", s!"{name}: {error}"

@[test] def inline_and_external_layouts_and_declaration_order_are_equivalent : IO Unit := do
  let s ← Scratch.empty "packages"
  let source := "use math::value as answer; fn main() -> Int { answer() } "
  package s "app" s!"{source} mod math \{ pub fn value() -> Int \{ 42 } }" ""
  native s (exits 42)
  discard <| s.write "app/src/main.vast" s!"mod math; {source}"
  discard <| s.write "app/src/math.vast" "pub fn value() -> Int { deep::answer() } mod deep;"
  discard <| s.write "app/src/math/deep.vast" "pub fn answer() -> Int { 42 }"
  native s (exits 42)
  IO.FS.createDirAll (s.path / "app/src/math")
  IO.FS.rename (s.path / "app/src/math.vast") (s.path / "app/src/math/mod.vast")
  native s (exits 42)
  discard <| s.write "app/src/math.vast" "pub fn value() -> Int { 0 }"
  discard <| rejects s "E_INPUT"

@[test] def a_regular_file_beside_a_flat_module_is_no_nested_candidate : IO Unit := do
  -- A regular file `math` rules out `math/mod.vast` and leaves `math.vast`
  -- the only candidate of `mod math;` (#795).
  let s ← Scratch.empty "packages"
  package s "app" "mod math; fn main() -> Int { math::answer() }" ""
  discard <| s.write "app/src/math.vast" "pub fn answer() -> Int { 42 }"
  discard <| s.write "app/src/math" "an unrelated file"
  native s (exits 42)
  -- Without the flat file the module is missing, not uninspectable.
  IO.FS.removeFile (s.path / "app/src/math.vast")
  let message ← rejects s "E_INPUT"
  expect! message.contains "module requires", message

@[test] def a_directory_is_no_module_file_candidate : IO Unit := do
  -- A directory `math.vast` is no source file and leaves `math/mod.vast`
  -- the only candidate of `mod math;`, and a directory `math/mod.vast`
  -- leaves `math.vast` the only candidate (#830).
  let s ← Scratch.empty "packages"
  package s "app" "mod math; fn main() -> Int { math::answer() }" ""
  discard <| s.write "app/src/math/mod.vast" "pub fn answer() -> Int { 42 }"
  success (← check s)
  IO.FS.createDirAll (s.path / "app/src/math.vast")
  success (← check s)
  IO.FS.removeDir (s.path / "app/src/math.vast")
  IO.FS.removeFile (s.path / "app/src/math/mod.vast")
  IO.FS.createDirAll (s.path / "app/src/math/mod.vast")
  discard <| s.write "app/src/math.vast" "pub fn answer() -> Int { 42 }"
  success (← check s)
  -- Two regular files stay ambiguous.
  IO.FS.removeDir (s.path / "app/src/math/mod.vast")
  discard <| s.write "app/src/math/mod.vast" "pub fn answer() -> Int { 42 }"
  let message ← rejects s "E_INPUT"
  expect! message.contains "ambiguous module", message
  -- Two directories leave no candidate.
  IO.FS.removeFile (s.path / "app/src/math.vast")
  IO.FS.removeFile (s.path / "app/src/math/mod.vast")
  IO.FS.createDirAll (s.path / "app/src/math.vast")
  IO.FS.createDirAll (s.path / "app/src/math/mod.vast")
  let message ← rejects s "E_INPUT"
  expect! message.contains "module requires", message

@[test] def package_nesting_holds_on_every_dependency_path : IO Unit := do
  -- `app → p1 → … → p{length - 1}` with a second edge from `app` to the
  -- last package. A package that one alias loads early still counts with its
  -- depth on the longer chain that reaches it through another alias (#828).
  let chain := fun (length : Nat) (directFirst : Bool) => do
    let s ← Scratch.empty "packages"
    let last := length - 1
    let (direct, first) := if directFirst then ("a", "b") else ("z", "a")
    package s "app" "fn main() -> Int { 0 }"
        s!"{direct} = \{ path = '../p{last}' }\n{first} = \{ path = '../p1' }"
    for index in [1:last] do
      package s s!"p{index}" "pub fn value() -> Int { 0 }" s!"next = \{ path = '../p{index + 1}' }"
    package s s!"p{last}" "pub fn value() -> Int { 0 }" ""
    return s
  for directFirst in #[true, false] do
    success (← check (← chain 64 directFirst))
    let message ← rejects (← chain 65 directFirst) "E_LIMIT"
    expect! message.contains "package dependency nesting exceeds 64", message

@[test] def private_paths_reexports_parent_lookup_and_shadowing_are_checked : IO Unit := do
  let s ← Scratch.empty "packages"
  for (source, code) in #[
    ("mod a { fn hidden() -> Int { 1 } } fn main() -> Int { a::hidden() }", "E_VISIBILITY"),
    ("mod a { fn hidden() -> Int { 1 } pub use hidden as exposed; }", "E_VISIBILITY"),
    ("fn value() -> Int { 1 } mod child { fn f() -> Int { value() } }", "E_NAME"),
    ("use a as b; use b as a;", "E_CYCLE"),
    ("fn f() -> Int { 0 } use f as f;", "E_DUPLICATE"),
    ("mod a {} mod a {}", "E_DUPLICATE"),
    ("fn f() -> Int { 0 } fn main() -> Int { let f = 1; f }", "E_SHADOW"),
    ("fn main() -> Int { let x = 1; let x = 2; x }", "E_DUPLICATE"),
    ("mod a {} fn main() -> Int { a }", "E_NAME"),
    ("fn main() -> Int { use package::f; 0 }", "E_PARSE"),
    ("mod a { fn hidden() -> Int { 1 } } mod b { fn f() -> Int { package::a::hidden() } }",
     "E_VISIBILITY")] do
    package s "app" source ""
    discard <| rejects s code
  package s "app"
      "fn value() -> Int { 42 } mod child { pub mod nested { pub fn call() -> Int { super::super::value() } } } fn main() -> Int { child::nested::call() }"
      ""
  native s (exits 42)

/-- `package` is no name of a module either. The diagnostic is at the name; the
kernel had only the span of the module, its `mod` item. -/
@[test] def a_module_cannot_be_named_package : IO Unit := do
  let s ← Scratch.empty "packages"
  for (source, place) in #[
    ("fn main() -> Int { 42 }\nmod package { }", "2:5"),
    ("fn main() -> Int { 42 }\nmod package;", "2:5"),
    ("fn main() -> Int { 42 }\npub mod package { }", "2:9")] do
    package s "app" source ""
    let error ← rejects s "E_RESERVED"
    let reported :=
        s!"app/src/main.vast:{place}: E_RESERVED: `package` is reserved as a path prefix and cannot be the name of a module\n"
    expect! error.endsWith reported, s!"{source}: {error}"
    expect! error.textLines.size == 1, s!"{source}: {error}"

/-- `package` is reserved as a name that `use` binds, so `use package;` is the
reserved name (`E_RESERVED`) at that name and not a cycle of imports. As a
path of one segment `package` is an ordinary name: `use package as root;`
names nothing (`E_NAME`), or the declaration `package` of the module. -/
@[test] def a_use_cannot_bind_the_name_package : IO Unit := do
  let s ← Scratch.empty "packages"
  for (source, place) in #[
    ("fn main() -> Int { 42 }\nuse package;", "2:5"),
    ("mod a { use package; }", "1:13"),
    ("fn f() -> Int { 1 }\nuse self::f as package;", "2:16"),
    ("mod a { pub fn package() -> Int { 1 } }\npub use a::package;", "2:12"),
    ("fn f() -> Int { 1 }\nuse self::missing as package;", "2:22")] do
    package s "app" source ""
    let error ← rejects s "E_RESERVED"
    let reported :=
        s!"app/src/main.vast:{place}: E_RESERVED: `package` is reserved as a path prefix and cannot be a name that `use` binds\n"
    expect! error.endsWith reported, s!"{source}: {error}"
    expect! error.textLines.size == 1, s!"{source}: {error}"
  package s "app" "use package as root;" ""
  let error ← rejects s "E_NAME"
  expect! error.endsWith "app/src/main.vast:1:1: E_NAME: undefined name 'package' in this module\n",
    error
  -- A function may be named `package`, and a path of one segment names it.
  package s "app" "fn package() -> Int { 42 }\nuse package as root;\nfn main() -> Int { root() }" ""
  native s (exits 42)
  -- The kernel keeps its own check of the name for a request that the
  -- frontend did not write.
  package s "app" "fn f() -> Int { 1 }\nuse self::f as other;\nfn main() -> Int { other() }" ""
  let raw ← Place.of (← capturedWire
      ((← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"]) currentProtocol)
  let import' := "/packages/0/modules/0/imports/0"
  expect! (← (← raw.get).pointer import')["alias"] == "other"
  (← raw.pointer import')["alias"].set "package"
  assertWireRejected (← kernel (← raw.get) "check") "E_RESERVED"
  -- `use package;` itself: the kernel prices the import before it checks
  -- the name, and rejects the request either way.
  (← raw.pointer import')["path"].set (json% ["package"])
  expect! (← kernel (← raw.get) "check")["ok"] == false

@[test] def complex_has_distinct_module_and_call_uses : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "app" "mod complex { pub fn answer() -> Int { 42 } }
fn main() -> Int {
    let z: F64<CC> = complex(1.0, -2.0);
    let y = imag_part(z);
    complex::answer()
}" ""
  success (← check s)
  for source in #["fn complex() -> Int { 0 }",
      "mod units { pub mod complex {} } use self::units::complex;",
      "fn f() -> Int { let floor_int = 1; floor_int }"] do
    package s "app" (source ++ "\nfn main() -> Int { 0 }") ""
    discard (rejects s "E_RESERVED")

/-- A module may take the name of one of the seven geometric operations, as
`mod dim;`. Paths through it resolve, and the bare name in a call stays
the operation, even in the module that declares the module. -/
@[test] def a_module_may_take_the_name_of_a_geometric_operation : IO Unit := do
  let s ← Scratch.empty "packages"
  for name in GEOMETRIC_OPERATIONS do
    package s "app"
        s!"mod {name} \{ pub fn value() -> Int \{ 42 } }\nfn main() -> Int \{ {name}::value() }" ""
    success (← check s)
  -- All seven modules next to calls of all seven operations.
  package s "app" "mod Affine { pub fn size() -> Nat { 2 } }
mod Base {}
mod origin {}
mod id {}
mod compose {}
mod apply {}
mod dim { pub fn extra() -> Int { 40 } }
fn main() -> Int {
    let X = Affine(QQ, Affine::size());
    let p: Point<X, Base(QQ)> = origin(X);
    let f = compose(id(X), id(X));
    let q: Point<X, Base(QQ)> = apply(f, p);
    dim::extra() + int(dim(X))
}"
      ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  -- Paths through `self`, `super`, `package` and a dependency, a `use` of
  -- an item of the module, and a `use` of the module under another name.
  package s "lib" "pub mod dim;\npub fn helper() -> Int { dim::length() }" ""
  discard <| s.write "lib/src/dim.vast" "pub fn length() -> Int { 10 }"
  package s "app" "mod dim { pub fn width() -> Int { 1 } }
mod child { pub fn twice() -> Int { super::dim::width() + package::dim::width() } }
use dep::dim::length;
use dep::dim as measure;
fn main() -> Int {
    let X = Affine(QQ, 9);
    length() + measure::length() + dep::dim::length() + child::twice()
        + self::dim::width() + int(dim(X))
}"
      "dep = { path = '../lib' }"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42

/-- The seven names stay reserved for every other declaration and binding:
functions, `let`, parameters, the name that a `use` binds and dependency
aliases. Other reserved names are no names of modules either. -/
@[test] def geometric_operation_names_stay_reserved_outside_modules : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "lib" "pub mod dim { pub fn length() -> Int { 42 } }" ""
  let dep := "dep = { path = '../lib' }"
  for (source, place, message) in #[
    ("mod dim {\n    pub fn dim() -> Int { 2 }\n}",
     "2:12",
     "`dim` is reserved for builtin geometry operations"),
    ("fn main() -> Int {\n    let origin = 1;\n    origin\n}",
     "2:9",
     "`origin` is reserved for builtin geometry operations"),
    ("fn f(apply: Int) -> Int { apply }",
     "1:6",
     "`apply` is reserved for builtin geometry operations"),
    ("use dep::dim::length as id;", "1:25", "`id` is reserved for builtin geometry operations"),
    ("use dep::dim::length as dim;", "1:25", "`dim` is reserved for builtin geometry operations"),
    ("mod int {}", "1:5", "`int` is reserved for builtin Nat-to-Int conversion"),
    ("mod Nat {}", "1:5", "`Nat` is reserved and cannot be used as a declaration or binding name"),
    ("mod CInfReal {}", "1:5", "`CInfReal` is reserved and cannot be used as a declaration or binding name")] do
    package s "app" source dep
    let error ← rejects s "E_RESERVED"
    expect! error.contains s!"app/src/main.vast:{place}: E_RESERVED: {message}",
      s!"{source}: {error}"
    expect! error.textLines.size == 1, s!"{source}: {error}"
  -- A `use` of the module itself binds the reserved name. The path may name
  -- a module or an `indexed` declaration, so the parser cannot decide. Once
  -- the packages are loaded, the frontend follows the path through modules,
  -- dependency aliases and imports and reports a module at the name
  -- (#759), also in a program with `indexed` declarations.
  let reserved :=
      "E_RESERVED: `dim` is reserved for builtin geometry operations; choose another declaration or binding name"
  for lib in #[
    "pub mod dim { pub fn length() -> Int { 42 } }",
    "pub indexed marker M;\npub mod dim { pub fn length() -> Int { 42 } }"] do
    package s "lib" lib ""
    for (source, place) in #[
      ("use dep::dim;\nfn main() -> Int { dim::length() }", "1:10"),
      ("mod units { pub mod dim {} }\nuse self::units::dim;\nfn main() -> Int { 0 }", "2:18"),
      ("mod units { pub mod dim {} }\nmod child { use super::units::dim; }\nfn main() -> Int { 0 }",
       "2:31"),
      ("mod units { pub mod dim {} }\nmod child { use package::units::dim; }\nfn main() -> Int { 0 }",
       "2:33"),
      -- Through the import of a dependency, and through a re-export.
      ("use dep as library;\nuse library::dim;\nfn main() -> Int { 0 }", "2:14"),
      ("mod units { pub use dep as library; }\nmod child { use super::units::library::dim; }\nfn main() -> Int { 0 }",
       "2:40")
    ] do
      package s "app" source dep
      let error ← rejects s "E_RESERVED"
      expect! error.contains s!"app/src/main.vast:{place}: {reserved}", s!"{lib}\n{source}: {error}"
      expect! error.textLines.size == 1, s!"{source}: {error}"
  -- A `use` without `as` of an `indexed` declaration binds its name.
  package s "lib" "pub indexed marker origin;\npub mod dim { pub fn length() -> Int { 42 } }" ""
  package s "app" "use dep::origin;\nuse dep::dim::length;\nfn main() -> Int { length() }" dep
  success (← check s)
  for alias in GEOMETRIC_OPERATIONS do
    package s "lib" "pub fn value() -> Int { 1 }" ""
    package s "app" "fn main() -> Int { 0 }" s!"{alias} = \{ path = '../lib' }"
    let error ← rejects s "E_MANIFEST"
    expect! error.contains s!"dependency alias '{alias}' is reserved", error

/-- #778: `dimension` is no operation and no reserved name. A function, a
module, a dependency alias and the name that a `use` binds, with or
without `as`, may all be `dimension`, and calls of such a function reach
it. A call `dimension(…)` that names nothing is `E_NAME` with a note
that points to `dim` and to `nature::dimension`. -/
@[test] def dimension_is_an_ordinary_name : IO Unit := do
  let s ← Scratch.empty "packages"
  -- A dependency alias, and a module of the dependency. A dependency alias
  -- is a name of every module of its package, so the package declares no
  -- other `dimension`.
  package s "lib" "pub mod dimension { pub fn length() -> Int { 10 } }" ""
  package s "app" "fn main() -> Int {
    let X = Affine(QQ, 3);
    dimension::dimension::length() + int(dim(X)) + 29
}"
      "dimension = { path = '../lib' }"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  -- Modules, and a `use … as` that binds a function.
  package s "app" "mod units {
    pub mod dimension { pub fn width() -> Int { 1 } }
    pub fn size() -> Int { 2 }
}
mod child {
    use super::units::size as dimension;
    pub fn two() -> Int { dimension() }
}
use units::dimension::width;
fn main() -> Int {
    let X = Affine(QQ, 3);
    child::two() + width() + units::dimension::width() + int(dim(X)) + 35
}"
      ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  -- A plain `use` of a module named `dimension`.
  package s "app" "mod units { pub mod dimension { pub fn value() -> Int { 40 } } }
use units::dimension;
fn twice(n: Int) -> Int { n + n }
fn main() -> Int { dimension::value() + twice(1) }" ""
  native s (exits 42)
  -- A function named `dimension`, and its call.
  package s "app" "fn dimension(n: Int) -> Int { n + 1 }\nfn main() -> Int { dimension(41) }" ""
  native s (exits 42)
  -- An unresolved call explains `dim` and `nature::dimension`, at the root
  -- and in a child module.
  for source in #[
    "fn main() -> Int {\n    let X = Affine(QQ, 3);\n    int(dimension(X))\n}",
    "mod units { pub fn f() -> Int { let X = Affine(QQ, 3); int(dimension(X)) } }\nfn main() -> Int { units::f() }"] do
    package s "app" source ""
    let error ← rejects s "E_NAME"
    expect! error.contains
          "note: the dimension of a vector or affine space is `dim(…)`, and physical dimensions are `nature::dimension`",
      s!"{source}: {error}"

/-- A long chain must reach the same reserved module and report the original
use site without consuming the process stack (#759). -/
@[test] def a_long_chain_of_imports_preserves_the_reserved_module_diagnostic : IO Unit := do
  let s ← Scratch.empty "packages"
  let CHAIN := 20000
  let mut source := "mod units { pub mod dim {} }\n"
  source := source ++ s!"use self::units as a{CHAIN};\n"
  for i in (Array.range CHAIN).reverse do
    source := source ++ s!"use a{i + 1} as a{i};\n"
  source := source ++ "use a0::dim;\nfn main() -> Int { 0 }\n"
  package s "app" source ""
  let error ← rejects s "E_RESERVED"
  let place := s!"main.vast:{CHAIN + 3}:9: E_RESERVED"
  expect! error.contains place, error

/-- The kernel decides module names independently of the frontend: it
accepts a module named after a geometric operation and rejects the other
reserved names of modules, a function of such a name and a `use` that binds
one, to a module or with `as` to an `indexed` declaration, in a request
that the frontend did not write. `dimension` is an ordinary name there
too (#778). -/
@[test] def the_kernel_checks_geometric_module_names_independently : IO Unit := do
  let s ← Scratch.empty "packages"
  let source :=
      "mod dim { pub fn value() -> Int { 42 } }\nmod units { pub mod length { pub fn value() -> Int { 1 } } }\nuse units::length as metres;\nfn main() -> Int { dim::value() + metres::value() - 1 }"
  package s "app" source ""
  let capture := fun (text : String) => do
    discard <| s.write "app/src/main.vast" text
    s.captured "app/Vastitas.toml" currentProtocol
  let raw ← capture source
  expect! (← kernel raw "check")["ok"] == true, s!"{raw.compress}"
  let modules ← raw["packages"][0]["modules"].items
  let at' := fun (path : Json) => do
    (modules.findIdx? (fun (module : Json) => module["path"] == path)).must
  let dim ← at' (json% ["dim"])
  let root ← at' (json% [])
  -- Other reserved names of modules, and `dimension`, which is ordinary.
  for name in #["int", "Nat", "CInfReal", "self"] do
    let forged ← Place.of raw
    forged["packages"][0]["modules"][dim]["path"].set (json% [$(name)])
    assertWireRejected (← kernel (← forged.get) "check") "E_RESERVED"
  let renamedModule := fun (name : String) =>
    (source.replace "mod dim {" s!"mod {name} \{").replace "dim::value" s!"{name}::value"
  let dimension ← capture (renamedModule "dimension")
  expect! (← kernel dimension "check")["ok"] == true
  -- A function of a geometric operation's name; `dimension` is ordinary.
  let forged ← Place.of raw
  forged["packages"][0]["modules"][dim]["functions"][0]["name"].set "dim"
  assertWireRejected (← kernel (← forged.get) "check") "E_RESERVED"
  let dimension ← capture
      ((source.replace "fn value() -> Int { 42 }" "fn dimension() -> Int { 42 }").replace
          "dim::value" "dim::dimension")
  expect! (← kernel dimension "check")["ok"] == true
  -- Move the module out of the way before exercising import alias names.
  let spareSource := renamedModule "spare"
  let spare ← capture spareSource
  expect! (← kernel spare "check")["ok"] == true
  for alias in #["origin", "dim"] do
    let forged ← Place.of spare
    let import' := forged["packages"][0]["modules"][root]["imports"][0]
    expect! (← import'["alias"].get) == Json.str "metres"
    import'["alias"].set alias
    let text := (← forged.get).compress.replace "metres::value" s!"{alias}::value"
    let forged ← parseJson text
    assertWireRejected (← kernel forged "check") "E_RESERVED"
  let ordinary ← capture (spareSource.replace "metres" "dimension")
  expect! (← kernel ordinary "check")["ok"] == true
  -- #759: a `use … as` that binds a reserved spelling to an `indexed`
  -- declaration. Only a `use` without `as`, whose alias is the last segment
  -- of its path, binds such a name; the request has no other error.
  package s "lib" "pub indexed marker dim;" ""
  package s "app" "use dep::dim as measure;\nfn main() -> Int { 42 }" "dep = { path = '../lib' }"
  let raw ← capturedWire ((← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"])
      currentProtocol
  expect! (← kernel raw "check")["ok"] == true, s!"{raw.compress}"
  let app ← ((← raw["packages"].items).findIdx?
      (fun (package : Json) => package["source"] == raw["root"])).must
  let root ← ((← raw["packages"][app]["modules"].items).findIdx?
      (fun (module : Json) => module["path"] == json% [])).must
  for alias in #["origin", "compose", "id", "Base", "Point", "CInfReal"] do
    let forged ← Place.of raw
    let import' := forged["packages"][app]["modules"][root]["imports"][0]
    expect! (← import'["alias"].get) == Json.str "measure"
    import'["alias"].set alias
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← forged.get) mode) "E_RESERVED"
  for declaration in #["use dep::dim;", "use dep::dim as dimension;"] do
    let valid ← capture s!"{declaration}\nfn main() -> Int \{ 42 }"
    for mode in #["check", "check-entry"] do
      expect! (← kernel valid mode)["ok"] == true, declaration

/-- #778 on forged wire: the kernel resolves the operation by the spelling
`dim` alone. A call of `dimension` that names nothing is `E_NAME` with the
note; a function named `dimension` is accepted and its calls reach it; a
function named `dim` is reserved. The wire spells the capability and the
primitive op `dim`, and the spelling `dimension` of either is
`E_PROTOCOL`. One program calls a declared primitive; the other, with the
standard library, calls the operation through its `geometry_compat`
export. -/
@[test] def the_kernel_resolves_dim_and_dimension_by_spelling : IO Unit := do
  let s ← Scratch.empty "packages"
  let geometry := "pub indexed marker QQ;
pub indexed implementation Grid(QQ, affine_descriptor) capabilities(origin, dim);
pub indexed classification Scheme { parents(); domain(Grid); };
pub indexed primitive affine = descriptor(Grid);
pub indexed primitive size = dim((Scheme, QQ));
"
  package s "app"
      s!"{geometry}fn helper(n: Int) -> Int \{ n }\nfn main() -> Int \{ let X = affine(2); helper(int(size(X))) }"
      ""
  let declared ← capturedWire ((← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"])
      currentProtocol
  let text := declared.compress
  expect! text.contains r#""capabilities":["origin","dim"]"#, text
  expect! text.contains r#""op":"dim""#, text
  for (from', to, message) in #[
    (r#""capabilities":["origin","dim"]"#,
     r#""capabilities":["origin","dimension"]"#,
     "unsupported implementation capability"),
    (r#""op":"dim""#, r#""op":"dimension""#, "unknown indexed primitive contract")] do
    let spelled ← parseJson (text.replace from' to)
    let response ← kernel spelled "check"
    assertWireRejected response "E_PROTOCOL"
    expect! response["diagnostics"][0]["message"] == message, s!"{response.compress}"
  s.copyStdlib stdlibPackages #[]
  package s "app"
      "use std::algebra::field::QQ;\nfn helper(n: Int) -> Int { n }\nfn main() -> Int { let X = Affine(QQ, 2); helper(int(dim(X))) }"
      "std = { path = '../stdlib' }"
  let exported ← capturedWire ((← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"])
      currentProtocol
  for (label, raw, call) in #[
    ("declared", declared, r#""callee":"size""#),
    ("exported", exported, r#""callee":"dim""#)] do
    expect! (← kernel raw "check")["ok"] == true, s!"{raw.compress}"
    expect! raw.compress.contains call, s!"{raw.compress}"
    -- A renamed declaration carries its spelling and new byte spans in both files and wire.
    let source := (← raw["root_source"]["text"].text).replace "helper" "dimension"
    let dependencies := if label == "exported" then "std = { path = '../stdlib' }" else ""
    package s "app" source dependencies
    let renamed ← s.captured "app/Vastitas.toml" currentProtocol
    let response ← kernel renamed "check"
    expect! response["ok"] == true, s!"{label}: {response.compress}"
    -- `helper` renamed `dim`.
    let reserved ← parseJson (raw.compress.replace "\"helper\"" "\"dim\"")
    assertWireRejected (← kernel reserved "check") "E_RESERVED"
    -- The call renamed `dimension`, which names nothing.
    let unresolved ← parseJson (raw.compress.replace call r#""callee":"dimension""#)
    let response ← kernel unresolved "check"
    assertWireRejected response "E_NAME"
    expect! (← (← response["diagnostics"][0]["notes"].items).anyM
          (fun note => do return (← note["message"].text).contains "`dim(…)`")),
      s!"{label}: {response.compress}"

@[test] def only_exact_generic_owner_can_add_methods : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "lib" "pub fn g() domain(()); fn g() -> Int { 42 }" ""
  for (source, code) in #[
    ("fn dep::g() -> Int { 1 }", "E_OWNER"),
    ("use dep::g as borrowed; fn borrowed() -> Int { 1 }", "E_OWNER"),
    ("fn g() domain(()); mod child { fn super::g() -> Int { 1 } }", "E_OWNER"),
    ("fn f() -> Int { 0 } fn f() -> Int { 1 }", "E_DUPLICATE")] do
    package s "app" source "dep = { path = '../lib' }"
    discard <| rejects s code
  package s "app"
      "pub fn g() domain(()); use g as alias; fn alias() -> Int { 21 } fn main() -> Int { g() + g() }"
      ""
  native s (exits 42)

@[test] def unused_inputs_captures_and_recursion_are_not_hidden : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "lib" "fn unused() -> Int { true }" ""
  package s "app" "fn main() -> Int { 0 }" "dep = { path = '../lib' }"
  let error ← rejects s "E_TYPE"
  expect! error.contains "lib/src/main.vast:1:", error
  for (source, code) in #[
    ("fn main() -> Int { let x = 1; let f = fn() -> Int { x }; f() }", "E_CAPTURE"),
    ("mod a { pub fn f() -> Int { super::main() } } fn main() -> Int { a::f() }", "E_RECURSION"),
    ("fn g(x) domain((Int)); fn g(x: Any) -> Int { x + true } fn g(x: Int) -> Int { x }", "E_TYPE"),
    ("fn main() -> Int { let f: Fn<Scheme, Int> = fn(x: Scheme) -> Int { 0 }; 0 }", "E_TYPE")] do
    package s "app" source ""
    discard <| rejects s code

@[test] def manifest_validation_and_cli_modes_are_explicit : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "app" "fn helper() -> Int { 1 }" ""
  success (← check s)
  let out ← (← s.cli).args #["build", "--manifest-path", "app/Vastitas.toml", "-o", "result"]
      |>.output
  discard <| expectCode out "E_MAIN"
  for args in #[
    #["check"],
    #["check", "--manifest-path", "app/Vastitas.toml", "app/src/main.vast"],
    #["check", "--manifest-path", "app/Vastitas.toml", "--lib", "app/src/main.vast"],
    #["check", "--manifest-path", "app/Vastitas.toml", "--manifest-path", "app/Vastitas.toml"]] do
    let out ← (← s.cli).args args |>.output
    discard <| expectCode out "E_USAGE"
  for text in #[
    "[package]\nedition = \"2026\"\nname='test'\nroot='src/main.vast'",
    "[package]\nedition = \"2026\"\nname='test'\nversion='1.2'\nroot='src/main.vast'",
    "[package]\nedition = \"2026\"\nname='test'\nversion='1.2.3'\nroot='src/main.vast'\n[dependencies]\na={git='https://example.invalid'}"] do
    discard <| s.write "app/Vastitas.toml" text
    discard <| rejects s "E_MANIFEST"

@[test] def dependency_cycles_collisions_and_main_selection_are_checked : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "lib" "pub fn main() -> Int { 42 }" ""
  package s "app" "use dep::main;" "dep = { path = '../lib' }"
  success (← check s)
  let out ← (← s.cli).args #["build", "--manifest-path", "app/Vastitas.toml", "-o", "result"]
      |>.output
  discard <| expectCode out "E_MAIN"
  discard <| s.write "app/src/main.vast" "mod dep {} "
  discard <| rejects s "E_DUPLICATE"
  package s "lib" "" "app = { path = '../app' }"
  discard <| rejects s "E_CYCLE"

@[test] def filesystem_escape_and_module_loading_cycles_are_rejected : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "app" "mod escaped;" ""
  discard <| s.write "outside.vast" "pub fn value() -> Int { 42 }"
  symlink (s.path / "outside.vast") (s.path / "app/src/escaped.vast")
  discard <| rejects s "E_INPUT"
  discard <| s.write "app/src/main.vast" "mod cycle;"
  IO.FS.hardLink (s.path / "app/src/main.vast") (s.path / "app/src/cycle.vast")
  discard <| rejects s "E_CYCLE"
  discard <| s.write "app/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='test'\nversion='1.2.3'\nroot='../outside.vast'"
  discard <| rejects s "E_INPUT"

@[test] def package_diagnostics_preserve_main_and_identify_the_declaring_manifest : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "app" "fn main(x: Int) -> Int { x }" ""
  let error ← rejects s "E_MAIN"
  expect! error.contains "entry point must have signature fn main() -> Int", error
  expect! !error.contains "same-name::main", error
  package s "leaf" "pub fn value() -> Int { 1 }" ""
  for alias in #["int", "fn", "self", "Nat", "generic", "package", "__vastitas_hidden"] do
    package s "lib" "pub fn value() -> Int { 1 }" s!"{alias} = \{ path = '../leaf' }"
    package s "app" "fn main() -> Int { 0 }" "dep = { path = '../lib' }"
    let error ← rejects s "E_MANIFEST"
    expect! error.contains "lib/Vastitas.toml:", error
    expect! error.contains s!"dependency alias '{alias}' is reserved", error

@[test] def package_lambdas_preserve_the_enclosing_shadowing_ban : IO Unit := do
  let s ← Scratch.empty "packages"
  for source in #[
    "fn main() -> Int { let x = 41; let f = fn(x: Int) -> Int { x + 1 }; f(x) }",
    "fn main() -> Int { let x = 41; let f = fn() -> Int { let x = 1; x }; f() }"] do
    package s "app" source ""
    discard <| rejects s "E_SHADOW"

@[test] def all_manifests_and_module_sources_are_protected_from_output : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "lib" "pub fn value() -> Int { 42 }" ""
  package s "app" "mod math; fn main() -> Int { math::value() }" "dep = { path = '../lib' }"
  discard <| s.write "app/src/math.vast" "pub fn value() -> Int { dep::value() }"
  for (i, input) in #[
    "app/Vastitas.toml",
    "lib/Vastitas.toml",
    "app/src/main.vast",
    "app/src/math.vast",
    "lib/src/main.vast"].enumerated do
    let before ← IO.FS.readBinFile (s.path / input)
    let link := s!"hard{i}"
    let symbolic := s!"symbolic{i}"
    IO.FS.hardLink (s.path / input) (s.path / link)
    symlink (s.path / input) (s.path / symbolic)
    for output in #[input, s!"./{input}", link, symbolic] do
      let out ← (← s.cli).args #["build", "--manifest-path", "app/Vastitas.toml", "-o", output]
          |>.env "VASTITAS_KERNEL" "/nonexistent/kernel"
          |>.output
      expect! out.err.contains "E_OUTPUT:", s!"{repr out}"
      expect! (← IO.FS.readBinFile (s.path / input)) == before
  -- Protection precedes parsing, even when the protected input is malformed.
  for input in #["app/src/math.vast", "app/Vastitas.toml"] do
    discard <| s.write input "invalid input"
    let out ← (← s.cli).args #["build", "--manifest-path", "app/Vastitas.toml", "-o", input]
        |>.env "VASTITAS_KERNEL" "/nonexistent/kernel"
        |>.output
    expect! out.err.contains "E_OUTPUT:", s!"{repr out}"
    expect! (← read (s.path / input)) == "invalid input"

@[test] def dependent_geometry_survives_namespaces_and_unpack : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "app"
      "mod geometry { pub fn retain(X: Scheme, p: Point<X, Base(QQ)>) -> Pointed<Scheme, QQ> { pack { scheme: X, point: p } } } fn main() -> Int { let X = Affine(QQ, 42); let p = origin(X); let parcel = geometry::retain(X, p); unpack parcel as { scheme: Y, point: q }; int(dim(Y)) }"
      ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42

@[test] def namespace_diagnostics_render_source_names_and_keep_locations : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "app" "mod a { pub fn f() -> Int { super::main() } } fn main() -> Int { a::f() }" ""
  let error ← rejects s "E_RECURSION"
  expect! error.contains "same-name::a::f", error
  expect! !error.contains "ns_f_", error
  discard <| s.write "app/src/main.vast"
      "fn main() -> Int { let ns_b_x = 1; let f = fn() -> Int { ns_b_x }; f() }"
  let error ← rejects s "E_CAPTURE"
  expect! error.contains "'ns_b_x'", error
  expect! !error.contains "ns_b_ns_b_x", error
  expect! error.contains "main.vast:1:", error

@[test] def package_requests_do_not_fall_back_to_a_protocol_two_backend : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "app" "fn main() -> Int { 42 }" ""
  let backend := s.path / "old-backend"
  write backend "#!/bin/sh\ncat >/dev/null\nprintf '{\"version\":2,\"ok\":true}\\n'\n"
  chmod backend "755"
  let out ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"]
      |>.env "VASTITAS_KERNEL" backend
      |>.output
  expect! !out.success
  discard <| expectCode out "E_PROTOCOL"

@[test] def duplicate_owners_point_to_the_declaring_external_source : IO Unit := do
  let s ← Scratch.empty "packages"
  package s "app" "mod math; fn main() -> Int { 0 }" ""
  discard <| s.write "app/src/math.vast" "fn f() -> Int { 0 }\nfn f() -> Int { 1 }\n"
  let error ← rejects s "E_DUPLICATE"
  expect! error.contains "math.vast:2:1:", error

/-- #747: an error of the names of a module is at the second declaration of
the name, in the file that holds it, with a note at the first. It is not
at the declaration of the module in the parent's file. -/
@[test] def name_errors_of_a_module_point_to_the_second_declaration : IO Unit := do
  let s ← Scratch.empty "packages"
  -- Each case gives the root source, its module `a` if any, and the
  -- expected lines: the place of the error and of its note, if any.
  let cases := #[
        -- A `use` after a function of its name, in a module file.
        ("fn main() -> Int { 42 }\nmod a;\n", some "\n\npub fn q() domain(()); fn q() -> Int { 1 }\nmod m { pub fn f() -> Int { 1 } }\nuse m::f as q;\n", "E_DUPLICATE", #["a.vast:5:1: E_DUPLICATE: 'q' is already the name of a generic of this module", "a.vast:3:5: note: first declaration is here"]),
        -- The same in an inline module.
        ("fn main() -> Int { 42 }\n\n  mod a {\n    pub fn q() domain(()); fn q() -> Int { 1 }\n    mod m { pub fn f() -> Int { 1 } }\n    use m::f as q;\n  }\n", none, "E_DUPLICATE", #["main.vast:6:5: E_DUPLICATE:", "main.vast:4:9: note: first declaration is here"]),
        -- A function after a `use` of its name.
        ("fn main() -> Int { 42 }\nmod a;\n", some "mod m { pub fn f() -> Int { 1 } }\nuse m::f as q;\n\npub fn q() domain(()); fn q() -> Int { 1 }\n", "E_DUPLICATE", #["a.vast:4:5: E_DUPLICATE: 'q' is already the name of an import of this module", "a.vast:2:1: note: first declaration is here"]),
        -- Two items of one name and of two kinds: at the second in the file.
        ("fn main() -> Int { 42 }\n\nabstract type g;\n\nfn g() -> Int { 1 }\n", none, "E_DUPLICATE", #["main.vast:5:1: E_DUPLICATE:", "main.vast:3:1: note: first declaration is here"]),
        ("fn main() -> Int { 42 }\nmod a;\n", some "fn m() -> Int { 1 }\nmod m { pub fn f() -> Int { 1 } }\n", "E_DUPLICATE", #["a.vast:2:1: E_DUPLICATE:", "a.vast:1:1: note: first declaration is here"]),
        -- A reserved name of an `indexed` declaration of a module file. The
        -- frontend reports it at the name (#736).
        ("fn main() -> Int { 42 }\n\n  mod a;\n", some "pub indexed marker QQ;\npub indexed marker Nat;\n", "E_RESERVED", #["a.vast:2:20: E_RESERVED: `Nat` is reserved and cannot be used as a declaration or binding name"])
      ]
  for (root, module, code, expected) in cases do
    package s "app" root ""
    discard <| (IO.FS.removeFile (s.path / "app/src/a.vast")).toBaseIO
    if let some module := module then
      discard <| s.write "app/src/a.vast" module
    let error ← rejects s code
    let lines := error.textLines
    expect! lines.size == expected.size, error
    for (line, expected) in lines.zip expected do
      expect! line.contains s!"/src/{expected}", s!"{expected.quote} in {error}"
  -- A function of the name of a dependency alias: at the function, and with
  -- no note, because a manifest declares the alias.
  package s "dep" "" ""
  package s "app" "fn main() -> Int { 42 }\nmod a;\n" "d = { path = '../dep' }"
  discard <| s.write "app/src/a.vast" "\n\nfn d() -> Int { 1 }\n"
  let error ← rejects s "E_DUPLICATE"
  expect! error.textLines.size == 1, error
  expect! error.contains
        "/app/src/a.vast:3:1: E_DUPLICATE: 'd' is already the name of a dependency alias of this package",
    error

/-- #747: `mod`, `use`, `pub`, `self` and `super` are reserved in flat mode
too. The frontend reports them at the name, as in manifest mode, and the
kernel, which rejects them as well, is never reached. The cases of
`tests/fixtures/frontend-diagnostics.json` give the places without a
kernel; this test checks a declaration and a `let` with the kernel. -/
@[test] def reserved_module_words_in_flat_mode_point_to_the_name : IO Unit := do
  let s ← Scratch.empty "packages"
  for (source, place, word) in #[
    ("fn main() -> Int { 0 }\n\nfn mod() -> Int { 1 }\n", "3:4", "mod"),
    ("fn main() -> Int {\n    let use = 1;\n    0\n}\n", "2:9", "use")] do
    let file ← s.write "flat.vast" source
    let output ← (← s.cli).arg "check" |>.arg file |>.output
    let error ← expectCode output "E_RESERVED"
    expect! error.startsWith s!"{file}:{place}: E_RESERVED: `{word}` is reserved", error

/-- The root of `vastitas_std` is generated, so a fresh checkout lacks it
(#1160): the error names the script. Another package, or another root of a
package with that name, gets the plain message. -/
@[test] def a_missing_generated_standard_root_names_its_script : IO Unit := do
  let GENERATED := "target/package/lib.vast"
  let s ← Scratch.empty "generated root"
  discard <| s.write "app/main.vast" "fn main() -> Int { 0 }"
  discard <| s.write "app/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\n\
         root = 'main.vast'\n[dependencies]\nstd = { path = '../stdlib' }\n"
  let stdlib := s.path / "stdlib"
  for (name, root, helped) in #[
    ("vastitas_std", GENERATED, true),
    ("vastitas_std", "lib.vast", false),
    ("other", GENERATED, false)] do
    discard <| s.write "stdlib/Vastitas.toml"
        s!"[package]\nedition = \"2026\"\nname = '{name}'\nversion = '0.1.0'\n\
                 root = '{root}'\n"
    let stderr ← rejects s "E_INPUT"
    expect! stderr.startsWith "E_INPUT: cannot read ", stderr
    expect! stderr.contains s!"/stdlib/{root}: ", stderr
    let help := s!"; help: this module of the standard library is generated; run \
             `python3 scripts/build_stdlib_package.py` in the checkout that holds {(← IO.FS.realPath stdlib)}\n"
    expect! stderr.endsWith help == helped, stderr
    expect! stderr.contains "help: " == helped, stderr
  -- A generated root that exists is an ordinary module.
  discard <| s.write "stdlib/Vastitas.toml"
      s!"[package]\nedition = \"2026\"\nname = 'vastitas_std'\nversion = '0.1.0'\n\
             root = '{GENERATED}'\n"
  discard <| s.write s!"stdlib/{GENERATED}" ""
  success (← check s)

end Vastitas.Test.Packages
