import tests.common

/-! Each function of a file with macros or IO is read by one of two checkers.
The ordinary checker reads a function without macros and IO, with its loops.
The checker of macros and IO reads the others, and every function that names
one of them. -/
namespace Vastitas.Test.FunctionRoutes
open Lean (Json)

private def one := "macro one() -> expr { quote { 1 } }\n"

private def count := "fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i }\n"

private def total :=
  "fn total(n: Int) -> Int { let mut s = 0; let mut i = 0; loop { if i < n { i = i + 1; s = s + i; } else { break; } } s }\n"

private def manifest (name dependencies : String) : String :=
  s!"[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}\n"

private def monad : IO (Array String) := do
  return #["--dep", s!"monad={(← root) / "monad"}"]

/-- A callback with the statements `body` and standard output. -/
private def printing (body : String) : String :=
  "use monad::io::println;\nuse monad::error::exit_status;\n" ++
  "fn run(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {\n" ++ body ++
  "\nOk(0)\n}\nfn main() -> StdIO<Int> { bind(StdIO::from_fn(run), exit_status) }\n"

/-- Check, build and run one file. -/
private def runs (source : String) (expected : Run) (args : Array String := #[])
    (place : String := by exact here%) : IO Unit := do
  let s ← Scratch.empty "function routes"
  let file ← s.write "main.vast" source
  let exe := s.path / "main"
  success (← ((← cli).args (#["check", file.toString] ++ args)).output) place
  success (← ((← cli).args (#["build", file.toString, "-o", exe.toString] ++ args)).output) place
  let actual ← ran (← (Command.new exe).output) place
  unless actual == expected do
    Harness.fail place s!"expected {repr expected}, got {repr actual}"

private def fails (source code : String) (args : Array String := #[])
    (place : String := by exact here%) : IO String := do
  let s ← Scratch.empty "function routes error"
  let file ← s.write "main.vast" source
  expectCode (← ((← cli).args (#["check", file.toString] ++ args)).output) code place

/-- The modules of package `name` that the request of `command` carries as
tokens, each as its path joined by `::` and the root as the empty string. -/
private def tokenModules (command : Command) (name : String) : IO (Array String) := do
  let wire ← capturedWire command 10
  let mut found := #[]
  for row in ← wire["effects"]["files"].items do
    if (← row["package"].text).startsWith s!"{name}@" then
      found := found.push ("::".intercalate (← (← row["path"].items).mapM (·.text)).toList)
  return found.qsort (· < ·)

/-- #1293. A function without macros and IO has `while` and `loop` in a file
with a macro, in a file with IO and in the root of a package. -/
@[test] def a_function_without_macros_and_io_has_loops_beside_them : IO Unit := do
  runs (one ++ count ++ total ++ "fn main() -> Int { count(3) + total(3) - 2 * one!() }\n") (exits 7)
  let source := printing "println!(\"{} {}\", count(4), total(4));" ++ count ++ total
  runs source { exits 0 with stdout := "4 10\n" } (← monad)
  let s ← Scratch.empty "function routes package"
  discard <| s.write "app/Vastitas.toml" (manifest "app" s!"monad=\{path={((← root) / "monad").toString.quote}}")
  discard <| s.write "app/main.vast" source
  let run ← s.checkBuildAndRun "app/Vastitas.toml"
  expect! run == { exits 0 with stdout := "4 10\n" }, s!"{repr run}"
  -- The loop of such a function has the rules of the ordinary checker.
  let error ← fails (one ++ "fn spin(n: Int) -> Int { let mut i = 0; while i < n { i = i - 1; } i }\n" ++
    "fn main() -> Int { spin(1) + one!() }\n") "E_TERMINATION"
  expect! error.contains "main.vast:2:", error
  -- A function with a loop, a finite binder or an `Fn` type is no function
  -- with macros or IO, so an error in it is one of the ordinary grammar.
  for (function, code, message) in #[
      ("fn spin(n: Int) -> Int { let mut i = 0; while i < n { i = i + } i }", "E_PARSE", "expected an expression, found `}`"),
      ("fn apply_to(f: Fn<Int, Int>) -> Int { f(1 }", "E_PARSE", "mismatched delimiter, expected ')'"),
      ("fn pick<s: Side>(n: Int) -> Int { let w = n.show_or_exit(1); 0 }", "E_EFFECT",
        "a stream method requires its statement position in a stream callback")] do
    let error ← fails (one ++ function ++ "\nfn main() -> Int { one!() }\n") code
    expect! error.contains "main.vast:2:" && error.contains message, error

/-- An ordinary function has the rules of the indexed language in a file
with a macro too, also where the checker of macros and IO has other rules. -/
@[test] def an_ordinary_function_has_the_rules_of_the_indexed_language : IO Unit := do
  for (function, code, message) in #[
      ("fn add(a: Int, b: Int) -> Int { a + b }\nfn twice(a: Int) -> Int { add(a, a) }", "E_NAME",
        "add conflicts with the canonical operator family"),
      ("fn scale(x: Int, mul: Int) -> Int { x * mul }", "E_NAME", "mul conflicts with the canonical operator family"),
      ("fn f(n: Int) -> Int { let mut x = 0; let t = if n > 1 { x = 1; 2 } else { 3 }; t + x }", "E_UNSUPPORTED",
        "an assignment inside an expression cannot change 'x'"),
      ("fn f(n: Int) -> Int { let mut s = 0; for i in 0..n { let y = if i > 2 { break; 0 } else { i }; s = s + y; } s }",
        "E_UNSUPPORTED", "`break` is allowed only among the statements of a loop body"),
      ("fn f(n: Int) -> Int { let y = { break \"a\"; 0 }; let mut s = y; while s < n { s = s + 1; } s }",
        "E_UNSUPPORTED", "`break` is allowed only among the statements of a loop body"),
      ("fn f(n: Int) -> Int { let mut s = 0; for i in 0..n { if i > 1 { break; } else { continue; } s = s + 1; } s }",
        "E_UNSUPPORTED", "control never reaches this statement")] do
    let error ← fails (one ++ function ++ "\nfn main() -> Int { one!() }\n") code
    expect! error.contains message, error
  -- The module's own function has its qualified name.
  runs (one ++ "fn add(a: Int, b: Int) -> Int { a + b }\nfn twice(a: Int) -> Int { self::add(a, a) }\n" ++
    "fn main() -> Int { twice(3) + one!() - 1 }\n") (exits 6)

/-- A function that names a macro function is read with it, and so is each
function that names that one. Such a function has no loop, and the note
shows the name that leads there. -/
@[test] def a_function_that_names_a_function_with_macros_is_read_with_it : IO Unit := do
  let square := "fn square(n: Int) -> Int { n * n + one!() - 1 }\n"
  let chain := fun (middle outer : String) => one ++ count ++ square ++
    s!"fn middle(n: Int) -> Int \{ {middle} }\nfn outer(n: Int) -> Int \{ {outer} }\nfn main() -> Int \{ outer(2) }\n"
  runs (chain "square(n) + 1" "middle(n) + count(2)") (exits 7)
  for (middle, outer, function, name) in #[
      ("square(n) + 1", "let mut i = 0; while i < n { i = i + 1; } middle(i)", "outer", "middle"),
      ("let mut i = 0; loop { if i < n { i = i + 1; } else { break; } } square(i)", "middle(n)", "middle", "square")] do
    let error ← fails (chain middle outer) "E_UNSUPPORTED"
    expect! error.contains "a function with macros or IO has no `" &&
      error.contains "move the loop to a function without macros and IO", error
    expect! error.contains s!"`{function}` is read as a function with macros or IO because it names `{name}`", error
  -- An error of the checker of macros and IO in such a function has the
  -- note too.
  let error ← fails (one ++ "fn made() -> Int { one!() }\n" ++
    "fn g(n: Int) -> Int { let h = fn(x: Int) -> Int { x }; h(n) + made() }\nfn main() -> Int { g(2) }\n")
    "E_FUNCTION"
  expect! error.contains "`g` is read as a function with macros or IO because it names `made`", error
  -- A function with a loop and a macro call of its own is an ordinary
  -- function: the ordinary checker reads the expansion of the call.
  runs (one ++ "fn made(n: Int) -> Int { let mut i = 0; while i < n { i = i + one!(); } i }\n" ++
    "fn main() -> Int { made(2) }\n") (exits 2)
  -- A function as a value leads there as a call does. A function with a
  -- function parameter belongs to the ordinary checker alone.
  let apply := "fn apply_to(f: Fn<Int, Int>) -> Int { f(1) }\nfn inc(n: Int) -> Int { n + 1 }\n"
  runs (one ++ apply ++ "fn twice() -> Int { apply_to(inc) }\nfn main() -> Int { twice() + one!() }\n") (exits 3)
  let error ← fails (one ++ apply ++ "fn made(n: Int) -> Int { n + one!() }\n" ++
    "fn twice() -> Int { apply_to(made) }\nfn main() -> Int { twice() }\n") "E_NAME"
  expect! error.contains "'apply_to' is not available in a function with macros or IO" &&
    error.contains "`apply_to` has a signature or a form that a function with macros or IO cannot use", error
  -- A function that the other checker cannot call is read with the macro
  -- function that it names, and its caller follows it.
  let error ← fails (one ++ "fn twice() -> Int { let mut i = 0; while i < 2 { i = i + 1; } i + apply_to(inc) }\n" ++
    "fn made(n: Int) -> Int { n + one!() }\nfn inc(n: Int) -> Int { n + 1 }\n" ++
    "fn apply_to(f: Fn<Int, Int>) -> Int { f(1) + made(1) }\nfn main() -> Int { twice() }\n") "E_UNSUPPORTED"
  expect! error.contains "`twice` is read as a function with macros or IO because it names `apply_to`", error
  -- A cycle through both checkers is a cycle.
  discard <| fails (one ++ "fn a(n: Int) -> Int { b(n) }\nfn b(n: Int) -> Int { a(n) + one!() }\n" ++
    "fn main() -> Int { 0 }\n") "E_RECURSION"
  discard <| fails (one ++ "fn a(n: Int) -> Int { a(n) }\nfn main() -> Int { one!() }\n") "E_RECURSION"

/-- The entry is a function like the others. With `--dep` the entry of a file
with macros or IO is in a module below a generated root, and the checker of
macros and IO reads it there. -/
@[test] def the_entry_without_macros_and_io_has_loops : IO Unit := do
  let source := one ++ "fn made() -> Int { one!() }\n" ++
    "fn main() -> Int { let mut i = 0; while i < 3 { i = i + 1; } i }\n"
  runs source (exits 3)
  let s ← Scratch.empty "function routes entry"
  s.writePackage "app" source ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 3
  expect! (← tokenModules (← s.command "check" "app/Vastitas.toml") "app") == #[""]
  let error ← fails source "E_UNSUPPORTED" (← monad)
  expect! error.contains "a function with macros or IO has no `while`" &&
    error.contains "with `--dep`, the entry of a file that has or names macros or IO", error
  let error ← fails (one ++ "fn inc(n: Int) -> Int { n + 1 }\nfn main() -> Int { let g = inc; g(3) }\n")
    "E_NAME" (← monad)
  expect! error.contains "with `--dep`, the entry of a file that has or names macros or IO", error
  -- The loop moves to another function there.
  runs (one ++ count ++ "fn made() -> Int { one!() }\nfn main() -> Int { count(3) }\n") (exits 3) (← monad)
  -- An entry that names a macro function has no loop in any form.
  let naming := one ++ "fn made() -> Int { one!() }\n" ++
    "fn main() -> Int { let mut i = 0; while i < 3 { i = i + made(); } i }\n"
  for args in #[#[], ← monad] do
    let error ← fails naming "E_UNSUPPORTED" args
    expect! error.contains "`main` is read as a function with macros or IO because it names `made`", error

/-- A program without a manifest has forms that keep a function from the
ordinary checker. A loop in such a function is an error that names the form,
and the same program without the loop is accepted. -/
@[test] def a_loop_names_the_form_of_a_program_that_needs_a_manifest : IO Unit := do
  let s ← Scratch.empty "function routes forms"
  let entry ← s.write "main.vast" (one ++ "fn main() -> Int { count(3) + one!() }\n")
  let lib ← s.write "lib.vast" count
  let exe := s.path / "main"
  let files := #[entry.toString, "--lib", lib.toString]
  -- Without `--dep` the files are one module. With it, each file is a
  -- module of its own, and the files share one scope.
  success (← ((← cli).args (#["build", "-o", exe.toString] ++ files)).output)
  expect! (← ran (← (Command.new exe).output)) == exits 4
  let error ← expectCode (← ((← cli).args (#["check"] ++ files ++ (← monad))).output) "E_UNSUPPORTED"
  expect! error.contains "lib.vast:1:" && error.contains
    "a function with `while` in a program with `--lib`, `--dep` and macros or IO requires manifest mode", error
  discard <| s.write "lib.vast" "fn count(n: Int) -> Int { n }\n"
  success (← ((← cli).args (#["build", "-o", exe.toString] ++ files ++ (← monad))).output)
  expect! (← ran (← (Command.new exe).output)) == exits 4
  let up := fun (body : String) => one ++ "fn two() -> Int { 2 }\nfn up(n: Int) -> Int { " ++ body ++
    " }\nfn main() -> Int { up(3) + one!() }\n"
  let error ← fails (up "let mut i = 0; loop { if i < n { i = i + 1; } else { break; } } i + package::two()")
    "E_UNSUPPORTED" (← monad)
  expect! error.contains
    "a function with `loop` and a path from `package` or `super` beside macros or IO requires manifest mode", error
  runs (up "n + package::two()") (exits 6) (← monad)
  let error ← fails (one ++ "pub " ++ count ++ "fn main() -> Int { count(3) + one!() }\n") "E_UNSUPPORTED"
  expect! error.contains "a function with `while` and `pub` visibility beside macros or IO requires manifest mode",
    error
  runs (one ++ "pub fn two() -> Int { 2 }\nfn main() -> Int { two() + one!() }\n") (exits 3)
  let imported := fun (body : String) => one ++ "use self::two as t;\nfn two() -> Int { 2 }\n" ++
    "fn up(n: Int) -> Int { " ++ body ++ " }\nfn main() -> Int { up(3) + t() + one!() }\n"
  let error ← fails (imported "let mut i = 0; while i < n { i = i + 1; } i") "E_UNSUPPORTED"
  expect! error.contains
    "a function with `while` beside a `use` or `mod` item and macros or IO requires manifest mode", error
  runs (imported "n") (exits 6)
  -- A unit without `--dep` has no path in the ordinary grammar.
  let error ← fails (up "let mut i = 0; while i < n { i = i + 1; } i + self::two()") "E_UNSUPPORTED"
  expect! error.contains "a function with `while` and a path beside macros or IO requires manifest mode", error
  runs (up "n + self::two()") (exits 6)
  -- A name `package` that is no path keeps nothing from the ordinary checker.
  runs (up "let package = 0; let mut i = package; while i < n { i = i + 1; } i + two()") (exits 6) (← monad)
  -- A function with an `Fn` type or a finite binder names the form too.
  let applied := fun (head : String) => one ++ head ++ "fn apply_to(f: Fn<Int, Int>) -> Int { f(1) }\n" ++
    "fn inc(n: Int) -> Int { n + 1 }\nfn twice() -> Int { apply_to(inc) }\nfn main() -> Int { twice() + one!() }\n"
  runs (applied "") (exits 3)
  for (head, form) in #[("pub ", "and `pub` visibility beside macros or IO"),
      ("use self::inc as i2;\n", "beside a `use` or `mod` item and macros or IO")] do
    let error ← fails (applied head) "E_UNSUPPORTED"
    expect! error.contains s!"a function with an `Fn` type {form} requires manifest mode", error
  let error ← fails (one ++ "pub fn pick<s: Side>(n: Int) -> Int { n }\nfn main() -> Int { one!() }\n")
    "E_UNSUPPORTED"
  expect! error.contains "a function with a finite binder and `pub` visibility beside macros or IO", error
  -- A package has the loop in each of these forms.
  s.writePackage "app" ("mod lib;\n" ++ one ++ "use self::two as t;\npub fn two() -> Int { 2 }\n" ++
    "pub fn up(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i + package::two() }\n" ++
    "fn main() -> Int { up(3) + t() + lib::count(1) + one!() }\n") ""
  discard <| s.write "app/lib.vast" ("pub " ++ count)
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 9

/-- A binding cannot have the name of a declaration of its module, whichever
checker reads the declaration and the function. -/
@[test] def a_binding_cannot_have_the_name_of_a_declaration : IO Unit := do
  let made := "fn made() -> Int { one!() }\n"
  for (function, name) in #[("fn g() -> Int { let made = 3; made }", "made"),
      ("fn g(made: Int) -> Int { made }", "made"), ("fn g() -> Int { let one = 3; one }", "one"),
      ("fn g() -> Int { let mut made = 0; while made < 3 { made = made + 1; } made }", "made")] do
    let error ← fails (one ++ made ++ function ++ "\nfn main() -> Int { g() + made() }\n") "E_DUPLICATE"
    expect! error.contains s!"binding '{name}' shadows a visible name", error
  let error ← fails (one ++ count ++ "fn g() -> Int { let count = 3; count }\nfn main() -> Int { g() + one!() }\n")
    "E_SHADOW"
  expect! error.contains "binding 'count'", error
  let error ← fails (one ++ "fn f() -> Int { 1 }\nfn f() -> Int { 2 }\nfn main() -> Int { one!() }\n") "E_DUPLICATE"
  expect! error.contains "duplicate definition 'f'", error

/-- An ordinary module calls a function without macros and IO of a file with
a macro, in its package and in a dependency, also through a public import. A
function of that file with a macro stays out of its reach. -/
@[test] def an_ordinary_module_calls_a_function_of_a_file_with_macros : IO Unit := do
  let s ← Scratch.empty "function routes modules"
  let gauss := "pub fn gauss(n: Int) -> Int { let mut s = 0; let mut i = 0; while i < n { i = i + 1; s = s + i; } s }\n"
  let util := one ++ gauss ++ "pub fn made() -> Int { one!() }\nfn hidden() -> Int { 1 }\npub use self::gauss as g;\n"
  discard <| s.write "app/Vastitas.toml" (manifest "app" "")
  discard <| s.write "app/main.vast" ("mod util;\nmod plain;\n" ++
    "fn main() -> Int { let mut i = 0; while i < 2 { i = i + 1; } i + util::gauss(4) + plain::twice(3) }\n")
  discard <| s.write "app/util.vast" util
  discard <| s.write "app/plain.vast"
    "pub fn twice(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i + super::util::g(n) }\n"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 21
  expect! (← tokenModules (← s.command "check" "app/Vastitas.toml") "app") == #["util"]
  -- The entry names the macro function and is read with it.
  discard <| s.write "app/main.vast" "mod util;\nmod plain;\nfn main() -> Int { util::gauss(4) + util::made() + plain::twice(3) }\n"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 20
  expect! (← tokenModules (← s.command "check" "app/Vastitas.toml") "app") == #["", "util"]
  -- The same file as the root of a dependency.
  discard <| s.write "lib/Vastitas.toml" (manifest "lib" "")
  discard <| s.write "lib/main.vast" util
  discard <| s.write "user/Vastitas.toml" (manifest "user" "lib={path='../lib'}")
  let looping := fun (call : String) =>
    s!"fn main() -> Int \{ let mut i = 0; while i < 2 \{ i = i + 1; } i + {call} }\n"
  discard <| s.write "user/main.vast" ("use lib::g;\n" ++ looping "lib::gauss(4) + g(3)")
  expect! (← s.checkBuildAndRun "user/Vastitas.toml") == exits 18
  expect! (← tokenModules (← s.command "check" "user/Vastitas.toml") "user") == #[]
  let dep := #["--dep", s!"lib={s.path / "lib"}"]
  runs (looping "lib::gauss(4)") (exits 12) dep
  runs (one ++ count ++ "use lib::gauss;\nuse lib::made;\nfn up(n: Int) -> Int { gauss(count(n)) }\n" ++
    "fn main() -> Int { up(3) + made() + one!() }\n") (exits 8) dep
  discard <| fails (looping "lib::hidden()") "E_VISIBILITY" dep
  -- A private function with a macro is private too, to an ordinary module
  -- and to an ordinary function of a file with a macro.
  discard <| s.write "lib/main.vast" (util ++ "fn secret() -> Int { one!() }\n")
  let error ← fails "fn main() -> Int { lib::secret() }\n" "E_VISIBILITY" dep
  expect! error.contains "'secret' is private", error
  let error ← fails (one ++ "fn up() -> Int { lib::secret() }\nfn main() -> Int { up() + one!() }\n")
    "E_VISIBILITY" dep
  expect! error.contains "'secret' is private", error
  -- The file that names an ordinary function keeps its grammar: the text of
  -- the function shows that it names no declaration of the other checker.
  -- A parameter or a local with the name of an operation of macros and IO,
  -- `_` and a path from `self` show nothing else.
  discard <| s.write "lib/main.vast" (util ++
    "pub fn pow(b: Int, e: Int) -> Int { let mut r = 1; for _ in 0..e { r = r * b; } r }\n" ++
    "pub fn area(len: Int) -> Int { let get = len; len * get }\n" ++
    "pub fn twice(n: Int) -> Int { let _ = n; self::gauss(n) * 2 }\n" ++
    "pub fn both(n: Int) -> Int { self::made() + n }\n")
  runs (looping "lib::pow(2, 3) + lib::area(4) + lib::twice(2)") (exits 32) dep
  let error ← fails (looping "lib::both(1)") "E_UNSUPPORTED" dep
  expect! error.contains "because it names `lib::both`", error
  -- An ordinary file that is read as a file with macros keeps its functions
  -- for the files that name them.
  discard <| s.write "app/main.vast" ("mod util;\nmod plain;\nfn main() -> StdIO<Int> {\n" ++
    "    StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} {\n" ++
    "        let x = log.show_or_exit(plain::thrice(2));\n        x\n    })\n}\n")
  discard <| s.write "app/plain.vast" ("pub fn twice(n: Int) -> Int { n + super::util::made() }\n" ++
    "pub fn thrice(n: Int) -> Int { let mut i = 0; while i < 3 { i = i + 1; } i * n }\n")
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == { exits 6 with stderr := "plain::thrice(2) = 6\n" }
  expect! (← tokenModules (← s.command "check" "app/Vastitas.toml") "app") == #["plain", "util"]
  let error ← fails (looping "lib::made()") "E_UNSUPPORTED" dep
  expect! error.contains "because it names `lib::made`", error

/-- The functions of a request with tokens, changed by `change` in each
module. -/
private def withFunctions (wire : Json) (change : Array Json → Array Json) : IO Json := do
  let packages ← (← wire["packages"].items).mapM fun p => do
    let modules ← (← p["modules"].items).mapM fun m => do
      return m.setObjVal! "functions" (.arr (change (← m["functions"].items)))
    return p.setObjVal! "modules" (.arr modules)
  return wire.setObjVal! "packages" (.arr packages)

private def moved (row : Json) (field : String) (by' : Int) : Json :=
  let span := row["span"]
  row.setObjVal! "span" (span.setObjVal! field (Lean.toJson ((span[field].int?.getD 0) + by')))

/-- The kernel reads each item of a file with tokens from the bytes of the
file, by one checker. A table that differs from the tokens is an error, and
a function outside the table is read from its tokens. -/
@[test] def the_kernel_reads_each_function_from_the_tokens_or_the_table : IO Unit := do
  let s ← Scratch.empty "function routes kernel"
  s.writePackage "app" (one ++ count ++ "fn made() -> Int { one!() }\nfn plain() -> Int { 4 }\n" ++
    "fn main() -> Int { count(3) + made() + plain() }\n") ""
  let wire ← s.captured "app/Vastitas.toml" 10
  expect! (← kernel wire "check")["ok"] == true
  let named := fun (name : String) (row : Json) => row["name"] == Json.str name
  let rows ← (← wire["packages"].items).flatMapM fun p => do
    (← p["modules"].items).flatMapM fun m => m["functions"].items
  expect! rows.any (named "count") && rows.any (named "plain") && !rows.any (named "made"), s!"{rows}"
  -- The checker of macros and IO reads a function without a row.
  let without ← withFunctions wire (·.filter (!named "plain" ·))
  expect! (← kernel without "check")["ok"] == true
  let without ← withFunctions wire (·.filter (!named "count" ·))
  let response ← kernel without "check"
  expect! response["ok"] == false && response.compress.contains "E_UNSUPPORTED", response.compress
  for (label, change, code) in #[
      ("another name", fun (row : Json) => if named "count" row then row.setObjVal! "name" "other" else row, ""),
      ("a later start", fun row => if named "count" row then moved row "start" 1 else row, ""),
      ("an earlier end", fun row => if named "count" row then moved row "end" (-1) else row, "E_PROTOCOL"),
      ("a later end", fun row => if named "count" row then moved row "end" 1 else row, "E_PROTOCOL"),
      ("a public function", fun row => if named "count" row then row.setObjVal! "public" true else row, "")] do
    let response ← kernel (← withFunctions wire (·.map change)) "check"
    expect! response["ok"] == false && response.compress.contains code, s!"{label}: {response.compress}"
  let twice ← withFunctions wire fun rows => rows ++ rows.filter (named "count")
  expect! (← kernel twice "check")["ok"] == false
  -- A stream function has names that its body does not hold, so the token
  -- replay alone reads it in a module with tokens.
  let head := one ++ "fn pure(x: Int) -> StdIO<Int> { StdIO::pure(x + one!()) }\n"
  let entry := "fn main() -> StdIO<Int> { pure(7) }\n"
  s.writePackage "stream" (head ++ entry) ""
  s.writePackage "blank" (String.ofList (head.toList.map fun c => if c == '\n' then c else ' ') ++ entry) ""
  expect! (← s.checkBuildAndRun "stream/Vastitas.toml") == exits 8
  let rootOf := fun (wire : Json) (name : String) => do
    for p in ← wire["packages"].items do
      if p["name"] == Json.str name then
        for m in ← p["modules"].items do
          if (← m["path"].items).isEmpty then return m
    throw (IO.userError s!"no root module of {name}")
  let stream ← rootOf (← s.captured "blank/Vastitas.toml" 10) "blank"
  let honest ← s.captured "stream/Vastitas.toml" 10
  expect! (← kernel honest "check")["ok"] == true
  let packages ← (← honest["packages"].items).mapM fun p => do
    let modules ← (← p["modules"].items).mapM fun m => do
      if p["name"] == Json.str "stream" && (← m["path"].items).isEmpty then
        return (m.setObjVal! "functions" stream["functions"]).setObjVal! "span" stream["span"]
      return m
    return p.setObjVal! "modules" (.arr modules)
  let response ← kernel (honest.setObjVal! "packages" (.arr packages)) "check"
  expect! response["ok"] == false &&
    response.compress.contains "the declaration table of a token-bearing module holds only direct functions",
    response.compress
  -- A row is an item of the tokens of its own module.
  discard <| s.write "two/Vastitas.toml" (manifest "two" "")
  discard <| s.write "two/main.vast" ("mod util;\n" ++ one ++ "fn main() -> Int { util::plain() + one!() }\n")
  discard <| s.write "two/util.vast" (one ++ "pub fn plain() -> Int { 4 }\npub fn made() -> Int { one!() }\n")
  let wire ← s.captured "two/Vastitas.toml" 10
  expect! (← kernel wire "check")["ok"] == true
  let rows ← (← wire["packages"].items).flatMapM fun p => do
    (← p["modules"].items).flatMapM fun m => m["functions"].items
  let packages ← (← wire["packages"].items).mapM fun p => do
    let modules ← (← p["modules"].items).mapM fun m => do
      unless p["name"] == Json.str "two" do return m
      let own ← m["functions"].items
      if (← m["path"].items).isEmpty then
        return m.setObjVal! "functions" (.arr (own ++ rows.filter (named "plain")))
      return m.setObjVal! "functions" (.arr (own.filter (!named "plain" ·)))
    return p.setObjVal! "modules" (.arr modules)
  let response ← kernel (wire.setObjVal! "packages" (.arr packages)) "check"
  expect! response["ok"] == false &&
    response.compress.contains "the declaration table of a token-bearing module differs from its tokens",
    response.compress
  -- The place of the root module is the first item of its table.
  let bad ← parseBytes (← checkedReplace wire.compress "\"path\":[],\"public\":true" "\"path\":[],\"public\":false").toUTF8
  expect! (← kernel bad "check")["ok"] == false

end Vastitas.Test.FunctionRoutes
