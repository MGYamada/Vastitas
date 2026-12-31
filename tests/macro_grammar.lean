import tests.common

/-! Source files that use macros or IO have a grammar of their own. A file
without them must not enter it by accident, and both grammars must read the
same text alike. -/
namespace Vastitas.Test.MacroGrammar
open Lean (Json)

/-- A program with a macro, so that its file needs the token grammar. -/
private def quoted (source : String) : String :=
  "macro one() -> expr { quote { 1 } }\n" ++ source

private def runs (source : String) (expected : Run) (place : String := by exact here%) : IO Unit := do
  let s ← Scratch.empty "macro grammar"
  let file ← s.write "main.vast" source
  let exe := s.path / "main"
  success (← ((← cli).args #["check", file.toString]).output) place
  success (← ((← cli).args #["build", file.toString, "-o", exe.toString]).output) place
  let actual ← ran (← (Command.new exe).output) place
  unless actual == expected do
    Harness.fail place s!"expected {repr expected}, got {repr actual}"

private def fails (source code message : String) (args : Array String := #[])
    (place : String := by exact here%) : IO Unit := do
  let s ← Scratch.empty "macro grammar error"
  let file ← s.write "main.vast" source
  let error ← expectCode (← ((← cli).args (#["check", file.toString] ++ args)).output) code place
  unless error.contains message do Harness.fail place s!"expected {message} in {error}"

private def loops (statement : String) : String :=
  "fn main() -> Int {\n  let mut i = 0;\n  while i < 3 { " ++ statement ++
  " i = i + 1; }\n  loop { if i > 0 { i = i - 1; } else { break; } }\n  i\n}\n"

private def monad : IO (Array String) := do
  return #["--dep", s!"monad={(← root) / "monad"}"]

/-- A callback with the statements `body` and standard output. -/
private def printing (body : String) : String :=
  "use monad::io::println;\nuse monad::error::exit_status;\n" ++
  "fn run(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {\n" ++ body ++
  "\nOk(0)\n}\nfn main() -> StdIO<Int> { bind(StdIO::from_fn(run), exit_status) }\n"

@[test] def a_wildcard_let_stays_in_the_grammar_with_loops_and_binds_nothing : IO Unit := do
  runs (loops "let _ = i; let _ = true;") (exits 0)
  runs r#"
fn inc(x: Int) -> Int { x + 1 }
fn use_it(f: Fn<Int, Int>) -> Int {
  let _ = f;
  let _ = loop { break 3; };
  let _: Int = 4;
  f(6)
}
fn main() -> Int { use_it(inc) }"# (exits 7)
  fails "fn main() -> Int { let _ = 1; _ }" "E_NAME" "`_`"

@[test] def words_of_the_macro_grammar_can_name_variables_of_other_files : IO Unit := do
  for name in #["match", "macro", "stringify", "read_token", "next_token", "read_vec"] do
    runs (loops s!"let {name} = i; let copy = {name}; i = copy;") (exits 0)
    runs ("fn inc(x: Int) -> Int { x + 1 }\nfn f(" ++ name ++ ": Fn<Int, Int>) -> Int { " ++ name ++
      "(6) }\nfn main() -> Int { f(inc) }") (exits 7)
  runs "fn f(match: Int) -> Int { match - 1 }\nfn main() -> Int { f(8) }" (exits 7)
  for name in #["match", "macro"] do
    fails (quoted s!"fn main() -> Int \{ let {name} = one!(); 0 }") "E_RESERVED"
      s!"'{name}' is reserved in a module with macros or IO"

@[test] def an_if_without_a_value_ends_before_a_minus : IO Unit := do
  runs (quoted "fn main() -> Int { let mut x = one!(); if x > 0 { x = 2; } -x + 9 }") (exits 7)
  runs (quoted "fn main() -> Int { let mut x = one!(); if x > 0 { x = 2; } else { x = 3; } -x + 9 }") (exits 7)
  runs (quoted "fn main() -> Int { let x = one!(); if x > 0 { 9 } else { 8 } - 2 }") (exits 7)
  runs (quoted "fn main() -> Int { let x = one!(); let y = if x > 0 { 9 } else { 8 } - 2; y }") (exits 7)
  runs (quoted r#"fn main() -> Int {
    let mut x = one!();
    if x > 1 { x = 5; } else if x > 0 { { x = 2; } } else { () }
    -x + 9
  }"#) (exits 7)

@[test] def functions_named_get_and_negate_do_not_replace_syntax : IO Unit := do
  runs (quoted r#"
fn get(xs: Vec<Int>, i: Int) -> Option<Int> { Some(42) }
fn negate(x: Int) -> Int { x + 100 }
fn main() -> Int {
  let xs = [7, one!()];
  let first = match xs[0] { Some(v) => v, None => 0 };
  let second = match get(xs, 0) { Some(v) => v, None => 0 };
  first + second - negate(1) - -one!()
}"#) { status := 205 }

/-- Names of operations that a program can declare. Each call must reach the
declared function. -/
@[test] def a_declared_function_keeps_every_name_of_an_operation : IO Unit := do
  let names := ["get", "negate", "pure", "bind", "from_fn", "from_bytes", "as_bytes", "byte_len", "scalar_len",
    "is_boundary", "slice", "new", "copy", "flush", "read", "len", "push", "show", "borrow", "recover", "unwrap_or",
    "write", "open", "seek", "to_vec", "clear"]
  let declarations := names.map (s!"fn {·}(x: Int) -> Int \{ x + 1 }\n")
  let calls := names.foldl (fun value name => s!"{name}({value})") "one!()"
  runs (quoted (String.join declarations ++ s!"fn main() -> Int \{ {calls} }")) (exits (names.length + 1))
  runs (quoted r#"
fn negate(b: Bool) -> Bool { b }
fn main() -> Int { if negate(true) && -one!() == 0 - 1 { 7 } else { 0 } }"#) (exits 7)

@[test] def a_literal_bound_takes_the_type_of_the_other_bound : IO Unit := do
  let both := r#"
fn natural(n: Nat) -> Int {
  let mut s = 0;
  for i in 0..n { s = s + 1; }
  for i in 1 + 1..=n { s = s + 1; }
  s
}
fn integer(n: Int) -> Int {
  let mut s = 0;
  for i in -2..n { s = s + i; }
  for i in 0..=n { s = s + 1; }
  for i in -1..2 { s = s + i; }
  s
}
fn main() -> Int { natural(3) * 10 + integer(3) }"#
  for text in #[both, quoted both] do runs text (exits 54)
  runs (quoted r#"
fn count(n: Nat) -> Int {
  let mut s = one!() - 1;
  for i in 0..n { s = s + 1; }
  for _ in 0..=n { s = s + 1; }
  for _ in n..5 { s = s + 1; }
  s
}
fn main() -> Int { count(3) }"#) (exits 9)
  fails (quoted "fn f(n: Nat, k: Int) -> Int { for _ in k..n {} 0 }\nfn main() -> Int { 0 }")
    "E_TYPE" "expected Int, found Nat"

/-- #1280. An unused macro changes neither the type nor the value of an
expression. -/
@[test] def an_unused_macro_keeps_the_types_and_values_of_expressions : IO Unit := do
  for (source, status) in #[
      ("fn main() -> Int { let n: Nat = 2; let c = 1 + n; int(c) }", 3),
      ("fn main() -> Int { let n: Nat = 9; let q = n / 2; q }", 4),
      ("fn main() -> Int { let n: Nat = 9; let k: Int = 2; n / k }", 4),
      ("fn main() -> Int { if () == () { 7 } else { 1 } }", 7),
      ("fn low(n: Nat) -> Int { if n / 2 - 5 < 0 { 1 } else { 0 } }\nfn main() -> Int { low(2) }", 1),
      -- #1315. The argument of `int` has the expected type `Nat`, and a
      -- literal first branch takes its type from the other branch.
      ("fn main() -> Int { int(7) }", 7),
      ("fn main() -> Int { int(3 - 7) + 5 }", 5),
      ("fn f(n: Nat) -> Int { int(if n > 2 { 1 } else { n }) }\nfn main() -> Int { f(5) }", 1),
      ("fn main() -> Int { let n: Nat = 4; let r = if n > 9 { 1 } else { n }; int(r) }", 4),
      ("fn main() -> Int { let n: Nat = 4; int(if n > 9 { n } else { 6 }) }", 6),
      ("fn main() -> Int { let n: Nat = 4; int(if n > 9 { 1 } else { 6 }) }", 6),
      ("fn main() -> Int { let n: Nat = 4; int({ 1 } + n) }", 5),
      ("fn main() -> Int { let n: Nat = 4; int(if n > 9 { { 1 } + n } else { n }) }", 4),
      ("fn two() -> Nat { 2 }\nfn main() -> Int { let n: Nat = 4; int(if n > 9 { { 1 } + n } else { two() }) }", 2),
      ("fn f(n: Nat) -> Nat { let r = if n > 9 { 1 } else if n > 5 { 2 } else { n }; r }\n" ++
        "fn main() -> Int { int(f(3)) }", 3)] do
    for text in #[source, quoted source] do runs text (exits status)
  let mixed := "fn main() -> Int { let p: Pair<Nat> = pair(0, 1); int(pair_second(p)) }"
  for text in #[mixed, quoted mixed] do fails text "E_TYPE" "expected Pair<Nat>, found Pair<Int>"
  -- Both grammars reject an `Int` argument, a block nested in a literal
  -- branch and branches of two types.
  for rejected in #[
      "fn main() -> Int { let k = 2; int(k) }",
      "fn main() -> Int { let n: Nat = 4; let r = if n > 9 { { 1 } } else { n }; int(r) }",
      "fn main() -> Int { let n: Nat = 4; let k = 2; let r = if n > 9 { n } else { k }; r }"] do
    for text in #[rejected, quoted rejected] do fails text "E_TYPE" "Nat"

@[test] def a_token_tree_can_stand_for_an_operator_a_name_or_a_type : IO Unit := do
  runs r#"
macro bin($a: expr, $op: tt, $b: expr) -> expr { quote { $a $op $b } }
macro ap($f: tt, $x: expr) -> expr { quote { $f($x) } }
fn seven(x: Int) -> Int { x + 7 }
fn main() -> Int { bin!(bin!(1, -, 1), +, ap!(seven, 0)) }"# (exits 7)
  let unused := fun (template : String) =>
    s!"use monad::io::read;\nmacro m($t: tt, $x: expr) -> expr \{ quote \{ {template} } }\nfn main() -> Int \{ 0 }"
  let s ← Scratch.empty "unused macros"
  for template in #["$x $t $x", "$t($x)", "read::<$t>($x)", "$t $x"] do
    let file ← s.write "main.vast" (unused template)
    success (← ((← cli).args (#["check", file.toString] ++ (← monad))).output)
  fails (unused "$t $missing") "E_MACRO" "undeclared macro parameter" (← monad)
  fails (unused "{ let = $x; $t }") "E_RESERVED" "expected a binding name" (← monad)
  -- The template is accepted, and this expansion is not.
  fails (r#"macro ap($f: tt, $x: expr) -> expr { quote { $f($x) } }
fn main() -> Int { ap!(+, 0) }"#) "E_PARSE" "expected"

@[test] def modules_can_have_the_names_of_built_in_operations : IO Unit := do
  for name in #["Affine", "Base", "origin", "id", "compose", "apply", "dim", "complex"] do
    let s ← Scratch.empty "module names"
    s.writePackage "app" (quoted s!"mod {name};\nfn main() -> Int \{ {name}::seven(one!()) }") ""
    discard <| s.write s!"app/{name}.vast" "pub fn seven(x: Int) -> Int { x + 6 }"
    expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 7

/-- The modules of package `name` that the request of `command` carries as
tokens, each as its path joined by `::` and the root as the empty string. -/
private def tokenModules (command : Command) (name : String) : IO (Array String) := do
  let wire ← capturedWire command 10
  let mut found := #[]
  for row in ← wire["effects"]["files"].items do
    if (← row["package"].text).startsWith s!"{name}@" then
      found := found.push ("::".intercalate (← (← row["path"].items).mapM (·.text)).toList)
  return found.qsort (· < ·)

/-- One source with the ordinary loops and function parameters, and a part of
it that can stand in a `--lib` file. -/
private def ordinaryEntry := "use tools::answer;\nfn main() -> Int { apply_to(count) - answer() }\n"
private def ordinaryLibrary := r#"
fn count(n: Int) -> Int {
  let mut i = 0;
  while i < n { i = i + 1; }
  loop { if i < n { i = i + 1; } else { break; } }
  let _ = i;
  i
}
fn apply_to(f: Fn<Int, Int>) -> Int { f(49) }
indexed finite Side { left; right; }
"#

@[test] def dependencies_on_the_command_line_and_in_a_manifest_accept_the_same_files : IO Unit := do
  let s ← Scratch.empty "flat grammar"
  s.writePackage "tools" ("pub fn answer() -> Int { 42 }\npub macro one() -> expr { quote { 1 } }\n" ++
    "pub fn made() -> Int { 41 + one!() }") ""
  s.writePackage "app" (ordinaryEntry ++ ordinaryLibrary) "tools={path='../tools'}"
  s.writePackage "plain" "pub fn answer() -> Int { 42 }" ""
  let whole ← s.write "whole.vast" (ordinaryEntry ++ ordinaryLibrary)
  let entry ← s.write "entry.vast" ordinaryEntry
  let lib ← s.write "lib.vast" ordinaryLibrary
  let dep := #["--dep", s!"tools={s.path / "plain"}"]
  let exe := s.path / "program"
  for args in #[#[whole.toString] ++ dep, #[entry.toString, "--lib", lib.toString] ++ dep] do
    success (← ((← cli).args (#["check"] ++ args)).output)
    success (← ((← cli).args (#["build"] ++ args ++ #["-o", exe.toString])).output)
    expect! (← ran (← (Command.new exe).output)) == exits 7
  -- A manifest reads the same text. The root of its dependency has a macro,
  -- and `answer` is a function without macros and IO of that root. The file
  -- stays ordinary in both forms and calls it.
  let tools := #["--dep", s!"tools={s.path / "tools"}"]
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 7
  expect! (← tokenModules (← s.command "check" "app/Vastitas.toml") "app") == #[]
  success (← ((← cli).args (#["build", whole.toString, "-o", exe.toString] ++ tools)).output)
  expect! (← ran (← (Command.new exe).output)) == exits 7
  -- `made` of that root has a macro. The file has a declaration that is no
  -- function, so it is ordinary, and an ordinary module cannot name `made`.
  let other := (ordinaryEntry ++ ordinaryLibrary).replace "answer" "made"
  s.writePackage "app" other "tools={path='../tools'}"
  let first ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_NAME"
  let second ← expectCode (← ((← cli).args (#["check", (← s.write "made.vast" other).toString] ++ tools)).output)
    "E_NAME"
  for error in #[first, second] do
    expect! error.contains "undefined name 'made'" &&
      error.contains "`made` is a function with macros or IO", error
  s.writePackage "app" (ordinaryEntry ++ ordinaryLibrary) "tools={path='../plain'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 7
  -- One file with a macro selects the token grammar for the whole unit.
  let mixed ← s.write "mixed.vast" (quoted ordinaryEntry)
  let error ← expectCode (← ((← cli).args (#["check", mixed.toString, "--lib", lib.toString] ++ dep)).output)
    "E_UNSUPPORTED"
  expect! error.contains "lib.vast"
  -- The kernel reads the declarations of the library file, too. Only the
  -- generated package can have a second file for its root module.
  let wire ← capturedWire ((← cli).args (#["check", entry.toString, "--lib", lib.toString] ++ dep)) 10
  expect! (← kernel wire "check")["ok"] == true
  for (old, new) in #[("left; right; }", "left; other; }"), ("left; right; }", "left; right; } mod more;"),
      ("left; right; }", "left; right; } indexed finite More { a; }"), ("@0.0.0/", "@0.0.1/")] do
    let bad ← parseBytes (wire.compress.replace old new |>.replace "0.0.0" (if new == "@0.0.1/" then "0.0.1" else "0.0.0")).toUTF8
    let response ← kernel bad "check"
    expect! response["ok"] == false, s!"{new}: {response.compress}"
  let bare ← s.write "bare.vast" "use tools::answer;"
  discard <| s.write "lib.vast" "fn main() -> Int { 0 }"
  for (input, code) in #[(whole, "E_DUPLICATE"), (bare, "E_LIBRARY")] do
    discard <| expectCode (← ((← cli).args (#["check", input.toString, "--lib", lib.toString] ++ dep)).output) code
  discard <| s.write "lib.vast" "mod other;"
  let error ← expectCode (← ((← cli).args (#["check", whole.toString, "--lib", lib.toString] ++ dep)).output)
    "E_PARSE"
  expect! error.contains "external modules require a manifest"

@[test] def a_library_file_can_declare_the_first_module_beside_a_dependency : IO Unit := do
  let s ← Scratch.empty "library modules"
  s.writePackage "tools" "pub fn answer() -> Int { 42 }" ""
  let lib ← s.write "lib.vast" "mod helper { pub fn five() -> Int { 5 } }"
  let last ← s.write "last.vast" "fn six() -> Int { 6 }\nmod other { pub fn seven() -> Int { 7 } }"
  let exe := s.path / "program"
  for (source, status) in #[
      ("use tools::answer;\nfn main() -> Int { answer() - 40 }", 2),
      ("use tools::answer;\nfn main() -> Int { answer() - helper::five() - six() - other::seven() }", 24),
      ("use tools::answer;\nmod own { pub fn one() -> Int { 1 } }\n" ++
        "fn main() -> Int { answer() - own::one() - helper::five() }", 36)] do
    let entry ← s.write "entry.vast" source
    let args := #[entry.toString, "--lib", lib.toString, "--lib", last.toString,
      "--dep", s!"tools={s.path / "tools"}"]
    success (← ((← cli).args (#["check"] ++ args)).output)
    success (← ((← cli).args (#["build"] ++ args ++ #["-o", exe.toString])).output)
    expect! (← ran (← (Command.new exe).output)) == exits status

/-- An unused function has no code. The others keep their numbers, also in
callbacks and continuations. -/
@[test] def calls_reach_their_functions_beside_unused_ones_of_a_dependency : IO Unit := do
  let s ← Scratch.empty "function numbers"
  let unused := fun (i : Nat) => s!"pub fn unused{i}(x: Int) -> Int \{ x + {1000 * i} }\n"
  s.writePackage "tools" (unused 1 ++ unused 2 ++ "pub fn inner(x: Int) -> Int { x + 1 }\n" ++ unused 3 ++
    "pub fn used(x: Int) -> Int { inner(x) * 10 }\n" ++ unused 4 ++ "pub fn last(x: Int) -> Int { x - 7 }\n") ""
  let exe := s.path / "program"
  let program := fun (source : String) (dep : Array String) => do
    let file ← s.write "main.vast" source
    success (← ((← cli).args (#["build", file.toString, "-o", exe.toString, "--dep",
      s!"tools={s.path / "tools"}"] ++ dep)).output)
    ran (← (Command.new exe).output)
  let uses := "use tools::used;\nuse tools::last;\n"
  expect! (← program (quoted (uses ++ "fn main() -> Int { used(4) + last(10) - one!() }")) #[]) == exits 52
  let output ← program (uses ++ printing "println!(\"{} {}\", used(4), last(10));") (← monad)
  expect! output == { exits 0 with stdout := "50 3\n" }

@[test] def a_dependency_body_that_is_not_called_cannot_fail_a_macro_program : IO Unit := do
  let s ← Scratch.empty "unused dependency bodies"
  -- Only the ordinary checker accepts a mutable pair.
  s.writePackage "counts" (r#"
pub fn four() -> Int { 4 }
pub fn first(x: Int) -> Int { let mut p = pair(x, 0); p = pair(x, 1); pair_first(p) }"#) ""
  let source := quoted "use counts::four;\nfn main() -> Int { four() + one!() + 2 }"
  let file ← s.write "main.vast" source
  let dep := #["--dep", s!"counts={s.path / "counts"}"]
  let exe := s.path / "program"
  success (← ((← cli).args (#["build", file.toString, "-o", exe.toString] ++ dep)).output)
  expect! (← ran (← (Command.new exe).output)) == exits 7
  s.writePackage "app" source "counts={path='../counts'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 7
  -- A call runs the code of the ordinary compiler, which accepts the body.
  let file ← s.write "main.vast" (source.replace "four" "first" |>.replace "first()" "first(4)")
  success (← ((← cli).args (#["build", file.toString, "-o", exe.toString] ++ dep)).output)
  expect! (← ran (← (Command.new exe).output)) == exits 7

/-- #1314, #1296. A module with macros or IO calls the functions of ordinary
modules as compiled code. The other declarations of such a module do not
disturb it, and naming one of them shows the declaration. -/
@[test] def a_declaration_that_cannot_be_called_leaves_the_functions_of_its_package : IO Unit := do
  let s ← Scratch.empty "ordinary package"
  s.writePackage "loops" (r#"pub fn four() -> Int { 4 }
pub fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i }
pub fn twice(f: Fn<Int, Int>) -> Int { f(f(0)) }
indexed finite Side { left; right; }
fn hidden() -> Int { 1 }
mod inner { pub fn at_zero(f: Fn<Int, Int>) -> Int { f(0) } pub fn three() -> Int { 3 } }
pub use bridge as alias;
pub use inner::at_zero as bridge;
pub use far as near;
pub use inner::three as far;"#) ""
  s.writePackage "wrap" "pub use loops::count;\nuse loops::four;\npub fn five() -> Int { four() + 1 }"
    "loops={path='../loops'}"
  let dep := #["--dep", s!"loops={s.path / "loops"}", "--dep", s!"wrap={s.path / "wrap"}"]
  let exe := s.path / "program"
  let program := fun (source : String) => do
    let file ← s.write "main.vast" (quoted source)
    success (← ((← cli).args (#["check", file.toString] ++ dep)).output)
    success (← ((← cli).args (#["build", file.toString, "-o", exe.toString] ++ dep)).output)
    ran (← (Command.new exe).output)
  expect! (← program "fn main() -> Int { one!() + 6 }") == exits 7
  expect! (← program "use loops::four;\nuse wrap::five;\nfn main() -> Int { four() + five() + one!() }") == exits 10
  expect! (← program "fn main() -> Int { loops::count(40) + one!() }") == exits 41
  -- A public import of an ordinary module forwards the function, and a
  -- private import and a private function stay in their module.
  expect! (← program "fn main() -> Int { wrap::count(3) + wrap::five() + one!() }") == exits 9
  -- An import of an ordinary module before the import that it names: the
  -- chain to a function resolves, and the chain to a declaration that
  -- cannot be called is dropped without an error for the programs above.
  expect! (← program "fn main() -> Int { loops::near() + one!() }") == exits 4
  for (path, name, line) in #[("loops::twice", "twice", 3), ("loops::Side", "Side", 4)] do
    let file ← s.write "main.vast" (quoted s!"use {path};\nfn main() -> Int \{ one!() }")
    let error ← expectCode (← ((← cli).args (#["check", file.toString] ++ dep)).output) "E_NAME"
    expect! error.contains s!"'{path}' is not available in a function with macros or IO", error
    expect! error.contains s!"`{name}`" && error.contains s!"loops/main.vast:{line}:", error
  for (path, name) in #[("loops::hidden", "hidden"), ("wrap::four", "four")] do
    let file ← s.write "main.vast" (quoted s!"fn main() -> Int \{ {path}() + one!() }")
    let error ← expectCode (← ((← cli).args (#["check", file.toString] ++ dep)).output) "E_VISIBILITY"
    expect! error.contains s!"'{name}' is private", error
  -- An import that names nothing is unknown, with or without a use.
  let file ← s.write "main.vast" (quoted "use loops::nothing;\nfn main() -> Int { one!() }")
  let error ← expectCode (← ((← cli).args #["check", file.toString, "--dep", s!"loops={s.path / "loops"}"]).output) "E_NAME"
  expect! error.contains "unknown name 'loops::nothing'", error
  let file ← s.write "main.vast" (quoted "use loops::alias;\nfn main() -> Int { one!() }")
  let error ← expectCode (← ((← cli).args #["check", file.toString, "--dep", s!"loops={s.path / "loops"}"]).output) "E_NAME"
  expect! error.contains "unknown name 'loops::alias'", error
  s.writePackage "app" (quoted "use loops::count;\nfn main() -> Int { count(4) + one!() }") "loops={path='../loops'}"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 5

/-- Each type that both routes represent crosses a call in both directions. -/
@[test] def every_type_of_both_grammars_crosses_a_call_of_an_ordinary_function : IO Unit := do
  let s ← Scratch.empty "crossing types"
  let monad := ((← root) / "monad").toString.quote
  s.writePackage "values" (r#"use monad::float;
pub fn sum(a: Int, n: Nat) -> Int { let mut t = a; let mut i = 0; while i < 3 { t = t + int(n); i = i + 1; } t }
pub fn size(n: Nat) -> Nat { n + 1 }
pub fn both(a: Bool, n: Nat) -> Bool { a && n > 2 }
pub fn nothing(a: Bool) -> Unit { () }
pub fn unit_in(u: Unit, n: Int) -> Int { n + 1 }
pub fn swap(p: Pair<Int>) -> Pair<Int> { pair(pair_second(p), pair_first(p)) }
pub fn grow(p: Pair<Nat>) -> Pair<Nat> { pair(pair_first(p) + 1, pair_second(p) + 2) }
pub fn half(x: F64<RR>) -> F64<RR> { float NativeFast { x / 2.0 } }
pub fn times(x: F32<RR>, y: F32<RR>) -> F32<RR> { float NativeFast { x * y } }
pub fn turn(z: F64<CC>) -> F64<CC> { float NativeFast { z * complex(0.0, 1.0) } }
pub fn turn32(z: F32<CC>) -> F32<CC> { float NativeFast { z * complex(0.0, 1.0) } }
pub fn floor_of(x: F64<RR>) -> Int { float NativeFast { floor_int(x) } }"#) s!"monad=\{path={monad}}"
  s.writePackage "app" (printing (r#"float NativeFast {
  let p = swap(pair(1, 2));
  let three: Nat = 3;
  let four: Nat = 4;
  let q = grow(pair(three, four));
  let u = nothing(true);
  let z = turn(complex(3.0, 4.0));
  let w = turn32(complex(1.0, 2.0));
  println!("{} {} {} {}", sum(-5, 4), size(6), both(true, 3), both(true, 1));
  println!("{} {} {} {}", pair_first(p), pair_second(p), pair_first(q), pair_second(q));
  println!("{} {}", unit_in(u, 8), floor_of(half(9.0)));
  println!("{} {}", floor_int(real_part(z)), floor_int(imag_part(z)));
  println!("{} {} {}", floor_int(times(1.5, 4.0)), floor_int(real_part(w)), floor_int(imag_part(w)));
}"#) |>.replace "use monad::io::println;" "use monad::io::println;\nuse monad::float;\nuse values::sum;\nuse values::size;\nuse values::both;\nuse values::nothing;\nuse values::unit_in;\nuse values::swap;\nuse values::grow;\nuse values::half;\nuse values::times;\nuse values::turn;\nuse values::turn32;\nuse values::floor_of;")
    s!"monad=\{path={monad}}\nvalues=\{path='../values'}"
  let run ← s.checkBuildAndRun "app/Vastitas.toml"
  expect! run == { exits 0 with stdout := "7 7 true false\n2 1 4 6\n9 4\n-4 3\n6 -2 1\n" }, s!"{repr run}"

/-- #1314. The loops of the ordinary grammar are in another module of the
package of a program with IO. A file that names a function of a file with
macros or IO takes that grammar, and the others keep theirs. -/
@[test] def a_module_with_io_calls_the_loops_of_another_module_of_its_package : IO Unit := do
  let s ← Scratch.empty "package modules"
  let monad := ((← root) / "monad").toString.quote
  let manifest := s!"[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nmonad=\{path={monad}}\n"
  discard <| s.write "app/Vastitas.toml" manifest
  discard <| s.write "app/main.vast" ("mod work;\nmod text;\nmod deep;\n" ++
    printing "println!(\"{} {} {}\", work::count(5), text::label(work::count(2)), deep::inner::last(3));" ++
    "fn twice(n: Int) -> Int { n * 2 }\n" ++ quoted "fn loud(n: Int) -> Int { n + one!() }\n")
  discard <| s.write "app/work.vast" (r#"pub fn count(n: Int) -> Int {
  let mut i = 0;
  while i < n { i = i + 1; }
  loop { if i < 2 * n { i = i + 1; } else { break; } }
  i
}"#)
  -- `twice` of the root has no macro and no IO. The file that names it
  -- stays ordinary.
  discard <| s.write "app/text.vast" "pub fn label(n: Int) -> Int { super::twice(n) + 1 }\n"
  discard <| s.write "app/deep.vast" "pub mod inner;\n"
  discard <| s.write "app/deep/inner.vast" "pub fn last(n: Int) -> Int { let mut k = n; while k < 10 { k = k + 2; } k }\n"
  let run ← s.checkBuildAndRun "app/Vastitas.toml"
  expect! run == { exits 0 with stdout := "10 9 11\n" }, s!"{repr run}"
  expect! (← tokenModules (← s.command "check" "app/Vastitas.toml") "app") == #[""]
  -- The kernel takes the child of a module with IO from its ordinary table.
  -- Without that table it has no function of that module.
  let wire ← capturedWire (← s.command "check" "app/Vastitas.toml") 10
  expect! (← kernel wire "check")["ok"] == true
  let bad ← parseBytes (← checkedReplace wire.compress "\"name\":\"count\"" "\"name\":\"other\"").toUTF8
  expect! (← kernel bad "check")["ok"] == false
  -- A function with a loop calls `twice` of the root.
  discard <| s.write "app/work.vast"
    "pub fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i + super::twice(i) }\n"
  let run ← s.checkBuildAndRun "app/Vastitas.toml"
  expect! run == { exits 0 with stdout := "15 13 11\n" }, s!"{repr run}"
  -- `loud` of the root has a macro. A function that names it is a function
  -- with macros or IO too, and such a function has no loop.
  discard <| s.write "app/work.vast"
    "pub fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i + super::loud(i) }\n"
  let error ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
  expect! error.contains "work.vast:1:" && error.contains "a function with macros or IO has no `while`", error
  expect! error.contains "`count` is read as a function with macros or IO because it names `super::loud`", error
  -- Without the loop the function calls `loud`.
  discard <| s.write "app/work.vast" "pub fn count(n: Int) -> Int { n + super::loud(n) }\n"
  let run ← s.checkBuildAndRun "app/Vastitas.toml"
  expect! run == { exits 0 with stdout := "11 11 11\n" }, s!"{repr run}"

/-- #1296. A program with `println!` uses the indexed geometry of another
module, and the runtime of the primitives beside the stream runtime. -/
@[test] def a_module_with_io_calls_a_function_over_indexed_geometry : IO Unit := do
  let s ← Scratch.empty "geometry and IO"
  let path := fun (name : String) => do return ((← root) / name).toString.quote
  let manifest := fun (name dependencies : String) =>
    s!"[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}\n"
  let geometry := r#"use std::geometry::smooth::affine::Smooth;
use std::geometry::smooth::affine::Cotangent;
use std::geometry::smooth::affine::Line;
use std::geometry::smooth::affine::line_at;
use std::differential::differential;
indexed morphism square: Smooth<Line, Line> = pullback(t -> t^2);
indexed primitive dt = fiber_component(Cotangent, Line, t);
pub fn slope(x: Int) -> Int { pair_first(dt(differential(square(), line_at(x)))) }"#
  let libraries := s!"monad=\{path={← path "monad"}}\nstd=\{path={← path "stdlib"}}"
  discard <| s.write "app/Vastitas.toml" (manifest "app" libraries)
  discard <| s.write "app/geo.vast" geometry
  discard <| s.write "app/main.vast" ("mod geo;\n" ++ printing "println!(\"{}\", geo::slope(3));")
  let run ← s.checkBuildAndRun "app/Vastitas.toml"
  expect! run == { exits 0 with stdout := "6\n" }, s!"{repr run}"
  let record ← nativeBuildRecord (s.path / "program")
  expect! record["runtime"]["parts"] == Json.arr #["exact", "primitive", "stdio"], record["runtime"].compress
  expect! (record["llvm"]["callees"].getStr?.toOption.getD "").contains "; public app::geo::slope"
  -- The same declarations in a package of their own.
  discard <| s.write "shapes/Vastitas.toml" (manifest "shapes" s!"std=\{path={← path "stdlib"}}")
  discard <| s.write "shapes/main.vast" geometry
  discard <| s.write "user/Vastitas.toml" (manifest "user" (libraries ++ "\nshapes={path='../shapes'}"))
  discard <| s.write "user/main.vast" (printing "println!(\"{}\", shapes::slope(4));")
  let run ← s.checkBuildAndRun "user/Vastitas.toml"
  expect! run == { exits 0 with stdout := "8\n" }, s!"{repr run}"

/-- A file takes the grammar of macros and IO when one of its paths leads to
a declaration of a module with them, through the modules of the package and
of its dependencies. A path to an ordinary module changes nothing, also
where a module with macros or IO imports the same function. -/
@[test] def the_grammar_of_a_file_follows_the_modules_that_its_paths_reach : IO Unit := do
  let s ← Scratch.empty "paths"
  let monad := ((← root) / "monad").toString.quote
  let manifest := fun (name dependencies : String) =>
    s!"[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}\n"
  let one := "macro one() -> expr { quote { 1 } }\n"
  let count := "pub fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i }\n"
  -- The root imports `count` of an ordinary module. Another ordinary module
  -- with a function parameter names the same function and stays ordinary.
  discard <| s.write "app/Vastitas.toml" (manifest "app" s!"monad=\{path={monad}}")
  discard <| s.write "app/main.vast" ("mod a;\nmod b;\nmod c;\nuse a::count;\n" ++
    printing "println!(\"{} {} {}\", count(3), b::go(), c::next(1));")
  discard <| s.write "app/a.vast" count
  discard <| s.write "app/b.vast" ("fn twice(f: Fn<(Int), Int>) -> Int { f(f(0)) }\nfn inc(x: Int) -> Int { x + 1 }\n" ++
    "pub fn go() -> Int { twice(inc) + super::a::count(2) }\n")
  discard <| s.write "app/c.vast" "use super::a;\npub fn next(n: Int) -> Int { a::count(n) + super::a::count(1) }\n"
  let run ← s.checkBuildAndRun "app/Vastitas.toml"
  expect! run == { exits 0 with stdout := "3 4 2\n" }, s!"{repr run}"
  expect! (← tokenModules (← s.command "check" "app/Vastitas.toml") "app") == #[""]
  -- A dependency whose root has a macro and whose child is ordinary. A file
  -- with a loop calls the child and stays ordinary. A file that calls the
  -- function of the root takes the grammar of the root.
  discard <| s.write "dep/Vastitas.toml" (manifest "dep" "")
  discard <| s.write "dep/main.vast" ("pub mod work;\n" ++ one ++ "pub fn unit() -> Int { one!() }\n")
  discard <| s.write "dep/work.vast" count
  let looping := "fn main() -> Int { let mut i = 0; while i < 2 { i = i + 1; } dep::work::count(i) }\n"
  discard <| s.write "user/Vastitas.toml" (manifest "user" "dep={path='../dep'}")
  discard <| s.write "user/main.vast" ("mod far;\n" ++ looping)
  discard <| s.write "user/far.vast" "use dep::unit;\npub fn two() -> Int { unit() + dep::unit() }\n"
  expect! (← s.checkBuildAndRun "user/Vastitas.toml") == exits 2
  expect! (← tokenModules (← s.command "check" "user/Vastitas.toml") "user") == #["far"]
  let dep := #["--dep", s!"dep={s.path / "dep"}"]
  let exe := s.path / "single"
  for (source, status) in #[(looping, 2), ("fn main() -> Int { dep::unit() + 4 }\n", 5),
      ("use dep::unit as u;\nfn main() -> Int { u() + 5 }\n", 6),
      -- An import of a whole dependency leads to its modules in both grammars.
      ("use dep as d;\nfn main() -> Int { d::unit() + 6 }\n", 7),
      ("use dep as d;\n" ++ one ++ "fn main() -> Int { d::unit() + d::work::count(6) + one!() }\n", 8)] do
    let file ← s.write "single.vast" source
    success (← ((← cli).args (#["build", file.toString, "-o", exe.toString] ++ dep)).output)
    expect! (← ran (← (Command.new exe).output)) == exits status, source
  -- A root with only `mod` items, and one with an indexed declaration, stay
  -- ordinary beside a module with a macro. The files that name the function
  -- of that module take its grammar, directly or through an import.
  discard <| s.write "lib/Vastitas.toml" (manifest "lib" "")
  discard <| s.write "lib/main.vast" "pub mod tools;\npub mod direct;\npub mod imported;\npub mod loops;\npub indexed finite Side { left; right; }\n"
  discard <| s.write "lib/tools.vast" (one ++ "pub fn unit() -> Int { one!() }\n")
  discard <| s.write "lib/direct.vast" "pub fn two() -> Int { super::tools::unit() + 1 }\n"
  discard <| s.write "lib/imported.vast" "use super::tools;\npub fn three() -> Int { tools::unit() + 2 }\n"
  discard <| s.write "lib/loops.vast" count
  success (← s.checkManifest "lib/Vastitas.toml")
  expect! (← tokenModules (← s.command "check" "lib/Vastitas.toml") "lib") == #["direct", "imported", "tools"]
  let file ← s.write "single.vast" (one ++ "fn main() -> Int { lib::direct::two() + lib::imported::three() + lib::loops::count(4) + one!() }\n")
  success (← ((← cli).args #["build", file.toString, "-o", exe.toString, "--dep", s!"lib={s.path / "lib"}"]).output)
  expect! (← ran (← (Command.new exe).output)) == exits 10
  -- A path through an import of a module, in another module of the package
  -- or of a dependency, leads to the module that the import names.
  discard <| s.write "alias/Vastitas.toml" (manifest "alias" "")
  discard <| s.write "alias/main.vast" "pub mod helper;\npub mod bridge;\npub mod caller;\n"
  discard <| s.write "alias/helper.vast" (one ++ "pub fn f() -> Int { one!() }\n")
  discard <| s.write "alias/bridge.vast" "pub use super::helper as h;\n"
  discard <| s.write "alias/caller.vast" "pub fn go() -> Int { super::bridge::h::f() + 1 }\n"
  success (← s.checkManifest "alias/Vastitas.toml")
  expect! (← tokenModules (← s.command "check" "alias/Vastitas.toml") "alias") == #["caller", "helper"]
  discard <| s.write "outer/Vastitas.toml" (manifest "outer" "alias={path='../alias'}")
  discard <| s.write "outer/main.vast" "pub use alias::bridge as b;\npub use alias as whole;\n"
  for (source, status) in #[("fn main() -> Int { outer::b::h::f() + outer::whole::caller::go() }\n", 3),
      (one ++ "fn main() -> Int { outer::b::h::f() + outer::whole::caller::go() + one!() }\n", 4)] do
    let file ← s.write "single.vast" source
    success (← ((← cli).args #["build", file.toString, "-o", exe.toString, "--dep", s!"outer={s.path / "outer"}"]).output)
    expect! (← ran (← (Command.new exe).output)) == exits status, source
  -- The grammar passes along a chain of files, in either order of the files.
  for backward in #[false, true] do
    let size := 40
    let order := if backward then (List.range size).reverse else List.range size
    discard <| s.write "chain/Vastitas.toml" (manifest "chain" "")
    discard <| s.write "chain/main.vast" (String.join (order.map (s!"mod m{·};\n")) ++ "fn main() -> Int { m0::f(0) }\n")
    for i in [:size] do
      discard <| s.write s!"chain/m{i}.vast" (if i + 1 == size then one ++ "pub fn f(n: Int) -> Int { n + one!() }\n"
        else s!"pub fn f(n: Int) -> Int \{ super::m{i + 1}::f(n) + 1 }\n")
    expect! (← s.checkBuildAndRun "chain/Vastitas.toml") == exits size
    expect! (← tokenModules (← s.command "check" "chain/Vastitas.toml") "chain").size == size + 1

/-- The preview prints one module. For a program with a second module it
prints the module of the entry, which declares the called functions, and
names the other module on standard error. -/
@[test] def the_preview_of_a_program_with_a_second_module_is_one_module : IO Unit := do
  let s ← Scratch.empty "preview of two modules"
  s.writePackage "work" "pub fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i }" ""
  let target := #["--llvm-preview", "--target-triple", "aarch64-apple-darwin", "--data-layout", "e-m:o-i64:64-n32:64-S128"]
  for (source, second) in #[(quoted "fn main() -> Int { work::count(3) + one!() }", true),
      (quoted "fn main() -> Int { one!() }", false)] do
    let file ← s.write "main.vast" source
    let out ← ((← cli).args (#["check", file.toString, "--dep", s!"work={s.path / "work"}"] ++ target)).output
    success out
    expect! (out.out.splitOn "target triple = ").length == 2, source
    expect! out.out.contains "declare ptr @vq_f" == second, source
    expect! out.err.contains "a second LLVM module" == second, out.err

/-- A public import of an ordinary module can pass on a public function
through a private import of the same module, as for an ordinary caller. A
note about a module with macros or IO names only a declaration that the
module with the unknown name could mean. -/
@[test] def imports_and_notes_follow_the_declarations_of_the_ordinary_modules : IO Unit := do
  let s ← Scratch.empty "imports and notes"
  let manifest := fun (name dependencies : String) =>
    s!"[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}\n"
  discard <| s.write "dep/Vastitas.toml" (manifest "dep" "")
  discard <| s.write "dep/main.vast" "mod inner;\nuse inner::g;\npub use self::g as g2;\npub fn shown() -> Int { g() }\n"
  discard <| s.write "dep/inner.vast" "pub fn g() -> Int { 2 }\n"
  let dep := #["--dep", s!"dep={s.path / "dep"}"]
  let exe := s.path / "program"
  for source in #["fn main() -> Int { dep::g2() + dep::shown() + 1 }", quoted "fn main() -> Int { dep::g2() + dep::shown() + one!() }"] do
    let file ← s.write "main.vast" source
    success (← ((← cli).args (#["build", file.toString, "-o", exe.toString] ++ dep)).output)
    expect! (← ran (← (Command.new exe).output)) == exits 5, source
  -- A public import of a whole dependency leads both callers to its
  -- functions, and a private one stays in its module.
  discard <| s.write "mid/Vastitas.toml" (manifest "mid" "dep={path='../dep'}")
  discard <| s.write "mid/main.vast" "pub use dep as p;\nuse dep as q;\npub fn two() -> Int { p::shown() + q::g2() }\n"
  let mid := #["--dep", s!"mid={s.path / "mid"}"]
  for source in #["fn main() -> Int { mid::p::g2() + mid::two() + 1 }", quoted "fn main() -> Int { mid::p::g2() + mid::two() + one!() }"] do
    let file ← s.write "main.vast" source
    success (← ((← cli).args (#["build", file.toString, "-o", exe.toString] ++ mid)).output)
    expect! (← ran (← (Command.new exe).output)) == exits 7, source
  for source in #["fn main() -> Int { mid::q::g2() }", quoted "fn main() -> Int { mid::q::g2() + one!() }"] do
    let file ← s.write "main.vast" source
    discard <| expectCode (← ((← cli).args (#["check", file.toString] ++ mid)).output) "E_VISIBILITY"
  -- `other` has a private function with a macro, and a public one. `plain`
  -- is ordinary, and `via` passes `other` on. A note names the declaration
  -- that the path means, also through an import of another package.
  discard <| s.write "other/Vastitas.toml" (manifest "other" "")
  discard <| s.write "other/main.vast" (quoted "fn helper(n: Int) -> Int { n + one!() }\npub fn open_helper(n: Int) -> Int { n + one!() }\n")
  discard <| s.write "plain/Vastitas.toml" (manifest "plain" "")
  discard <| s.write "plain/main.vast" "pub fn nothing() -> Int { 0 }\n"
  discard <| s.write "via/Vastitas.toml" (manifest "via" "other={path='../other'}")
  discard <| s.write "via/main.vast" "pub use other as o;\n"
  discard <| s.write "app/Vastitas.toml" (manifest "app" "other={path='../other'}\nplain={path='../plain'}\nvia={path='../via'}")
  -- A private function with a macro is private, as an ordinary one is.
  for (path, noted, absent) in #[("other::open_helper", true, "E_NAME"), ("via::o::open_helper", true, "E_NAME"),
      ("other::helper", false, "E_VISIBILITY"), ("other::absent", false, "E_NAME"),
      ("plain::open_helper", false, "E_NAME"), ("open_helper", false, "E_NAME")] do
    -- A file with a declaration that is no function is ordinary.
    discard <| s.write "app/main.vast" s!"indexed finite Side \{ left; right; }\nfn main() -> Int \{ {path}(1) }\n"
    let error ← expectCode (← s.checkManifest "app/Vastitas.toml") absent
    expect! error.contains "`open_helper` is a function with macros or IO" == noted, s!"{path}: {error}"
    -- A function that names a function with macros or IO is one too. It has
    -- no loop, and the note shows the name that makes it one.
    discard <| s.write "app/main.vast" s!"fn main() -> Int \{ let mut i = 0; while i < 2 \{ i = i + {path}(1); } i }\n"
    let error ← expectCode (← s.checkManifest "app/Vastitas.toml") (if noted then "E_UNSUPPORTED" else absent)
    expect! error.contains s!"`main` is read as a function with macros or IO because it names `{path}`" == noted,
      s!"{path}: {error}"
  discard <| s.write "app/main.vast" ("use other::open_helper;\n" ++
    "fn main() -> Int { let mut i = 0; while i < 2 { i = i + open_helper(1); } i }\n")
  let error ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
  expect! error.contains "because it names `open_helper`", error
  discard <| s.write "app/main.vast" ("use other::open_helper;\nindexed finite Side { left; right; }\n" ++
    "fn main() -> Int { open_helper(1) }\n")
  let error ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_NAME"
  expect! error.contains "`open_helper` is a function with macros or IO", error

/-- A file keeps its meaning when it takes the grammar of macros and IO: a
public import over a private one, an import of the module itself or of its
parent, and the name of a dependency as a declaration are read alike. A
single file with an inline module stays ordinary. A chain of imports beyond
the limit of the index is reported at the path that needs it. -/
@[test] def a_file_keeps_its_imports_in_both_grammars : IO Unit := do
  let s ← Scratch.empty "imports in both grammars"
  let manifest := fun (name dependencies : String) =>
    s!"[package]\nedition = \"2026\"\nname='{name}'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\n{dependencies}\n"
  let one := "macro one() -> expr { quote { 1 } }\n"
  let exe := s.path / "program"
  let builds := fun (source : String) (dependency : String) (status : Nat) => do
    let file ← s.write "main.vast" source
    success (← ((← cli).args #["build", file.toString, "-o", exe.toString, "--dep",
      s!"{dependency}={s.path / dependency}"]).output)
    expect! (← ran (← (Command.new exe).output)) == exits status, source
  let fails := fun (source : String) (dependency : String) (code : String) => do
    let file ← s.write "main.vast" source
    expectCode (← ((← cli).args #["check", file.toString, "--dep", s!"{dependency}={s.path / dependency}"]).output) code
  discard <| s.write "dep/Vastitas.toml" (manifest "dep" "")
  discard <| s.write "dep/main.vast" ("pub mod work;\n" ++ one ++ "pub fn unit() -> Int { one!() }\nfn hidden() -> Int { one!() }\n" ++
    "use unit as inner;\npub use inner as outer;\n")
  discard <| s.write "dep/work.vast" "pub fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i }\n"
  builds (quoted "fn main() -> Int { dep::outer() + one!() }") "dep" 2
  -- `x` is ordinary first. Then it names a function of `dep` and takes its grammar.
  discard <| s.write "lib/Vastitas.toml" (manifest "lib" "dep={path='../dep'}")
  discard <| s.write "lib/main.vast" "pub mod x;\nmod inner;\npub use self as me;\npub fn base() -> Int { 5 }\n"
  discard <| s.write "lib/inner.vast" "pub fn g() -> Int { 2 }\n"
  for extra in #["", "pub fn three() -> Int { dep::unit() + g() }\n"] do
    discard <| s.write "lib/x.vast" ("use super::inner::g;\npub use self::g as g2;\nuse super as up;\npub use self as here;\n" ++
      "pub fn seven() -> Int { up::base() + here::g2() }\n" ++ extra)
    expect! (← tokenModules (← s.command "check" "lib/Vastitas.toml") "lib") == (if extra.isEmpty then #[] else #["x"])
    let sum := "lib::x::g2() + lib::x::seven() + lib::me::base() + lib::x::here::g2()"
    builds s!"fn main() -> Int \{ {sum} }" "lib" 16
    builds (quoted s!"fn main() -> Int \{ {sum} + one!() - 1 }") "lib" 16
  -- A public import of a private function is refused in both grammars.
  discard <| s.write "lib/x.vast" "fn secret() -> Int { 1 }\npub use self::secret as shown;\n"
  discard <| expectCode (← s.checkManifest "lib/Vastitas.toml") "E_VISIBILITY"
  discard <| s.write "lib/x.vast" (one ++ "fn secret() -> Int { one!() }\npub use self::secret as shown;\n")
  discard <| expectCode (← s.checkManifest "lib/Vastitas.toml") "E_VISIBILITY"
  -- The name of a dependency is a declaration of each module.
  for source in #["fn dep() -> Int { 1 }\nfn main() -> Int { dep() }", quoted "fn dep() -> Int { one!() }\nfn main() -> Int { dep() }",
      quoted "use dep;\nfn main() -> Int { one!() }"] do
    let error ← fails source "dep" "E_DUPLICATE"
    expect! error.contains "already the name of a dependency alias", error
  -- A single file with an inline module stays ordinary, whatever its imports.
  let error ← fails "mod x { pub fn seven() -> Int { 7 } }\nfn main() -> Int { dep::unit() + x::seven() }\n" "dep" "E_NAME"
  expect! error.contains "`unit` is a function with macros or IO", error
  let z := "mod z { use dep as d; pub fn one() -> Int { d::work::count(1) } }\n"
  let others := "mod y { pub fn unit() -> Int { 7 } }\nmod x { use super::y as d; pub fn f() -> Int { d::unit() } }\n"
  for modules in #[z ++ others, others ++ z] do
    builds (modules ++ "fn main() -> Int { x::f() + z::one() }\n") "dep" 8
  -- Eight `use` items inside one another are followed, and nine are not.
  let chain := fun (n : Nat) => "use dep as d1;\n" ++ String.join ((List.range (n - 1)).map fun i => s!"use d{i + 1} as d{i + 2};\n")
  builds (chain 8 ++ "fn main() -> Int { d8::unit() + 4 }\n") "dep" 5
  let error ← fails (chain 9 ++ "fn main() -> Int { d9::unit() + 4 }\n") "dep" "E_NAME"
  expect! error.contains "`unit` is a function with macros or IO", error
  -- The index follows 64 imports of an ordinary module. A longer chain is
  -- open for a module with macros or IO, and the ordinary caller has it.
  discard <| s.write "long/Vastitas.toml" (manifest "long" "")
  discard <| s.write "long/main.vast" (String.join ((List.range 64).map fun i => s!"pub use a{i + 1} as a{i};\n") ++
    "pub use f as a64;\npub fn f() -> Int { 3 }\n")
  builds "fn main() -> Int { long::a0() + 1 }" "long" 4
  builds (quoted "fn main() -> Int { long::a1() + one!() }") "long" 4
  let error ← fails (quoted "fn main() -> Int { long::a0() + one!() }") "long" "E_CYCLE"
  expect! error.contains "cyclic or overlong import chain", error

/-- The driver takes the second module only from the answer for a program
with the stream runtime, as complete ASCII text. A changed answer installs
no program. -/
@[test] def the_driver_refuses_a_changed_second_module : IO Unit := do
  let s ← Scratch.empty "second module"
  let monad := ((← root) / "monad").toString.quote
  let manifest := s!"[package]\nedition = \"2026\"\nname='app'\nversion='0.1.0'\nroot='main.vast'\n[dependencies]\nmonad=\{path={monad}}\n"
  discard <| s.write "app/Vastitas.toml" manifest
  discard <| s.write "app/main.vast" ("mod work;\n" ++ printing "println!(\"{}\", work::count(5));")
  discard <| s.write "app/work.vast" "pub fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i }\n"
  s.writePackage "plain" "fn main() -> Int { 7 }" ""
  -- A kernel that answers as the built kernel does, with the `llvm` object
  -- of the answer changed by the Python statement of `CHANGE`.
  discard <| s.write "change.py" ("import json, os, sys\nr = json.load(sys.stdin)\nm = r.get('llvm')\n" ++
    "if m is not None:\n    exec(os.environ['CHANGE'])\njson.dump(r, sys.stdout)\n")
  let stub := s.path / "kernel"
  executable stub s!"#!/bin/sh\n\"{← kernelPath}\" \"$@\" | python3 \"$(dirname \"$0\")/change.py\"\n"
  let build := fun (package change : String) => do
    let command := ((← s.command "build" s!"{package}/Vastitas.toml").args #["-o", "program"])
    ((command.env "VASTITAS_KERNEL" stub).env "CHANGE" change).output
  let program := s.path / "program"
  success (← build "app" "pass")
  expect! (← ran (← (Command.new program).output)) == { exits 0 with stdout := "5\n" }
  IO.FS.removeFile program
  for (package, change, expected) in #[
      ("app", "m['callees'] = chr(233)", "E_PROTOCOL: missing or invalid complete LLVM text"),
      ("app", "m['callees'] = ''", "E_PROTOCOL: missing or invalid complete LLVM text"),
      ("app", "m['callees'] = 1", "E_PROTOCOL: incompatible LLVM checker response"),
      ("app", "del m['callees']", "E_BUILD: LLVM native link failed"),
      ("plain", "m['callees'] = m['ir']", "E_PROTOCOL: incompatible LLVM checker response")] do
    let output ← build package change
    expect! !output.success, s!"accepted {package} with {change}"
    expect! output.err.startsWith expected, s!"{change}: {output.err}"
    expect! !(← program.pathExists), s!"{change} installed a program"

@[test] def missing_forms_of_the_macro_grammar_name_a_replacement : IO Unit := do
  let dep ← monad
  for word in #["while true", "loop"] do
    fails (printing ("let mut i = 0; " ++ word ++ " { println!(\"{}\", i); break; }")) "E_UNSUPPORTED"
      "write `for _ in 0..bound { if done { break; } … }`" dep
  fails (printing "let x = 1; println!(\"{}\", x ==);") "E_PARSE" "4:29: E_PARSE: expected an expression after '=='" dep
  fails (printing "let x = 1; println!(\"{}\", match x { 1 => 2, _ => 3 });") "E_UNSUPPORTED"
    "a pattern cannot be a number or a string" dep
  fails (printing "println!(1);") "E_FORMAT" "expected a format literal" dep
  for (call, name) in #[("floor_int(2.5)", "floor_int"), ("f64_of_int(2)", "f64_of_int"), ("f32_of_int(2)", "f32_of_int")] do
    fails (printing s!"let k = {call};") "E_OPERATOR" s!"`{name}` needs a `float NativeFast" dep
    fails ("use monad::float;\nfn main() -> Int { let k = " ++ call ++ "; 0 }") "E_OPERATOR"
      s!"`{name}` belongs to `monad::float`" dep
  for type in #["&Vec<Int>", "&mut Vec<Int>"] do
    fails (quoted s!"fn head(xs: {type}) -> Int \{ 0 }\nfn main() -> Int \{ 0 }") "E_TYPE"
      "a function takes a vector by value; write `Vec<Int>`"

end Vastitas.Test.MacroGrammar
