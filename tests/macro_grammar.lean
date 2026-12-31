import tests.common

/-! Source files that use macros or IO have a grammar of their own. A file
without them must not enter it by accident, and both grammars must read the
same text alike. -/
namespace Vastitas.Test.MacroGrammar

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
  s.writePackage "tools" "pub fn answer() -> Int { 42 }\npub macro one() -> expr { quote { 1 } }" ""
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
  -- A manifest reads the same text. Its dependency exports a macro, which
  -- selects the other grammar in both forms.
  let first ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
  let second ← expectCode (← ((← cli).args #["check", whole.toString, "--dep",
    s!"tools={s.path / "tools"}"]).output) "E_UNSUPPORTED"
  expect! first.contains "`while`" && second.contains "`while`"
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
  -- A call needs the function, and the error is at its body.
  let file ← s.write "main.vast" (source.replace "four" "first" |>.replace "first()" "first(4)")
  let error ← expectCode (← ((← cli).args (#["check", file.toString] ++ dep)).output) "E_TYPE"
  expect! error.contains "counts/main.vast:3:", error

@[test] def an_import_from_a_package_outside_the_grammar_names_the_declaration : IO Unit := do
  for (declaration, name) in #[
      ("pub fn count(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } i }", "count"),
      ("pub fn twice(f: Fn<Int, Int>) -> Int { f(f(0)) }", "twice")] do
    let s ← Scratch.empty "outside package"
    s.writePackage "loops" ("pub fn four() -> Int { 4 }\n" ++ declaration) ""
    s.writePackage "wrap" "use loops::four;\npub fn five() -> Int { four() + 1 }" "loops={path='../loops'}"
    let dep := #["--dep", s!"loops={s.path / "loops"}", "--dep", s!"wrap={s.path / "wrap"}"]
    -- The packages do not disturb a program that uses none of their names.
    let file ← s.write "main.vast" (quoted "fn main() -> Int { one!() + 6 }")
    success (← ((← cli).args (#["check", file.toString] ++ dep)).output)
    for path in #["loops::four", "wrap::five"] do
      let source := quoted s!"use {path};\nfn main() -> Int \{ one!() }"
      let file ← s.write "main.vast" source
      let error ← expectCode (← ((← cli).args (#["check", file.toString] ++ dep)).output) "E_NAME"
      expect! error.contains s!"'{path}' is not available in a macro or IO program", error
      expect! error.contains s!"`{name}`" && error.contains "loops/main.vast:2:", error
    s.writePackage "app" (quoted "use loops::four;\nfn main() -> Int { four() + one!() }") "loops={path='../loops'}"
    let error ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_NAME"
    expect! error.contains s!"`{name}`", error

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
