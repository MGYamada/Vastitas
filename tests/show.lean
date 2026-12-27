import tests.common

/-! The frontend and kernel check the two output forms independently.
Native tests compare both streams, statement order and the exit status. -/
namespace Vastitas.Test.Show

open Lean (Json toJson)
open System (FilePath)

def FILE : String := "show.vast"

def run (source : String) (expected : Run) : IO Unit := do
  native source #[] expected FILE

def reject (source : String) (code : String) : IO String := do
  let message ← Test.reject source code FILE
  expect! !message.contains "legacy_flat::", message
  return message

/-- The wire request that checking the flat program `source` sends, which must
use protocol `version`. -/
def flatWire (source : String) (version : Nat) : IO Json := do
  let scratch ← Scratch.empty "show wire"
  let path ← scratch.write FILE source
  let mut command ← cli
  command := command.arg "check" |>.arg path
  capturedWire command version

/-- The functions of the root module of a request. -/
def functions (wire : Place) : Place := wire["packages"][0]["modules"][0]["functions"]

partial def function (wire : Place) (name : String) : IO Place := do
  (← (← (functions wire).items).findM?
      (fun function => do return (← function["name"].get) == Json.str name)).must

@[test] def the_result_of_main_is_the_exit_status_modulo_256 : IO Unit := do
  for (result, status) in #[
    ("0", 0),
    ("42", 42),
    ("300", 44),
    ("0 - 1", 255),
    ("0 - 256", 0),
    ("255 + 256 * 1000000000000000000000000000000", 255)] do
    run
        s!"fn main() -> Int \{ {result} }" (exits status)

@[test] def a_resource_entry_returns_its_exit_status : IO Unit := do
  for (result, status) in #[("300", 44), ("0 - 1", 255)] do
    let scratch ← Scratch.empty "show resource"
    scratch.writePackage "app" s!"resource fn main() -> Int \{ value \{ {result} } }" ""
    expect! (← scratch.checkBuildAndRun "app/Vastitas.toml") == exits status

@[test] def unit_and_static_function_slots_build_with_or_without_unrelated_output : IO Unit := do
  for template in #["fn inc(x: Int) -> Int { x + 1 }
fn main() -> Int { let f = inc; @ let x = f(1); if x == 2 { 42 } else { 1 } }", "fn invoke(f: Fn<Int, Int>, x: Int) -> Int { f(x) }
fn keep(f: Fn<Int, Int>) -> Fn<Int, Int> { f }
fn main() -> Int {
    let increment: Fn<Int, Int> = fn(x: Int) -> Int { x + 1 };
    let result = invoke(keep(increment), 41);
    @
    result
}",
    "fn pick(x: Unit) -> Int { 42 }
fn main() -> Int { let u: Unit = (); @ pick(u) }"] do
    for (statement, stdout, stderr) in #[
      ("", "", ""),
      ("println!(7);", "7\n", ""),
      ("let seven = show!(7);", "", "7 = 7\n")] do
      let source := template.replace "@" statement
      let expected := fun () => { status := 42, stdout := stdout, stderr := stderr : Run }
      run
          source (expected ())
      let scratch ← Scratch.empty "output and erased values"
      scratch.writePackage "app" source ""
      expect! (← scratch.checkBuildAndRun "app/Vastitas.toml") == expected ()

@[test] def output_statements_print_beside_finite_values : IO Unit := do
  let scratch ← Scratch.empty "finite output"
  let manifest := "app/Vastitas.toml"
  let (category, _) ← ((← read "tests/fixtures/finite-chain.vast").splitOnce? "fn main").must
  let source := fun (statement : String) =>
    s!"{category}fn main() -> Int \{
    let product = finite::lookup::<C::composition>(C::rightId, C::up);
    {statement}
    if product == C::up \{ 0 } else \{ 1 }
}"
  for (statement, stdout, stderr) in #[
    ("", "", ""),
    ("println!(7);", "7\n", ""),
    ("let seven = show!(7);", "", "7 = 7\n"),
    ("println!(product == C::up);", "true\n", ""),
    ("let first = show!(7);\n    println!(first);", "7\n", "7 = 7\n")] do
    scratch.writePackage "app" (source statement) ""
    expect! (← scratch.checkBuildAndRun manifest) ==
          { status := 0, stdout := stdout, stderr := stderr : Run },
      statement
  -- Finite parameters, results and comparisons, with an output before them.
  for (helper, result) in #[
    ("fn keep(x: Bit<>) -> Bit<> { x }", "0"),
    ("fn equal(x: Bit<>, y: Bit<>) -> Bool { x == y }",
     "if equal(Bit::yes, Bit::yes) { 0 } else { 1 }")] do
    let text :=
        s!"indexed finite Bit \{ yes; no; }\n{helper}\nfn main() -> Int \{\n    println!(7);\n    {result}\n}"
    scratch.writePackage "app" text ""
    expect! (← scratch.checkBuildAndRun manifest) == { exits 0 with stdout := "7\n" }

@[test] def shown_values_print_once_in_order_and_are_used_later : IO Unit := do
  run
      "fn twice(x: Int) -> Int { x + x }
fn main() -> Int {
    let a = show!(twice(21));
    let n: Nat = show!(3 - 5);
    let b = show!(a < 50 && !(a == 43));
    let u = show!(());
    let p: Pair<Int> = show!(pair(a, -3));
    let q = show!(pair(n, n + 7));
    let total = show!(pair_first(p) + pair_second(p) + a);
    total - 81
}"
      (shows #["twice(21) = 42", "3 - 5 = 0", "a < 50 && !(a == 43) = true", "() = ()", "pair(a, -3) = (42, -3)", "pair(n, n + 7) = (0, 7)", "pair_first(p) + pair_second(p) + a = 81"])
  -- Evaluated once: a value used many times is written once, and the
  -- statements without `show!` write nothing. The result is still the
  -- exit status.
  run
      "fn main() -> Int {
    let x = show!(10 * 10 * 10);
    let y = x + x + x;
    let z = show!(y - x);
    z + x - 3000 + 300
}"
      { shows #["10 * 10 * 10 = 1000", "y - x = 2000"] with status := 44 }

@[test] def a_label_is_the_source_text_with_runs_of_whitespace_as_one_space : IO Unit := do
  run
      "fn add(a: Int, b: Int) -> Int { a + b }
fn main() -> Int {
    let shown = show!(  self::add(1,
            2)   +   3 );
    0
}"
      (shows #["self::add(1, 2) + 3 = 6"])

@[test] def shown_names_do_not_collide_with_generated_names : IO Unit := do
  -- The generated entry point binds Core symbols, never source names, and
  -- writes the label as a string literal.
  run
      "fn main() -> Int {
    let v_0 = 7;
    let status = show!(v_0 + 1);
    let toString = show!(status * 2);
    let pure = show!(toString - status);
    pure - 8
}"
      (shows #["v_0 + 1 = 8", "status * 2 = 16", "toString - status = 8"])

@[test] def show_stands_only_in_the_top_level_lets_of_main : IO Unit := do
  for source in #[
    "fn other() -> Int { let x = show!(1); x } fn main() -> Int { other() }",
    "fn main() -> Int { let x = { let y = show!(1); y }; x }",
    "fn main() -> Int { let x = if true { let y = show!(1); y } else { 0 }; x }",
    "fn main() -> Int { let f = fn(a: Int) -> Int { let b = show!(a); b }; f(1) }",
    "fn add(a: Int, b: Int) -> Int { a + b } fn main() -> Int { let x = self::add(show!(1), 2); x }",
    "fn main() -> Int { let x = show!(1) + 1; x }",
    "fn main() -> Int { let x = (show!(1)); x }",
    "fn main() -> Int { show!(1) }"] do
    let message ← reject source "E_UNSUPPORTED"
    expect! message.contains "`show!` is allowed only", message
  let message ← reject "fn main() -> Int { let x = dbg!(1); x }" "E_UNSUPPORTED"
  expect! message.contains "`dbg!` is not supported", message
  -- A function value and a value of a legacy geometric type are not shown.
  discard <| reject "fn main() -> Int { let f = show!(fn(a: Int) -> Int { a }); 0 }" "E_TYPE"
  let message ← reject "fn main() -> Int { let X = Affine(RationalBase, 2); let p = show!(origin(X)); 0 }"
      "E_TYPE"
  expect! message.contains "`show!` cannot display a value of type", message

/-- A flat unit has the legacy geometry with `show!` as without it, also from
a `--lib` input (#533): every flat request carries `legacy_geometry`, which
lifts the restriction of #836. -/
@[test] def show_stands_beside_legacy_geometry_in_flat_input : IO Unit := do
  let geometry := "fn carry(X: Scheme, p: Point<X, Base(RationalBase)>) -> Point<X, Base(RationalBase)> {
    apply(compose(id(X), id(X)), p)
}"
  let main := "fn main() -> Int {
    let X = Affine(RationalBase, 3);
    let q: Point<X, Base(RationalBase)> = carry(X, origin(X));
    let d = show!(dim(X));
    let n = show!(int(d) - 3);
    n
}"
  let shown := fun () => shows #["dim(X) = 3", "int(d) - 3 = 0"]
  native s!"{geometry}\n{main}" #[] (shown ()) FILE
  let library ← Scratch.empty "show geometry library"
  let path ← library.write "geometry.vast" geometry
  native main #[path] (shown ()) FILE
  let wire ← flatWire s!"{geometry}\n{main}" currentProtocol
  expect! wire["legacy_geometry"] == true, s!"{wire.compress}"

@[test] def show_is_refused_outside_the_entry_point_of_packages : IO Unit := do
  let scratch ← Scratch.empty "show packages"
  scratch.writePackage "dep" "pub fn value() -> Int { 1 }\nfn main() -> Int { let x = show!(1); x }"
      ""
  scratch.writePackage "app" "fn main() -> Int { let x = show!(dep::value()); 0 }"
      "dep = { path = '../dep' }"
  let output ← scratch.checkManifest "app/Vastitas.toml"
  let message ← expectCode output "E_UNSUPPORTED"
  expect! message.contains "dep/main.vast:2:", message
  for source in #[
    "mod inner { fn main() -> Int { let x = show!(1); x } }\nfn main() -> Int { 0 }",
    "resource fn main() -> Int { value { let x = show!(1); x } }",
    "mod inner { fn main() -> Int { println!(1); 0 } }\nfn main() -> Int { 0 }",
    "resource fn main() -> Int { value { println!(1); 0 } }",
    "resource fn main() -> Int { println!(1); value { 0 } }",
    "resource fn main() -> Int { let x = show!(1); value { 0 } }",
    "resource fn main() -> Int { let x: Int = show!(1); value { 0 } }",
    "resource fn main() -> Int { let x: Int = println!(1); value { 0 } }"] do
    let scratch ← Scratch.empty "show modules"
    scratch.writePackage "app" source ""
    discard <| expectCode (← scratch.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
  -- A package with the legacy geometry and no `[geometry_compat]` export
  -- cannot use `show!`: its request carries no `legacy_geometry`, the
  -- kernel rejects the legacy form, and the driver adds a note that names
  -- `show!` as the cause.
  let scratch ← Scratch.empty "show legacy package"
  scratch.writePackage "app"
      "fn main() -> Int {\n    let X = Affine(RationalBase, 2);\n    let n = show!(int(dim(X)));\n    0\n}" ""
  let message ← expectCode (← scratch.checkManifest "app/Vastitas.toml") "E_TYPE"
  expect! message.contains "main.vast:2:" &&
        message.contains
            "note: help: a package that uses `show!` or `println!` has the legacy geometry only with a `[geometry_compat]` export",
    message
  -- Without `show!` the same package checks.
  scratch.writePackage "app"
      "fn main() -> Int {\n    let X = Affine(RationalBase, 2);\n    int(dim(X)) - 2\n}" ""
  success (← scratch.checkManifest "app/Vastitas.toml")
  -- An object is no displayable value; the kernel names its type.
  let scratch ← Scratch.empty "show object"
  scratch.copySources ((← root) / "examples/packages/geometry/indexed") "app" #[]
  discard <| scratch.write "app/main.vast"
      (← checkedReplace (← read ((← root) / "examples/packages/geometry/indexed/main.vast"))
          "let packed = make(41);"
          "let object = show!(geo::affine(3));\n    let packed = make(41);")
  let message ← expectCode (← scratch.checkManifest "app/Vastitas.toml") "E_TYPE"
  expect! message.contains "`show!` cannot display a value of type", message

@[test] def show_adds_observations_to_the_flat_request_and_check_is_unchanged : IO Unit := do
  -- Every flat unit is one package with the legacy geometry (#533); only
  -- `show!` adds observations.
  let plain ← flatWire "fn main() -> Int { let x = 1 + 1; x }" currentProtocol
  expect! (plain.get? "input").isNone, s!"{plain.compress}"
  expect! plain["legacy_geometry"] == true
  expect! (plain.compress.offset? "observations").isNone
  let observed ← Place.of (← flatWire
      "fn helper() -> Int { 1 }\nfn main() -> Int { let x = helper(); let y = show!(x + 1); y }"
      currentProtocol)
  expect! ((← observed.get).get? "input").isNone, s!"{(← observed.get).compress}"
  expect! (← (← function observed "main")["observations"].get) ==
      json% [{"statement": 1, "label": "x + 1"}]
  -- `vastitas check` prints its status line and nothing of the program.
  let scratch ← Scratch.empty "show check"
  let path ← scratch.write FILE "fn main() -> Int { let x = show!(41 + 1); 0 }"
  let output ← (← cli).arg "check" |>.arg path |>.output
  success output
  expect! (← utf8 output.stdout) == s!"checked {path}\n"

@[test] def the_kernel_refuses_tampered_observations : IO Unit := do
  let source :=
      "fn helper() -> Int { let h = 1 + 1; h }\nfn main() -> Int { let f = helper; let x = show!(f() + 1); x }"
  let wire ← flatWire source currentProtocol
  for mode in #["check", "check-entry"] do
    expect! (← kernel wire mode)["ok"] == true, mode
  let observed := fun (change : Place → IO Unit) => do
    let wire ← Place.of wire
    change (← function wire "main")["observations"]
    wire.get
  let moved ← Place.of wire
  let observations ← (← (← function moved "main").erase "observations").must
  (← function moved "helper")["observations"].set observations
  (← function moved "helper")["observations"][0]["statement"].set (json% 0)
  let cases := #[
    ("an observation outside main", ← moved.get, "E_UNSUPPORTED"),
    ("a function value", ← observed (·[0]["statement"].set (json% 0)), "E_TYPE"),
    ("no such statement", ← observed (·[0]["statement"].set (json% 2)), "E_PROTOCOL"),
    ("an empty list", ← observed (·.set (json% [])), "E_PROTOCOL"),
    ("a foreign field", ← observed (·[0]["type"].set (json% "Int")), "E_PROTOCOL")]
  for (name, wire, code) in cases do
    for mode in #["check", "check-entry"] do
      let response ← kernel wire mode
      expect! response["ok"] == false, s!"{name}: {response.compress}"
      expect! response["diagnostics"][0]["code"] == code, s!"{name}: {response.compress}"
      expect! (response.get? "lean_source").isNone, name

@[test] def observations_name_the_position_of_their_statement_among_all_statements : IO Unit := do
  let wire ← Place.of (← request "fn main() -> Int {
    let a = 1;
    unpack a as { scheme: X, point: p };
    let b = show!(a   +
        1);
    let c = b;
    let d: Int = show!(c);
    0
}"
      FILE)
  let request := flatModule wire
  expect! (← request["functions"][0]["observations"].get) ==
      json% [{"statement": 2, "label": "a + 1"}, {"statement": 4, "label": "c"}]
  -- The request sends the statements without `show!`.
  let statements ← request["functions"][0]["body"]["statements"].get
  expect! statements[2]["value"]["kind"] == "binary"
  expect! statements[4]["value"]["kind"] == "variable"

/-- #533 (#762): a package source that begins with `vastitas:compat:` is
reserved. The kernel accepts one only in the request of a flat unit that
`cli/Frontend/Wire.lean` writes: its one package `legacy_flat`, which is the
root, without dependencies or `geometry_compat`, with one public root
module. Every other use, in that request or in a package request, is
`E_PROTOCOL`. -/
@[test] def compatibility_package_identities_are_reserved_for_the_flat_unit : IO Unit := do
  prepareStdlibPackage
  let flat ← flatWire "fn main() -> Int { let x = show!(1 + 1); x }" currentProtocol
  expect! flat["packages"][0]["source"] == "vastitas:compat:flat"
  expect! (← kernel flat "check")["ok"] == true, s!"{flat.compress}"
  let manifest := fun (name : String) => do
    return (← root) / s!"examples/packages/{name}/Vastitas.toml"
  let package ← capturedWire (← manifestCommand "check" (← manifest "core/hello")) currentProtocol
  expect! (← kernel package "check")["ok"] == true, s!"{package.compress}"
  let geometry ← capturedWire (← manifestCommand "check" (← manifest "geometry/geometry-compat"))
      currentProtocol
  let profile ← ((← geometry["packages"].items).findSome? (·.get? "geometry_compat")).must
  let changed := fun (wire : Json) (change : Place → IO Unit) => do
    let wire ← Place.of wire
    change wire
    return wire
  let rootModule := flat["packages"][0]["modules"][0]
  let cases := #[("another name", (← changed flat (fun wire => do
               wire["packages"][0]["name"].set (json% "other_flat")))), ("another version", (← changed flat (fun wire => do
               wire["packages"][0]["version"].set (json% "2.0.0")))), ("another root", (← changed flat (fun wire => do
               wire["root"].set (json% "/elsewhere/Vastitas.toml")))), ("a dependency", (← changed flat (fun wire => do
               wire["packages"][0]["dependencies"].set (json% [{"alias": "dep", "target": "vastitas:compat:flat"}])))), ("a geometry_compat export", (← changed flat (fun wire => do
               wire["packages"][0]["geometry_compat"].set profile))), ("a second module", (← changed flat (fun wire => do
               let inner ← Place.of rootModule
               inner["path"].set (json% ["inner"])
               inner["functions"].set (json% [])
               wire["packages"][0]["modules"].push (← inner.get)))), ("a private root module", (← changed flat (fun wire => do
               wire["packages"][0]["modules"][0]["public"].set (json% false)))), ("a second package", (← changed flat (fun wire => do
               let other := package["packages"][0]
               wire["packages"].push other))), ("a package with the profile's source", (← changed package (fun wire => do
               wire["root"].set (json% "vastitas:compat:2-6")
               wire["packages"][0]["source"].set (json% "vastitas:compat:2-6")))), ("a root with the flat source", (← changed package (fun wire => do
               wire["root"].set (json% "vastitas:compat:flat")))), ("a dependency on the profile", (← changed package (fun wire => do
               wire["packages"][0]["dependencies"].set (json% [{"alias": "stolen", "target": "vastitas:compat:2-6"}]))))]
  for (name, wire) in cases do
    for mode in #["check", "check-entry"] do
      let response ← kernel (← wire.get) mode
      assertWireRejected response "E_PROTOCOL"
      let message ← response["diagnostics"][0]["message"].text
      expect! message.contains "is reserved for the compatibility packages of the kernel",
        s!"{name} ({mode}): {message}"

@[test] def println_writes_only_the_value_and_show_keeps_its_binding : IO Unit := do
  let source := r#"fn twice(x: Int) -> Int { x + x }
fn main() -> Int {
    let println = 21;
    let x = show!(twice(println));
    println!(x);
    let n: Nat = 18446744073709551616;
    println!(n);
    println!(pair(n, n));
    let p = show!(if x == 42 { pair(-123456789012345678901234567890, x) } else { pair(0, 1) });
    println!(p);
    println!(pair_second(p) == x);
    println!(false);
    println!(());
    println!(n - n);
    println!(x);
    x - 43
}"#
  let expected := fun () =>
    { status := 255,
      stdout := "42\n18446744073709551616\n(18446744073709551616, 18446744073709551616)\n" ++ "(-123456789012345678901234567890, 42)\ntrue\nfalse\n()\n0\n42\n",
      stderr := "twice(println) = 42\n" ++ "if x == 42 { pair(-123456789012345678901234567890, x) } else { pair(0, 1) }" ++ " = (-123456789012345678901234567890, 42)\n" : Run }
  run
      source (expected ())
  let scratch ← Scratch.empty "println package"
  scratch.writePackage "app" source ""
  expect! (← scratch.checkBuildAndRun "app/Vastitas.toml") == expected ()

@[test] def println_is_a_standalone_entry_statement_with_one_displayable_argument : IO Unit := do
  for source in #[
    "fn helper() -> Int { println!(1); 0 } fn main() -> Int { helper() }",
    "fn main() -> Int { let x = println!(1); 0 }",
    "fn main() -> Int { println!(println!(1)); 0 }",
    "fn main() -> Int { println!(\"hello\"); 0 }"] do
    discard <| reject source "E_UNSUPPORTED"
  for source in #[
    "fn main() -> Int { println!(); 0 }",
    "fn main() -> Int { println!(1,2); 0 }",
    "fn main() -> Int { println!(1) }"] do
    discard <| reject source "E_PARSE"
  for source in #[
    "fn main() -> Int { println!(fn(x: Int) -> Int { x }); 0 }",
    "fn main() -> Int { println!(Affine(RationalBase, 1)); 0 }"] do
    expect! (← reject source "E_TYPE").contains "`println!` cannot display"

/-- #1224: a statement in a loop writes a line each time that it runs, and the
blocks of an `if` belong to the statement. -/
@[test] def println_writes_a_line_each_time_that_its_statement_runs : IO Unit := do
  let source := "fn square(n: Int) -> Int { n * n }
fn main() -> Int {
    for i in 0..4 { println!(square(i)); }
    let total = show!(square(5));
    let mut n: Nat = 6;
    while n > 0 {
        if n == 4 { n = n - 1; continue; }
        println!(n);
        if n == 2 { println!(true); } else if n == 3 { println!(pair(n, n)); }
        n = n - 1;
    }
    let mut big = 1;
    for i in 0..3 {
        for j in i..3 {
            if j == 2 { break; }
            println!(pair(i, j));
        }
        big = big * 1000000000000;
        println!(big);
    }
    let found = loop { if n >= 2 { break n; } n = n + 1; println!(n); };
    if total == 25 { println!(found); println!(()); }
    if total == 0 { println!(0); 1 } else { println!(-1); total }
}"
  let expected := fun () =>
    { status := 25,
      stdout := "0\n1\n4\n9\n6\n5\n3\n(3, 3)\n2\ntrue\n1\n" ++ "(0, 0)\n(0, 1)\n1000000000000\n(1, 1)\n1000000000000000000000000\n" ++ "1000000000000000000000000000000000000\n1\n2\n2\n()\n-1\n",
      stderr := "square(5) = 25\n" : Run }
  run
      source (expected ())
  let scratch ← Scratch.empty "lines in loops"
  scratch.writePackage "app" source ""
  expect! (← scratch.checkBuildAndRun "app/Vastitas.toml") == expected ()

/-- The buffer of standard output keeps every line, its order with the lines of
standard error, and the exit status. -/
@[test] def many_lines_keep_their_order_with_the_lines_of_show : IO Unit := do
  let scratch ← Scratch.empty "many lines"
  let source ← scratch.write FILE "fn main() -> Int {
    for i in 0..30000 { println!(i); }
    let a = show!(1);
    for i in 0..3 { println!(i); }
    let b = show!(2);
    println!(b);
    a
}"
  let program := scratch.path / "program"
  success (← (← cli).arg "build" |>.arg source |>.arg "-o" |>.arg program |>.output)
  let both := scratch.path / "both"
  let status ← (Command.new "/bin/sh").args #["-c", "exec \"$1\" > \"$2\" 2>&1", "sh"]
    |>.arg program |>.arg both |>.output
  expect! status.code == some 1
  let lines := String.join ((Array.range 30000).map (fun i => s!"{i}\n")).toList
  expect! (← read both) == lines ++ "1 = 1\n0\n1\n2\n2 = 2\n2\n"

@[test] def println_stands_only_in_the_loops_and_conditionals_of_main_that_are_statements : IO Unit := do
  for source in #[
    "fn main() -> Int { let x = if true { println!(1); 2 } else { 3 }; x }",
    "fn main() -> Int { let x = { println!(1); 2 }; x }",
    "fn main() -> Int { if true { println!(1); 2 } else { 3 } + 1 }",
    "fn main() -> Int { let f = fn(a: Int) -> Int { println!(a); a }; f(1) }",
    "fn main() -> Int { let f = fn(a: Int) -> Int { for i in 0..a { println!(i); } a }; f(1) }",
    "fn f(n: Int) -> Int { for i in 0..n { println!(i); } n } fn main() -> Int { f(1) }",
    "fn main() -> Int { for i in 0..3 { let x = if i == 1 { println!(i); 2 } else { 3 }; } 0 }",
    "fn main() -> Int { for i in 0..3 { let x = show!(i); } 0 }"] do
    let message ← reject source "E_UNSUPPORTED"
    expect! message.contains "is allowed only as", message
  let message ← reject "fn main() -> Int { for i in 0..3 { println!(fn(x: Int) -> Int { x }); } 0 }"
      "E_TYPE"
  expect! message.contains "`println!` cannot display", message
  let scratch ← Scratch.empty "lines in packages"
  for source in #[
    "mod inner { fn main() -> Int { for i in 0..3 { println!(i); } 0 } }\nfn main() -> Int { 0 }",
    "resource fn main() -> Int { value { for i in 0..3 { println!(i); } 0 } }"] do
    scratch.writePackage "app" source ""
    let output ← scratch.checkManifest "app/Vastitas.toml"
    discard <| expectCode output "E_UNSUPPORTED"

/-- One record names each top-level statement with a `println!`, and the number
of the statements names the result. -/
@[test] def the_kernel_binds_every_line_to_the_record_of_its_statement : IO Unit := do
  let source := "fn mail() -> Int { 0 }
fn main() -> Int { for i in 0..3 { println!(i); println!(7); } let x = 1; if x == 1 { println!(x); 0 } else { 1 } }"
  let wire ← flatWire source currentProtocol
  let records := json% [{"statement": 0, "label": null}, {"statement": 2, "label": null}]
  expect! (← (← function (← Place.of wire) "main")["observations"].get) == records
  expect! (← kernel wire "check-entry")["ok"] == true
  for (name, records, code) in #[
    ("a missing record", json% [{"statement": 0, "label": null}], "E_PROTOCOL"),
    ("no list", Json.null, "E_PROTOCOL"),
    ("a record without a line",
     json% [{"statement": 0, "label": null},
      {"statement": 1, "label": null},
      {"statement": 2, "label": null}],
     "E_PROTOCOL"),
    ("a label on a loop",
     json% [{"statement": 0, "label": "i"}, {"statement": 2, "label": null}],
     "E_UNSUPPORTED"),
    ("a position after the result",
     json% [{"statement": 0, "label": null}, {"statement": 3, "label": null}],
     "E_PROTOCOL")] do
    let changed ← Place.of wire
    let main ← function changed "main"
    if records.isNull then
      discard <| main.erase "observations"
    else
      main["observations"].set records
    let response ← kernel (← changed.get) "check-entry"
    expect! response["diagnostics"][0]["code"] == code, s!"{name}: {response.compress}"
  -- The names of the two functions change places in the text and in the
  -- request, so the lines belong to a function that is not the entry point.
  let text ← wire["root_source"]["text"].text
  let text :=
      ((text.replace "fn mail" "fn none").replace "fn main" "fn mail").replace "fn none" "fn main"
  for keep in #[true, false] do
    let moved ← Place.of wire
    moved["root_source"]["text"].set (toJson text)
    for f in ← (functions moved).items do
      f["name"].set (toJson (if (← f["name"].get) == Json.str "main" then "mail" else "main"))
      if !keep then
        discard <| f.erase "observations"
    assertWireRejected (← kernel (← moved.get) "check-entry") "E_UNSUPPORTED"

@[test] def kernel_checks_print_statement_and_stream_against_physical_source : IO Unit := do
  let source := "fn main() -> Int { println!(41); let x = show!(42); x }"
  let wire ← Place.of (← flatWire source currentProtocol)
  expect! (← (← function wire "main")["observations"].get) ==
      json% [{"statement": 0, "label": null}, {"statement": 1, "label": "42"}]
  expect! (← kernel (← wire.get) "check")["ok"] == true
  for (i, label) in #[(0, json% "41"), (1, Json.null), (0, json% false)] do
    let changed ← Place.of (← wire.get)
    (← function changed "main")["observations"][i]["label"].set label
    assertWireRejected (← kernel (← changed.get) "check-entry") "E_PROTOCOL"
  let changed ← Place.of (← wire.get)
  changed["root_source"]["text"].set (toJson (source.replace "println!(41)" "println!(42)"))
  assertWireRejected (← kernel (← changed.get) "check-entry") "E_FUNCTION_SOURCE"
  (← function wire "main")["observations"].set (json% [{"statement": 1, "label": "42"}])
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_PROTOCOL"

@[test] def output_labels_are_utf8_data_even_inside_llvm_quotes : IO Unit := do
  run
      "fn main() -> Int { let x = show!(40 // λ \" \\ %s\n + 2); println!(x); 0 }"
      { status := 0, stdout := "42\n", stderr := "40 // λ \" \\ %s + 2 = 42\n" : Run }

@[test] def decimal_pairs_fit_at_the_flow_bit_limit : IO Unit := do
  -- 10^1233 has 4096 bits. Doubling it requires 4097 bits.
  let n := s!"1{"0".times 1233}"
  run
      s!"fn main() -> Int \{ let x = -{n}; println!(pair(x, x)); 0 }"
      { exits 0 with stdout := s!"(-{n}, -{n})\n" }
  let scratch ← Scratch.empty "output bit limit"
  let source ← scratch.write FILE s!"fn main() -> Int \{ println!(2 * {n}); 0 }"
  success (← (← cli).arg "check" |>.arg source |>.output)
  let failed ← (← scratch.cli).arg "build" |>.arg source |>.args #["-o", "program"] |>.output
  let message ← expectCode failed "E_LIMIT"
  expect! message.contains "4096 bits", message
  -- The rejection names the statement and the length of its result (#1167).
  expect! message.contains ".vast:1:20: E_LIMIT", message
  expect! message.contains "this statement computes an integer of 4097 bits", message
  expect! !(← (scratch.path / "program").pathExists)

@[test] def repeated_output_preserves_every_line_and_the_checking_budget : IO Unit := do
  let program := fun count => s!"fn main() -> Int \{ {"println!(1); ".times count} 0 }"
  for count in #[1, 128, 2048] do
    run
        (program count) { exits 0 with stdout := "1\n".times count }
  discard <| reject (program 4096) "E_LIMIT"

end Vastitas.Test.Show
