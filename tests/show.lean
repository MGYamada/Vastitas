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
fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int !{io.stdout(out), io.stderr(log)} { let f = inc; @ let x = f(1); if x == 2 { 42 } else { 1 } }) }", "fn invoke(f: Fn<Int, Int>, x: Int) -> Int { f(x) }
fn keep(f: Fn<Int, Int>) -> Fn<Int, Int> { f }
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int
        !{io.stdout(out), io.stderr(log)} {
        let increment: Fn<Int, Int> = fn(x: Int) -> Int { x + 1 };
        let result = invoke(keep(increment), 41);
        @
        result
    })
}",
    "fn pick(x: Unit) -> Int { 42 }
fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int !{io.stdout(out), io.stderr(log)} { let u: Unit = (); @ pick(u) }) }"] do
    for (statement, stdout, stderr) in #[
      ("", "", ""),
      ("out.write_line_or_exit(7);", "7\n", ""),
      ("let seven = log.show_or_exit(7);", "", "7 = 7\n")] do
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
    s!"{category}fn main() -> StdIO<Int> \{
    StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int
        !\{io.stdout(out), io.stderr(log)} \{
        let product = finite::lookup::<C::composition>(C::rightId, C::up);
        {statement}
        if product == C::up \{ 0 } else \{ 1 }
    })
}"
  for (statement, stdout, stderr) in #[
    ("", "", ""),
    ("out.write_line_or_exit(7);", "7\n", ""),
    ("let seven = log.show_or_exit(7);", "", "7 = 7\n"),
    ("out.write_line_or_exit(product == C::up);", "true\n", ""),
    ("let first = log.show_or_exit(7);\n    out.write_line_or_exit(first);", "7\n", "7 = 7\n")] do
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
        s!"indexed finite Bit \{ yes; no; }\n{helper}\nfn main() -> StdIO<Int> \{ StdIO::from_fn(fn(out: &mut StdOut) -> Int !\{io.stdout(out)} \{\n    out.write_line_or_exit(7);\n    {result}\n}) }"
    scratch.writePackage "app" text ""
    expect! (← scratch.checkBuildAndRun manifest) == { exits 0 with stdout := "7\n" }

@[test] def shown_values_print_once_in_order_and_are_used_later : IO Unit := do
  run
      "fn twice(x: Int) -> Int { x + x }
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let a = log.show_or_exit(twice(21));
        let n: Nat = log.show_or_exit(3 - 5);
        let b = log.show_or_exit(a < 50 && !(a == 43));
        let u = log.show_or_exit(());
        let p: Pair<Int> = log.show_or_exit(pair(a, -3));
        let q = log.show_or_exit(pair(n, n + 7));
        let total = log.show_or_exit(pair_first(p) + pair_second(p) + a);
        total - 81
    })
}"
      (shows #["twice(21) = 42", "3 - 5 = 0", "a < 50 && !(a == 43) = true", "() = ()", "pair(a, -3) = (42, -3)", "pair(n, n + 7) = (0, 7)", "pair_first(p) + pair_second(p) + a = 81"])
  -- Evaluated once: a value used many times is written once, and the
  -- statements without `show!` write nothing. The result is still the
  -- exit status.
  run
      "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let x = log.show_or_exit(10 * 10 * 10);
        let y = x + x + x;
        let z = log.show_or_exit(y - x);
        z + x - 3000 + 300
    })
}"
      { shows #["10 * 10 * 10 = 1000", "y - x = 2000"] with status := 44 }

@[test] def a_label_is_the_source_text_with_runs_of_whitespace_as_one_space : IO Unit := do
  run
      "fn add(a: Int, b: Int) -> Int { a + b }
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let shown = log.show_or_exit(  self::add(1,
                2)   +   3 );
        0
    })
}"
      (shows #["self::add(1, 2) + 3 = 6"])

@[test] def shown_names_do_not_collide_with_generated_names : IO Unit := do
  -- The generated entry point binds Core symbols, never source names, and
  -- writes the label as a string literal.
  run
      "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let v_0 = 7;
        let status = log.show_or_exit(v_0 + 1);
        let toString = log.show_or_exit(status * 2);
        let pure = log.show_or_exit(toString - status);
        pure - 8
    })
}"
      (shows #["v_0 + 1 = 8", "status * 2 = 16", "toString - status = 8"])

@[test] def old_direct_output_is_rejected_with_an_import_and_entry_example : IO Unit := do
  for source in #[
    "fn other() -> Int { let x = show!(1); x } fn main() -> Int { other() }",
    "fn main() -> Int { let x = { let y = show!(1); y }; x }",
    "fn main() -> Int { let x = if true { let y = show!(1); y } else { 0 }; x }",
    "fn main() -> Int { let f = fn(a: Int) -> Int { let b = show!(a); b }; f(1) }",
    "fn add(a: Int, b: Int) -> Int { a + b } fn main() -> Int { let x = self::add(show!(1), 2); x }",
    "fn main() -> Int { let x = show!(1) + 1; x }",
    "fn main() -> Int { let x = (show!(1)); x }",
    "fn main() -> Int { show!(1) }"] do
    let message ← reject source "E_EFFECT"
    expect! message.contains "use monad::io::show;" && message.contains "StdIO<Int>", message
  let message ← reject "fn main() -> Int { let x = dbg!(1); x }" "E_NAME"
  expect! message.contains "unknown name 'dbg'", message
  -- A function value and a value of a legacy geometric type are not shown.
  discard <| reject "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let f = log.show_or_exit(fn(a: Int) -> Int { a }); 0 }) }" "E_TYPE"
  let message ← reject "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let X = Affine(QQ, 2); let p = log.show_or_exit(origin(X)); 0 }) }"
      "E_TYPE"
  expect! message.contains "`show_or_exit` cannot display a value of type", message

/-- A flat unit has the legacy geometry with `show!` as without it, also from
a `--lib` input (#533): every flat request carries `legacy_geometry`, which
lifts the restriction of #836. -/
@[test] def show_stands_beside_legacy_geometry_in_flat_input : IO Unit := do
  let geometry := "fn carry(X: Scheme, p: Point<X, Base(QQ)>) -> Point<X, Base(QQ)> {
    apply(compose(id(X), id(X)), p)
}"
  let main := "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let X = Affine(QQ, 3);
        let q: Point<X, Base(QQ)> = carry(X, origin(X));
        let d = log.show_or_exit(dim(X));
        let n = log.show_or_exit(int(d) - 3);
        n
    })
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
  let message ← expectCode output "E_EFFECT"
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
    discard <| expectCode (← scratch.checkManifest "app/Vastitas.toml") "E_EFFECT"
  -- A package with the legacy geometry and no `[geometry_compat]` export
  -- cannot use `show!`: its request carries no `legacy_geometry`, the
  -- kernel rejects the legacy form, and the driver adds a note that names
  -- `show!` as the cause.
  let scratch ← Scratch.empty "show legacy package"
  scratch.writePackage "app"
      "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} {\n    let X = Affine(QQ, 2);\n    let n = log.show_or_exit(int(dim(X)));\n    0\n}) }" ""
  let message ← expectCode (← scratch.checkManifest "app/Vastitas.toml") "E_TYPE"
  expect! message.contains "main.vast:2:" &&
        message.contains
            "note: help: a package with indexed stream output has the legacy geometry only with a `[geometry_compat]` export",
    message
  -- Without an output method the same package checks.
  scratch.writePackage "app"
      "fn main() -> Int {\n    let X = Affine(QQ, 2);\n    int(dim(X)) - 2\n}" ""
  success (← scratch.checkManifest "app/Vastitas.toml")
  -- An object is no displayable value; the kernel names its type.
  let scratch ← Scratch.empty "show object"
  scratch.copySources ((← root) / "examples/packages/geometry/indexed") "app" #[]
  discard <| scratch.write "app/main.vast"
      (← checkedReplace (← read ((← root) / "examples/packages/geometry/indexed/main.vast"))
          "let packed = make(41);"
          "let object = log.show_or_exit(geo::affine(3));\n    let packed = make(41);")
  let message ← expectCode (← scratch.checkManifest "app/Vastitas.toml") "E_TYPE"
  expect! message.contains "`show_or_exit` cannot display a value of type", message

@[test] def show_adds_observations_to_the_flat_request_and_check_is_unchanged : IO Unit := do
  -- Every flat unit is one package with the legacy geometry (#533); only
  -- `show!` adds observations.
  let plain ← flatWire "fn main() -> Int { let x = 1 + 1; x }" currentProtocol
  expect! (plain.get? "input").isNone, s!"{plain.compress}"
  expect! plain["legacy_geometry"] == true
  expect! (plain.compress.offset? "observations").isNone
  let observed ← Place.of (← flatWire
      "fn helper() -> Int { 1 }\nfn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let x = helper(); let y = log.show_or_exit(x + 1); y }) }"
      currentProtocol)
  expect! ((← observed.get).get? "input").isNone, s!"{(← observed.get).compress}"
  expect! (← (← function observed "main")["observations"].get) ==
      json% [{"statement": 1, "label": "x + 1"}]
  -- `vastitas check` prints its status line and nothing of the program.
  let scratch ← Scratch.empty "show check"
  let path ← scratch.write FILE "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let x = log.show_or_exit(41 + 1); 0 }) }"
  let output ← (← cli).arg "check" |>.arg path |>.output
  success output
  expect! (← utf8 output.stdout) == s!"checked {path}\n"

@[test] def the_kernel_refuses_tampered_observations : IO Unit := do
  let source :=
      "fn helper() -> Int { let h = 1 + 1; h }\nfn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let f = helper; let x = log.show_or_exit(f() + 1); x }) }"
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
    ("an observation outside main", ← moved.get, "E_EFFECT"),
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
  let wire ← Place.of (← request "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int
        !{io.stderr(log)} {
        let a = 1;
        unpack a as { scheme: X, point: p };
        let b = log.show_or_exit(a   +
            1);
        let c = b;
        let d: Int = log.show_or_exit(c);
        0
    })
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
  let flat ← flatWire "fn main() -> StdIO<Int> { StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let x = log.show_or_exit(1 + 1); x }) }" currentProtocol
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
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int
        !{io.stdout(out), io.stderr(log)} {
        let println = 21;
        let x = log.show_or_exit(twice(println));
        out.write_line_or_exit(x);
        let n: Nat = 18446744073709551616;
        out.write_line_or_exit(n);
        out.write_line_or_exit(pair(n, n));
        let p = log.show_or_exit(if x == 42 { pair(-123456789012345678901234567890, x) } else { pair(0, 1) });
        out.write_line_or_exit(p);
        out.write_line_or_exit(pair_second(p) == x);
        out.write_line_or_exit(false);
        out.write_line_or_exit(());
        out.write_line_or_exit(n - n);
        out.write_line_or_exit(x);
        x - 43
    })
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

@[test] def ordinary_output_in_a_pure_entry_is_rejected : IO Unit := do
  for source in #[
    "fn helper() -> Int { println!(1); 0 } fn main() -> Int { helper() }",
    "fn main() -> Int { let x = println!(1); 0 }",
    "fn main() -> Int { println!(println!(1)); 0 }",
    "fn main() -> Int { println!(\"hello\"); 0 }"] do
    discard <| reject source "E_EFFECT"
  for source in #[
    "fn main() -> Int { println!(); 0 }",
    "fn main() -> Int { println!(1,2); 0 }",
    "fn main() -> Int { println!(1) }"] do
    discard <| reject source "E_EFFECT"
  for source in #[
    "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(fn(x: Int) -> Int { x }); 0 }) }",
    "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(Affine(QQ, 1)); 0 }) }"] do
    expect! (← reject source "E_TYPE").contains "`write_line_or_exit` cannot display"

/-- #1224: a statement in a loop writes a line each time that it runs, and the
blocks of an `if` belong to the statement. -/
@[test] def println_writes_a_line_each_time_that_its_statement_runs : IO Unit := do
  let source := "fn square(n: Int) -> Int { n * n }
fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int
        !{io.stdout(out), io.stderr(log)} {
        for i in 0..4 { out.write_line_or_exit(square(i)); }
        let total = log.show_or_exit(square(5));
        let mut n: Nat = 6;
        while n > 0 {
            if n == 4 { n = n - 1; continue; }
            out.write_line_or_exit(n);
            if n == 2 { out.write_line_or_exit(true); } else if n == 3 { out.write_line_or_exit(pair(n, n)); }
            n = n - 1;
        }
        let mut big = 1;
        for i in 0..3 {
            for j in i..3 {
                if j == 2 { break; }
                out.write_line_or_exit(pair(i, j));
            }
            big = big * 1000000000000;
            out.write_line_or_exit(big);
        }
        let found = loop { if n >= 2 { break n; } n = n + 1; out.write_line_or_exit(n); };
        if total == 25 { out.write_line_or_exit(found); out.write_line_or_exit(()); }
        if total == 0 { out.write_line_or_exit(0); 1 } else { out.write_line_or_exit(-1); total }
    })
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

/-- One descriptor makes the order between the two streams observable. -/
private def mergedOutput (text : String) (exitCode : Nat) : IO String := do
  let scratch ← Scratch.empty "merged output"
  let source ← scratch.write FILE text
  let program := scratch.path / "program"
  success (← (← cli).arg "build" |>.arg source |>.arg "-o" |>.arg program |>.output)
  let both := scratch.path / "both"
  let status ← (Command.new "/bin/sh").args #["-c", "exec \"$1\" > \"$2\" 2>&1", "sh"]
    |>.arg program |>.arg both |>.output
  expect! status.code == some exitCode
  read both

/-- The buffer of standard output keeps every line, its order with the lines of
standard error, and the exit status. -/
@[test] def many_lines_keep_their_order_with_the_lines_of_show : IO Unit := do
  let text ← mergedOutput "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int
        !{io.stdout(out), io.stderr(log)} {
        for i in 0..30000 { out.write_line_or_exit(i); }
        let a = log.show_or_exit(1);
        for i in 0..3 { out.write_line_or_exit(i); }
        let b = log.show_or_exit(2);
        out.write_line_or_exit(b);
        a
    })
}" 1
  let lines := String.join ((Array.range 30000).map (fun i => s!"{i}\n")).toList
  expect! text == lines ++ "1 = 1\n0\n1\n2\n2 = 2\n2\n"

@[test] def loops_and_conditionals_in_pure_code_cannot_grant_a_stream : IO Unit := do
  for source in #[
    "fn main() -> Int { let x = if true { println!(1); 2 } else { 3 }; x }",
    "fn main() -> Int { let x = { println!(1); 2 }; x }",
    "fn main() -> Int { if true { println!(1); 2 } else { 3 } + 1 }",
    "fn main() -> Int { let f = fn(a: Int) -> Int { println!(a); a }; f(1) }",
    "fn main() -> Int { let f = fn(a: Int) -> Int { for i in 0..a { println!(i); } a }; f(1) }",
    "fn f(n: Int) -> Int { for i in 0..n { println!(i); } n } fn main() -> Int { f(1) }",
    "fn main() -> Int { for i in 0..3 { let x = if i == 1 { println!(i); 2 } else { 3 }; } 0 }",
    "fn main() -> Int { for i in 0..3 { let x = show!(i); } 0 }"] do
    let message ← reject source "E_EFFECT"
    expect! message.contains "StdIO<Int>", message
  let message ← reject "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { for i in 0..3 { out.write_line_or_exit(fn(x: Int) -> Int { x }); } 0 }) }"
      "E_TYPE"
  expect! message.contains "`write_line_or_exit` cannot display", message
  let scratch ← Scratch.empty "lines in packages"
  for source in #[
    "mod inner { fn main() -> Int { for i in 0..3 { println!(i); } 0 } }\nfn main() -> Int { 0 }",
    "resource fn main() -> Int { value { for i in 0..3 { println!(i); } 0 } }"] do
    scratch.writePackage "app" source ""
    let output ← scratch.checkManifest "app/Vastitas.toml"
    discard <| expectCode output "E_EFFECT"

/-- One record names each top-level statement with a `println!`, and the number
of the statements names the result. -/
@[test] def the_kernel_binds_every_line_to_the_record_of_its_statement : IO Unit := do
  let source := "fn mail() -> Int { 0 }
fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { for i in 0..3 { out.write_line_or_exit(i); out.write_line_or_exit(7); } let x = 1; if x == 1 { out.write_line_or_exit(x); 0 } else { 1 } }) }"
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
     "E_EFFECT"),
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
    let response ← kernel (← moved.get) "check-entry"
    -- An unused callback is legal. Its observations are still mandatory,
    -- and the pure main must never execute that callback.
    if keep then expect! response["ok"] == true, response.compress
    else assertWireRejected response "E_PROTOCOL"
  run text {status := 0}

@[test] def kernel_checks_print_statement_and_stream_against_physical_source : IO Unit := do
  let source := "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int !{io.stdout(out), io.stderr(log)} { out.write_line_or_exit(41); let x = log.show_or_exit(42); x }) }"
  let wire ← Place.of (← flatWire source currentProtocol)
  expect! (← (← function wire "main")["observations"].get) ==
      json% [{"statement": 0, "label": null}, {"statement": 1, "label": "42"}]
  expect! (← kernel (← wire.get) "check")["ok"] == true
  for (i, label) in #[(0, json% "41"), (1, Json.null), (0, json% false)] do
    let changed ← Place.of (← wire.get)
    (← function changed "main")["observations"][i]["label"].set label
    assertWireRejected (← kernel (← changed.get) "check-entry") "E_PROTOCOL"
  let forged ← Place.of (← wire.get)
  (← function forged "main")["observations"][1]["label"].set (json% "another value")
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← forged.get) mode) "E_FUNCTION_SOURCE"
  let changed ← Place.of (← wire.get)
  changed["root_source"]["text"].set (toJson (source.replace "out.write_line_or_exit(41)" "out.write_line_or_exit(42)"))
  assertWireRejected (← kernel (← changed.get) "check-entry") "E_FUNCTION_SOURCE"
  (← function wire "main")["observations"].set (json% [{"statement": 1, "label": "42"}])
  assertWireRejected (← kernel (← wire.get) "check-entry") "E_PROTOCOL"

@[test] def output_labels_drop_comments_including_quotes_and_non_ascii_text : IO Unit := do
  run
      "fn main() -> StdIO<Int> { StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int !{io.stdout(out), io.stderr(log)} { let x = log.show_or_exit(40 // λ \" \\ %s\n + 2); out.write_line_or_exit(x); 0 }) }"
      { status := 0, stdout := "42\n", stderr := "40 + 2 = 42\n" : Run }

@[test] def decimal_pairs_fit_at_the_flow_bit_limit : IO Unit := do
  -- 10^1233 has 4096 bits. Doubling it requires 4097 bits.
  let n := s!"1{"0".times 1233}"
  run
      s!"fn main() -> StdIO<Int> \{ StdIO::from_fn(fn(out: &mut StdOut) -> Int !\{io.stdout(out)} \{ let x = -{n}; out.write_line_or_exit(pair(x, x)); 0 }) }"
      { exits 0 with stdout := s!"(-{n}, -{n})\n" }
  let scratch ← Scratch.empty "output bit limit"
  let source ← scratch.write FILE s!"fn main() -> StdIO<Int> \{ StdIO::from_fn(fn(out: &mut StdOut) -> Int !\{io.stdout(out)} \{ out.write_line_or_exit(2 * {n}); 0 }) }"
  success (← (← cli).arg "check" |>.arg source |>.output)
  let failed ← (← scratch.cli).arg "build" |>.arg source |>.args #["-o", "program"] |>.output
  let message ← expectCode failed "E_LIMIT"
  expect! message.contains "4096 bits", message
  -- The rejection names the statement and the length of its result (#1167).
  expect! message.contains ".vast:1:90: E_LIMIT", message
  expect! message.contains "this statement computes an integer of 4097 bits", message
  expect! !(← (scratch.path / "program").pathExists)

@[test] def repeated_output_preserves_every_line_and_the_checking_budget : IO Unit := do
  let program := fun count => s!"fn main() -> StdIO<Int> \{ StdIO::from_fn(fn(out: &mut StdOut) -> Int !\{io.stdout(out)} \{ {"out.write_line_or_exit(1); ".times count} 0 }) }"
  for count in #[1, 128, 2048] do
    run
        (program count) { exits 0 with stdout := "1\n".times count }
  discard <| reject (program 4096) "E_LIMIT"

@[test] def stdio_pure_returns_the_result_once_without_output : IO Unit := do
  run "fn twice(x: Int) -> Int { 2 * x }
fn main() -> StdIO<Int> { let n = twice(21); pure(n) }" (exits 42)
  native "fn main() -> StdIO<Int> { StdIO::pure(int_add(40, 2)) }"
    #["stdlib/src/arithmetic/int.vast"] (exits 42) FILE
  run "fn main() -> StdIO<Int> { StdIO::pure(if true { 0 - 1 } else { 0 }) }" (exits 255)
  let scratch ← Scratch.empty "stdio pure"
  scratch.writePackage "app" "fn main() -> StdIO<Int> { pure(256 * 1000000000000000000000 + 7) }" ""
  expect! (← scratch.checkBuildAndRun "app/Vastitas.toml") == exits 7

private def stdioProgram : String :=
  "fn main() -> StdIO<Int> {
  StdIO::from_fn(fn(out: &mut StdOut, log: &mut StdErr) -> Int
      !{io.stderr(log), io.stdout(out)} {
    let x = log.show_or_exit(40 + // two more
                        2);
    out.write_line_or_exit(x);
    out.write_line_or_exit(x + 1);
    300
  })
}"

@[test] def stdio_streams_are_bound_by_effect_and_run_once : IO Unit := do
  let expected : Run := { status := 44, stdout := "42\n43\n", stderr := "40 + 2 = 42\n" }
  run stdioProgram expected
  let scratch ← Scratch.empty "stdio streams"
  scratch.writePackage "app" stdioProgram ""
  expect! (← scratch.checkBuildAndRun "app/Vastitas.toml") == expected
  run "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(dst: &mut StdOut) -> Int !{io.stdout(dst)} {
      for n in 0..3 { dst.write_line_or_exit(n); }
      0
    })
  }" { exits 0 with stdout := "0\n1\n2\n" }

@[test] def stdio_receivers_preserve_the_output_limit : IO Unit := do
  let program := fun count => "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(dst: &mut StdOut) -> Int !{io.stdout(dst)} {
      let x = 1; " ++ "dst.write_line_or_exit(x); ".times count ++ "0 }) }"
  for count in #[1, 128, 2048] do
    run (program count) { exits 0 with stdout := "1\n".times count }
  discard <| reject (program 4096) "E_LIMIT"

@[test] def stdio_is_host_only_and_needs_an_explicit_action : IO Unit := do
  let main := "fn main() -> StdIO<Int> { pure(42) }"
  for (source, code) in #[
      ("fn main() -> StdIO<Int> { 42 }", "E_TYPE"),
      ("fn main() -> StdIO<Int> { pure(true) }", "E_TYPE"),
      ("fn main() -> StdIO<Int> { let x = show!(1); pure(x) }", "E_EFFECT"),
      ("fn main() -> StdIO<Nat> { pure(42) }", "E_MAIN"),
      ("fn main(x: Int) -> StdIO<Int> { pure(x) }", "E_MAIN"),
      ("fn task() -> StdIO<Int> { pure(0) } fn main() -> Int { task() }", "E_TYPE"),
      (main ++ " fn helper() -> Int { main() }", "E_MAIN"),
      (main ++ " fn helper() -> Int { let f = main; f() }", "E_MAIN")] do
    discard <| reject source code

@[test] def stdio_rejects_missing_misbound_and_shadowed_capabilities : IO Unit := do
  for (before, after, code) in #[
      ("io.stdout(out)", "io.stdout(log)", "E_EFFECT"),
      ("io.stderr(log)", "io.stdout(out)", "E_EFFECT"),
      ("io.stderr(log), ", "", "E_EFFECT"),
      ("out.write_line_or_exit(x)", "log.write_line_or_exit(x)", "E_EFFECT"),
      ("log.show_or_exit(", "out.show_or_exit(", "E_EFFECT"),
      ("let x =", "let out = 0; let x =", "E_EFFECT")] do
    discard <| reject (stdioProgram.replace before after) code
  discard <| reject ((stdioProgram.replace "out: &mut StdOut, " "").replace ", io.stdout(out)" "") "E_EFFECT"
  discard <| reject ((stdioProgram.replace ", log: &mut StdErr" "").replace "io.stderr(log), " "") "E_EFFECT"

@[test] def stdio_checks_the_constructor_capabilities_and_field_at_the_source : IO Unit := do
  let wire ← flatWire stdioProgram currentProtocol
  let request ← Place.of wire
  expect! (← (← function request "main")["return_type"].get) ==
    json% {"kind": "stdio", "action": "from_fn", "stdout": "out", "stderr": "log",
      "result": {"kind": "named", "name": "Int"}}
  for command in #["check", "check-entry"] do
    expect! (← kernel wire command)["ok"] == true
    for (before, after) in #[("from_fn", "from_io"), ("io.stderr(log)", "io.stderr(out)"),
        ("StdOut", "StdErr"), ("exit(x)", "exit(y)"), ("out.write", "log.write")] do
      let changed ← Place.of wire
      changed["root_source"]["text"].set (toJson (stdioProgram.replace before after))
      assertWireRejected (← kernel (← changed.get) command) "E_FUNCTION_SOURCE"
    for (field, value, code) in #[
        ("stdout", json% "log", "E_PROTOCOL"),
        ("stderr", json% "dst", "E_FUNCTION_SOURCE"),
        ("action", json% "other", "E_PROTOCOL"),
        ("result", json% {"kind": "named", "name": "Bool"}, "E_PROTOCOL")] do
      let changed ← Place.of wire
      (← function changed "main")["return_type"][field].set value
      assertWireRejected (← kernel (← changed.get) command) code
    let changed ← Place.of (← flatWire "fn main() -> StdIO<Int> { pure(0) }" currentProtocol)
    (← function changed "main")["return_type"].set (json% {"kind": "named", "name": "Int"})
    assertWireRejected (← kernel (← changed.get) command) "E_FUNCTION_SOURCE"

private def namedAction : String :=
  "fn program(out: &mut StdOut, log: &mut StdErr) -> Int !{io.stderr(log), io.stdout(out)} {
    let value = log.show_or_exit(40 + 2);
    out.write_line_or_exit(value);
    value
  }
  fn finish(value: Int) -> StdIO<Int> { pure(value + value) }
  fn main() -> StdIO<Int> { let m = StdIO::from_fn(program); bind(m, finish) }"

@[test] def named_actions_run_once_when_the_continuation_reuses_or_ignores_the_result : IO Unit := do
  let expected : Run := { status := 84, stdout := "42\n", stderr := "40 + 2 = 42\n" }
  run namedAction expected
  run (namedAction.replace "value + value" "300") { expected with status := 44 }
  run (namedAction.replace "let m = StdIO::from_fn(program); bind(m, finish)" "StdIO::from_fn(program)")
    { expected with status := 42 }
  let scratch ← Scratch.empty "named callback library"
  let (library, entry) ← (namedAction.splitOnce? "fn main").must
  native ("fn main" ++ entry) #[← scratch.write "library.vast" library] expected FILE

@[test] def bind_can_change_types_and_start_from_either_constructor : IO Unit := do
  run "fn number() -> Int { 40 }
       fn finish(x: Int) -> StdIO<Int> { pure(x + 2) }
       fn main() -> StdIO<Int> { bind(StdIO::from_fn(number), finish) }" (exits 42)
  run "fn decide(x: Nat) -> StdIO<Bool> { pure(x == 42) }
       fn finish(b: Bool) -> StdIO<Int> { pure(if b { 300 } else { 1 }) }
       fn main() -> StdIO<Int> { StdIO::bind(bind(pure(42), decide), finish) }" (exits 44)
  run "fn start(out: &mut StdOut) -> Unit !{io.stdout(out)} { out.write_line_or_exit(42); }
       fn finish(u: Unit) -> StdIO<Int> { pure(0) }
       fn main() -> StdIO<Int> { bind(StdIO::from_fn(start), finish) }" { exits 0 with stdout := "42\n" }
  run "fn main() -> StdIO<Int> { let a = start(); let b = a; bind(b, sum) }
       fn start() -> StdIO<Pair<Int>> { pure(pair(20, 22)) }
       fn sum(p: Pair<Int>) -> StdIO<Int> { pure(pair_first(p) + pair_second(p)) }" (exits 42)
  run "fn pair_action(err: &mut StdErr) -> Pair<Nat> !{io.stderr(err)} {
         let n: Nat = 42;
         let p = err.show_or_exit(pair(n, n));
         p
       }
       fn finish(p: Pair<Nat>) -> StdIO<Int> { pure(if pair_first(p) == 42 { 42 } else { 1 }) }
       fn main() -> StdIO<Int> { bind(StdIO::from_fn(pair_action), finish) }"
    { exits 42 with stderr := "pair(n, n) = (42, 42)\n" }
  run "fn finish(x: Int) -> StdIO<Int> { pure(x + 2) }
       fn main() -> StdIO<Int> {
         bind(StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} {
           out.write_line_or_exit(40);
           40
         }), finish)
       }" { exits 42 with stdout := "40\n" }

@[test] def inline_callbacks_preserve_the_intermediate_type_and_are_closed : IO Unit := do
  let source := "fn finish(u: Unit) -> StdIO<Int> { pure(42) }
    fn main() -> StdIO<Int> {
      bind(StdIO::from_fn(fn(out: &mut StdOut) -> Unit !{io.stdout(out)} {
        out.write_line_or_exit(7);
      }), finish)
    }"
  run source { exits 42 with stdout := "7\n" }
  let wire ← flatWire source currentProtocol
  for command in #["check", "check-entry"] do
    expect! (← kernel wire command)["ok"] == true
    let changed ← Place.of wire
    let ty := (← function changed "main")["return_type"]
    expect! (← ty["callback_result"].get) == json% {"kind": "named", "name": "Unit"}
    ty["callback_result"].set (json% {"kind": "named", "name": "Bool"})
    assertWireRejected (← kernel (← changed.get) command) "E_TYPE"
  for (body, code) in #[("x", "E_CAPTURE"), ("let x = 1; x", "E_SHADOW")] do
    let program := "fn step(x: Int) -> StdIO<Int> {
      StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { " ++ body ++ " })
    }
    fn main() -> StdIO<Int> { bind(pure(42), step) }"
    discard <| reject program code

private def traceLibrary : String :=
  "fn increment(x: Int) -> Int { x + 1 }
   fn increment(x: Bool) -> Bool { !x }
   fn trace(out: &mut StdOut, log: &mut StdErr, x: Int) -> Int !{io.stderr(log), io.stdout(out)} {
     let value = log.show_or_exit(increment(x));
     out.write_line_or_exit(value);
     value
   }
   pub fn step(x: Int) -> StdIO<Int> !{result(io.stdout, io.stderr)} {
     StdIO::from_fn(trace, x)
   }"

@[test] def bind_keeps_the_defining_scope_and_each_invocation_has_its_own_output : IO Unit := do
  let scratch ← Scratch.empty "imported action"
  let entry := "use lib::step as again;
    fn increment(x: Int) -> Int { x + 10 }
    fn main() -> StdIO<Int> {
      let m = pure(38);
      let a = bind(m, again);
      let b = bind(bind(a, lib::step), again);
      StdIO::bind(b, lib::step)
    }"
  scratch.writePackage "lib" traceLibrary ""
  scratch.writePackage "app" entry "lib={path='../lib'}"
  let manifest := "app/Vastitas.toml"
  expect! (← scratch.checkBuildAndRun manifest) == {
    status := 42, stdout := "39\n40\n41\n42\n",
    stderr := "increment(x) = 39\nincrement(x) = 40\nincrement(x) = 41\nincrement(x) = 42\n" : Run }
  for contract in ["", " !{result(io.stderr)}"] do
    scratch.writePackage "lib" (traceLibrary.replace " !{result(io.stdout, io.stderr)}" contract) ""
    discard <| expectCode (← scratch.checkManifest manifest) "E_EFFECT"

@[test] def named_stream_targets_need_visibility_and_cannot_supply_a_unit_profile : IO Unit := do
  let scratch ← Scratch.empty "StdIO signatures"
  let manifest := "app/Vastitas.toml"
  let hidden := "mod lib { fn hidden(err: &mut StdErr) -> Int !{io.stderr(err)} { 42 } }
    fn main() -> StdIO<Int> { StdIO::from_fn(lib::hidden) }"
  scratch.writePackage "app" hidden ""
  discard <| expectCode (← scratch.checkManifest manifest) "E_VISIBILITY"
  for profile in ["() -> StdIO<Unit> { pure(()) }",
                  "(out: &mut StdOut) -> Unit !{io.stdout(out)} { out.write_line_or_exit(1); }"] do
    scratch.writePackage "app" ("mod float { pub fn native_fast" ++ profile ++ " }
      fn main() -> Int { float NativeFast { 42 } }") ""
    discard <| expectCode (← scratch.checkManifest manifest) "E_TYPE"

@[test] def effect_bounds_accompany_calls_even_if_the_implementation_is_pure : IO Unit := do
  let declaration := "fn promised(x: Int) -> StdIO<Int> !{result(io.stdout)} { pure(x) }"
  let entry := "fn main() -> StdIO<Int> !{result(io.stderr)} { bind(pure(0), promised) }"
  discard <| reject (declaration ++ "\n" ++ entry) "E_EFFECT"
  run (declaration ++ "\n" ++ entry.replace "io.stderr" "io.stdout") (exits 0)

@[test] def a_saved_action_must_move_once_and_each_stage_must_match : IO Unit := do
  let program := fun body => "fn finish(x: Int) -> StdIO<Int> { pure(x) }
    fn plain(x: Int) -> Int { x }
    fn main() -> StdIO<Int> { " ++ body ++ " }"
  for (body, code) in #[
      ("let _ = pure(42); pure(0)", "E_UNUSED"),
      ("let a = pure(42); pure(0)", "E_MOVE"),
      ("let a = pure(42); let b = bind(a, finish); bind(a, finish)", "E_MOVE"),
      ("let a = pure(42); bind(a, a)", "E_MOVE"),
      ("let n = 0; let n = pure(n); n", "E_DUPLICATE"),
      ("bind(pure(true), finish)", "E_TYPE"),
      ("bind(pure(42), plain)", "E_TYPE"),
      ("StdIO::from_fn(finish, 42)", "E_TYPE"),
      ("StdIO::from_fn(plain)", "E_ARITY"),
      ("pure(finish(42))", "E_TYPE")] do
    discard <| reject (program body) code
  for (unused, code) in #[
      ("fn broken(x: Int) -> StdIO<Int> { bind(pure(x), broken) }", "E_RECURSION"),
      ("fn broken(err: &mut StdErr) -> Int !{io.stderr(err)} { let f = err.show_or_exit(plain); 0 }", "E_TYPE"),
      ("fn broken() -> StdIO<Bool> { pure(42) }", "E_TYPE")] do
    discard <| reject (unused ++ "\n" ++ program "pure(0)") code

@[test] def a_callback_is_neither_an_ordinary_value_nor_an_implicit_effect : IO Unit := do
  let callback := "fn report(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(42); 0 }
    fn report_later() -> StdIO<Int> { StdIO::from_fn(report) }\n"
  run (callback ++ "fn main() -> StdIO<Int> { pure(7) }") (exits 7)
  for (main, code) in #[
      ("fn main() -> Int { report() }", "E_EFFECT"),
      ("fn main() -> Int { let f = report; f() }", "E_EFFECT"),
      ("fn main() -> StdIO<Int> !{result(io.stderr)} { report_later() }", "E_EFFECT"),
      ("fn main() -> StdIO<Int> { bind(pure(0), report_later) }", "E_ARITY")] do
    discard <| reject (callback ++ main) code

@[test] def both_kernel_checks_replay_the_callback_target_moves_and_continuations : IO Unit := do
  -- All alternate targets exist and have the required data signatures.
  -- Resolution alone therefore cannot detect any of these substitutions.
  let source := namedAction ++ "
    fn another() -> Int { 7 }
    fn second(x: Int) -> StdIO<Int> { pure(0) }
    fn builder() -> StdIO<Int> { pure(1) }"
  let wire ← flatWire source currentProtocol
  let request ← Place.of wire
  expect! (← (← function request "program")["return_type"].get) ==
    json% {"kind": "stream_callback", "stdout": "out", "stderr": "log",
      "result": {"kind": "named", "name": "Int"}}
  let shape := (← function request "main")["return_type"]
  expect! (← shape["action"].get) == json% "from_named"
  expect! (← shape["groups"][0]["save"].get) == json% "m"
  expect! (← shape["groups"][1]["bind"][0]["path"].get) == json% ["finish"]
  for command in #["check", "check-entry"] do
    expect! (← kernel wire command)["ok"] == true
    for (before, after) in #[("from_fn(program)", "from_fn(another)"), ("bind(m", "bind(n"),
        ("m, finish", "m, second"), ("io.stdout(out)", "io.stdout(log)")] do
      let changed ← Place.of wire
      changed["root_source"]["text"].set (toJson (source.replace before after))
      assertWireRejected (← kernel (← changed.get) command) "E_FUNCTION_SOURCE"
    for i in [:8] do
      let changed ← Place.of wire
      let entry ← function changed "main"
      let ty := entry["return_type"]
      let groups := ty["groups"]
      match i with
      | 0 => entry["body"]["result"]["callee"].set (json% "another")
      | 1 => groups[0]["save"].set (json% "n")
      | 2 => groups[1]["bind"][0]["path"].set (json% ["second"])
      | 3 => ty["effects"].set (json% ["stdout", "stderr"])
      | 4 =>
        ty["action"].set (json% "call")
        entry["body"]["result"]["callee"].set (json% "builder")
      | 5 => groups[1]["bind"][0]["span"]["column"].set (json% 1)
      | 6 => groups[1]["save"].set (json% "n")
      | _ => ty["effects"].set (json% ["stdout", "stdout"])
      assertWireRejected (← kernel (← changed.get) command)
        (if i < 6 then "E_FUNCTION_SOURCE" else "E_PROTOCOL")

@[test] def stdio_composition_has_bounds_on_syntax_and_expansion : IO Unit := do
  let pre := "fn keep(x: Int) -> StdIO<Int> { pure(x) }\nfn main() -> StdIO<Int> { "
  let nested := fun n => pre ++ "bind(".times n ++ "pure(42)" ++ ", keep)".times n ++ " }"
  run (nested 64) (exits 42)
  discard <| reject (nested 65) "E_LIMIT"
  let moves := fun n => pre ++ "let m0 = pure(42);\n" ++
    String.join ((List.range n).map fun i => s!"let m{i+1} = bind(m{i}, keep);\n") ++ s!"m{n} }"
  for n in [1, 128, 2047] do success (← Test.check (moves n) FILE)
  discard <| reject (moves 2048) "E_LIMIT"
  -- Each step now binds the two data arguments and the two outputs.
  -- The generated-let limit is reached before the source group limit.
  let observed := fun n => (moves n).replace "fn keep(x: Int) -> StdIO<Int> { pure(x) }"
    "fn trace(out: &mut StdOut, err: &mut StdErr, x: Int) -> Int !{io.stdout(out), io.stderr(err)} {
       out.write_line_or_exit(x);
       let next = err.show_or_exit(x + 1);
       next
     }
     fn keep(x: Int) -> StdIO<Int> { StdIO::from_fn(trace, x) }"
  let lines := String.join ((List.range 1024).map fun i => s!"{42+i}\nx + 1 = {43+i}\n")
  expect! (← mergedOutput (observed 1024) 42) == lines
  discard <| reject (observed 1025) "E_LIMIT"
  -- Audit each definition once. Re-expanding every suffix here would
  -- exhaust 4096 stage expansions even for a chain of 96 functions.
  let chain := fun n => "fn main() -> StdIO<Int> { f0() }\n" ++
    String.join ((List.range n).map fun i => s!"fn f{i}() -> StdIO<Int> \{ f{i+1}() }\n") ++
    s!"fn f{n}() -> StdIO<Int> \{ pure(42) }"
  for n in [96, 511] do success (← Test.check (chain n) FILE)
  discard <| reject (chain 512) "E_LIMIT"
  let duplicate := fun n => "fn f0(x: Int) -> StdIO<Int> { pure(x + 1) }\n" ++
    String.join ((List.range n).map fun i =>
      s!"fn f{i+1}(x: Int) -> StdIO<Int> \{ bind(bind(pure(x), f{i}), f{i}) }\n") ++
    s!"fn main() -> StdIO<Int> \{ bind(pure(0), f{n}) }"
  run (duplicate 5) (exits 32)
  success (← Test.check (duplicate 10) FILE)
  discard <| reject (duplicate 13) "E_LIMIT"

@[test] def stdio_monad_laws_preserve_the_two_streams_and_status : IO Unit := do
  let action := traceLibrary.replace "pub fn" "fn"
  let program := fun body => action ++ "
    fn twice(x: Int) -> StdIO<Int> { bind(step(x), step) }
    fn main() -> StdIO<Int> { " ++ body ++ " }"
  let once : Run := { status := 42, stdout := "42\n", stderr := "increment(x) = 42\n" }
  for body in ["step(41)", "bind(pure(41), step)", "bind(step(41), pure)", "bind(step(41), StdIO::pure)"] do
    run (program body) once
  let three : Run := {
    status := 42, stdout := "40\n41\n42\n",
    stderr := "increment(x) = 40\nincrement(x) = 41\nincrement(x) = 42\n" }
  for body in ["bind(bind(step(39), step), step)", "bind(step(39), twice)"] do
    run (program body) three
    expect! (← mergedOutput (program body) 42) ==
      "increment(x) = 40\n40\nincrement(x) = 41\n41\nincrement(x) = 42\n42\n"

end Vastitas.Test.Show
