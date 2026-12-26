import tests.common

/-! The report of a failed `expect` names the source of the statement and of the
calls that led there (#1190), and a schedule passes on no value that it does
not use again (#1235). -/
namespace Vastitas.Test.StorageReports

open Lean (Json toJson)
open System (FilePath)

def ENTRY : String := "resource fn main() -> Int {
    let yes: Bool = value { true };
    let no: Bool = value { false };
    allocate a: F64<RR>[1];
    borrow w = write(a, layout(0, 1, 1, 1, false));
    store(w, 0, 0, f64(1)); release(w);
    borrow r = read(a, layout(0, 1, 1, 1, false));
    // calls
    release(r); drop(a);
    value { 0 }
}
"

def report (scratch : Scratch) : IO String := do
  let run ← scratch.checkBuildAndRun "app/Vastitas.toml"
  expect! (run.status, run.stdout) == (1, ""), run.stderr
  expect! run.stderr.textLines.size == 1, run.stderr
  expect! run.stderr.contains "E_NATIVE_EXPECT", run.stderr
  let (_, places) ← (run.stderr.trimmedEnd.splitOnce? "; at ").must
  return places

@[test] def a_failed_expect_names_its_statement_and_the_calls_that_led_there : IO Unit := do
  let cells := "cells: Read<F64<RR>, 1, 1>"
  let scratch ← Scratch.empty "places of a failed expect"
  scratch.writePackage "dep"
      s!"pub resource fn holds({cells}) -> Unit \{\n  expect(cells, 0, 0, f64(4));\n  value \{ () }\n}"
      ""
  let main := fun (calls : String) => do
    let source := s!"mod checks;
resource fn inner({cells}, choose: Bool) -> Unit \{
    if choose \{ expect(cells, 0, 0, f64(1)); } else \{ expect(cells, 0, 0, f64(2)); }
    value \{ () }
}
resource fn outer({cells}, choose: Bool) -> Unit \{
    call inner(cells, choose) -> ();
    value \{ () }
}
{ENTRY.replace "// calls" calls}"
    scratch.writePackage "app" source "dep = { path = '../dep' }"
    discard <| scratch.write "app/checks.vast"
        s!"pub resource fn same({cells}) -> Unit \{ expect(cells, 0, 0, f64(3)); value \{ () } }"
  main
      "call outer(r, yes) -> (); expect(r, 0, 0, f64(1));"
  expect! (← scratch.checkBuildAndRun "app/Vastitas.toml") == exits 0
  -- The first call passes, so the report names the second one.
  for (calls, places) in #[
    ("call outer(r, yes) -> (); call outer(r, no) -> ();",
     "3:55 in inner, called at 7:5 in outer, called at 17:31 in main"),
    ("call outer(r, yes) -> (); call checks::same(r) -> ();",
     "1:60 in checks::same, called at 17:31 in main"),
    ("if no { call outer(r, no) -> (); } else { call dep::holds(r) -> (); }",
     "2:3 in dep::holds, called at 17:47 in main"),
    ("expect(r, 0, 0, f64(5));", "17:5 in main")] do
    main
        calls
    expect! (← report scratch) == places, calls

/-- A source has more lines than the module has blocks or slots. -/
@[test] def a_report_names_a_line_of_six_digits : IO Unit := do
  let scratch ← Scratch.empty "a late line"
  let entry := ENTRY.replace "// calls" "expect(r, 0, 0, f64(2));"
  let late := "\n".times 99992 ++ entry
  scratch.writePackage "app" late ""
  expect! (← report scratch) == "100000:5 in main"

@[test] def a_report_has_eight_calls_and_cuts_a_long_name : IO Unit := do
  let scratch ← Scratch.empty "limits of a report"
  let long := "f".times 200
  let mut source :=
      s!"resource fn {long}(c: Read<F64<RR>, 1, 1>) -> Unit \{ expect(c, 0, 0, f64(2)); value \{ () } }\n"
  let mut callee := long
  for i in [0:9] do
    source :=
        source ++
            s!"resource fn g{i}(c: Read<F64<RR>, 1, 1>) -> Unit \{ call {callee}(c) -> (); value \{ () } }\n"
    callee := s!"g{i}"
  source := source ++ ENTRY.replace "// calls" "call g8(r) -> ();"
  scratch.writePackage "app" source ""
  let calls :=
      String.join ((Array.range 8).map (fun i => s!", called at {i + 2}:50 in g{i}")).toList
  expect! (← report scratch) == s!"1:248 in {"f".times 125}...{calls}"

@[test] def a_failed_check_of_run_time_extents_names_its_statement : IO Unit := do
  let scratch ← Scratch.empty "places with extents"
  scratch.writePackage "app" "resource fn main() -> Int {
    let n: Nat = value { 2 };
    runtime_allocate a: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_borrow w = write(a);
    runtime_fill(w, f64(3));
    runtime_release(w);
    runtime_borrow r = read(a);
    runtime_expect(r, 0, 0, f64(3));
    runtime_expect(r, 1, 0, f64(0));
    runtime_release(r); runtime_drop(a);
    value { 0 }
}"
      ""
  expect! (← report scratch) == "9:5 in main"

/-- Every extent leaves the program after its last use, so the size of the
module grows with the number of the extents and not with its square. -/
@[test] def many_run_time_extents_build_within_the_limits : IO Unit := do
  let scratch ← Scratch.empty "many extents"
  let program := fun (extents : Nat) => Id.run do
    let mut body := ""
    for i in [0:extents] do
      body := body ++ s!"    let n{i}: Nat = value \{ {i % 7 + 1} };
    runtime_allocate a{i}: F64<RR>[n{i}] runtime_layout(n{i}, 1, n{i}, false);
    runtime_borrow w{i} = write(a{i}); runtime_fill(w{i}, f64({i})); runtime_release(w{i});
    runtime_borrow r{i} = read(a{i}); runtime_expect(r{i}, {i % 7}, 0, f64({i})); runtime_release(r{i});
    runtime_drop(a{i});\n"
    return s!"resource fn main() -> Int \{\n{body}    value \{ 0 }\n}"
  let mut sizes := #[]
  for extents in #[25, 50, 100, 200] do
    scratch.writePackage "app" (program extents) ""
    let output ← (← scratch.cli).args #["check", "--llvm-preview", "--manifest-path"]
        |>.arg "app/Vastitas.toml"
        |>.args #["--target-triple", "aarch64-apple-darwin"]
        |>.args #["--data-layout", "e-m:o-i64:64-n32:64-S128"]
        |>.output
    success output
    sizes := sizes.push output.stdout.size
  for pair in sizes.windows 2 do
    expect! (← pair[1]?.must) < (← pair[0]?.must) * 9 / 4, s!"{repr sizes}"
  expect! (← scratch.checkBuildAndRun "app/Vastitas.toml") == exits 0
  -- The number of statements has a limit of its own.
  scratch.writePackage "app" (program 2000) ""
  discard <| expectCode (← scratch.checkManifest "app/Vastitas.toml") "E_RESOURCE_LIMIT"

end Vastitas.Test.StorageReports
