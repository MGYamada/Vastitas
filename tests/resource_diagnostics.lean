import tests.common

namespace Vastitas.Test.ResourceDiagnostics

open Lean (Json toJson)
open System (FilePath)

def STORAGE : String := "resource fn main() -> Int {
    allocate data: F64<RR>[1];
    borrow init = write(data, layout(0, 1, 1, 1, false));
    fill(init, f64(1));
    release(init);
    borrow reader = read(data, layout(0, 1, 1, 1, false));
    release(reader);
    drop(data);
    value { 42 }
}"

def NUMERICAL : String := "mod profiles;
resource fn main() -> Int {
    space v = linear(profiles::RealSmooth, 2);
    space u = linear(profiles::RealSmooth, 2);
    basis bv = basis(v);
    basis bu = basis(u);
    basis bv2 = basis(v);
    allocate data: F64<RR>[4];
    allocate result: F64<RR>[4];
    borrow init = write(data, layout(0, 2, 2, 2, false));
    fill(init, f64(1));
    release(init);
    borrow input = read(data, layout(0, 2, 2, 2, false));
    borrow output = write(result, layout(0, 2, 2, 2, false));
    map left = view(input, bv, bv);
    map right = view(input, bv, bv);
    map destination = view(output, bv, bv);
    gemm(left, right, destination, overwrite, NativeFast);
    release(output);
    release(input);
    drop(data);
    drop(result);
    value { 42 }
}"

def fixture (source : String) : IO Scratch := do
  let scratch ← Scratch.empty "resource diagnostics"
  discard <| scratch.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"diagnostics\"\nversion = \"0.1.0\"\nroot = \"src/main.vast\"\n"
  discard <| scratch.write "src/main.vast" source
  discard <| scratch.write "src/profiles/mod.vast"
      (← read "examples/packages/numerical/numerical/src/profiles/mod.vast")
  return scratch

def run (scratch : Scratch) (mode : String) : IO Output := do
  let mut command ← manifestCommand mode (scratch.path / "Vastitas.toml")
  if mode == "build" then
    command := command.arg "-o" |>.arg (scratch.path / "rejected-output")
  command.output

def location (file : String) (source : String) (marker : String) : IO String := do
  let before := source.cut 0 (← (source.offset? marker).must)
  let line := (before.toUTF8.data.filter (fun byte => byte == 10)).size + 1
  let column := (← (before.pieces '\n').back?.must).characters.size + 1
  return s!"{file}:{line}:{column}"

def assertPrimary (message : String) (file : String) (source : String) (marker : String)
    (code : String) : IO Unit := do
  let expected := s!"{(← location file source marker)}: {code}: "
  expect! (← message.textLines[0]?.must).contains expected, message

def assertNote (message : String) (file : String) (source : String) (marker : String)
    (note : String) : IO Unit := do
  let expected := s!"{(← location file source marker)}: note: {note}"
  expect! message.contains expected, s!"missing {expected}\n{message}"

def rejection (scratch : Scratch) (mode : String) : IO String := do
  let output ← run scratch mode
  expect! !output.success, s!"unexpected acceptance: {repr output}"
  expect! !(← (scratch.path / "rejected-output").pathExists)
  utf8 output.stderr

@[test] def storage_errors_locate_the_operation_and_name_the_actual_allocation_or_loan : IO Unit := do
  for (source, marker, code, notes) in #[
    (STORAGE.replace "    fill(init, f64(1));\n" "",
     "borrow reader",
     "E_RESOURCE_INIT",
     #[("allocate data", "borrowed allocation is `data`, introduced here")]),
    (STORAGE.replace "    release(reader);\n" "",
     "drop(data)",
     "E_RESOURCE_LOAN",
     #[
       ("borrow reader", "live loan preventing drop is `reader`, introduced here"),
       ("allocate data", "allocation owner is `data`, introduced here")]),
    (STORAGE.replace "    release(reader);"
         "    borrow writer = write(data, layout(0, 1, 1, 1, false));\n    release(reader);",
     "borrow writer",
     "E_RESOURCE_ALIAS",
     #[
       ("borrow reader", "conflicting loan is `reader`, introduced here"),
       ("allocate data", "borrowed allocation is `data`, introduced here")])] do
    -- Source offsets remain correct with non-ASCII text before the body.
    let source := s!"// 日本語の診断位置\n{source}"
    let scratch ← fixture source
    for mode in #["check", "build"] do
      let message ← rejection scratch mode
      assertPrimary message "main.vast" source marker code
      for (declaration, note) in notes do
        assertNote message "main.vast" source declaration note

@[test] def nested_unselected_arms_and_failed_joins_keep_their_own_locations : IO Unit := do
  let source := "resource fn main() -> Int {
    allocate data: F64<RR>[1];
    if true {
        if true { } else {
            borrow missing = read(data, layout(0, 1, 1, 1, false));
            release(missing);
        }
    } else { }
    drop(data);
    value { 42 }
}"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "borrow missing" "E_RESOURCE_INIT"
  assertNote message "main.vast" source "allocate data"
      "borrowed allocation is `data`, introduced here"
  let source := "resource fn main() -> Int {
    allocate data: F64<RR>[1];
    if true { drop(data); } else { }
    value { 42 }
}"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "if true" "E_RESOURCE_JOIN"

@[test] def numerical_mismatches_name_distinct_objects_and_bases_of_equal_dimension : IO Unit := do
  success (← run (← fixture NUMERICAL) "check")
  for (source, notes) in #[
    (NUMERICAL.replace "map right = view(input, bv, bv);" "map right = view(input, bu, bu);",
     #[
       ("basis bv =", "left source basis is `bv`, introduced here"),
       ("basis bu =", "right target basis is `bu`, introduced here"),
       ("space v =", "left source space is `v`, introduced here"),
       ("space u =", "right target space is `u`, introduced here")]),
    (NUMERICAL.replace "map destination = view(output, bv, bv);"
         "map destination = view(output, bv2, bv2);",
     #[
       ("basis bv2 =", "output source basis is `bv2`, introduced here"),
       ("basis bv =", "right source basis is `bv`, introduced here")])] do
    let scratch ← fixture source
    for mode in #["check", "build"] do
      let message ← rejection scratch mode
      assertPrimary message "main.vast" source "gemm(left" "E_NUMERICAL_TYPE"
      for (declaration, note) in notes do
        assertNote message "main.vast" source declaration note

@[test] def an_ended_loan_or_owner_names_the_statement_that_ended_it : IO Unit := do
  -- (change, primary place, code, place and text of the note) (#1170)
  for (source, marker, code, ended, note) in #[
    (STORAGE.replace "release(reader);" "release(reader); release(reader) ;",
     "release(reader) ;",
     "E_RESOURCE_LOAN",
     "release(reader);",
     "`reader` was released here"),
    (STORAGE.replace "release(init);" "release(init); fill(init, f64(2));",
     "fill(init, f64(2))",
     "E_RESOURCE_LOAN",
     "release(init);",
     "`init` was released here"),
    (STORAGE.replace "drop(data);" "move data -> other; drop(data); drop(other);",
     "drop(data)",
     "E_RESOURCE_MOVE",
     "move data",
     "`data` was moved to `other` here"),
    (STORAGE.replace "drop(data);" "drop(data); drop(data) ;",
     "drop(data) ;",
     "E_RESOURCE_MOVE",
     "drop(data);",
     "`data` was dropped here"),
    (STORAGE.replace "release(reader);"
         "if true { release(reader); } else { release(reader); } release(reader) ;",
     "release(reader) ;",
     "E_RESOURCE_LOAN",
     "release(reader); } else",
     "`reader` was released here"),
    -- A map, a vector and their loan are one storage with several names.
    (NUMERICAL.replace "release(output);" "release(destination); release(output);",
     "release(output)",
     "E_RESOURCE_LOAN",
     "release(destination)",
     "`output` was released here through its map `destination`"),
    (NUMERICAL.replace "release(output);" "release(output); release(destination);",
     "release(destination)",
     "E_RESOURCE_LOAN",
     "release(output)",
     "the storage of `destination` was released here through `output`"),
    (NUMERICAL.replace "release(input);" "release(left); release(right);",
     "release(right)",
     "E_RESOURCE_LOAN",
     "release(left)",
     "the storage of `right` was released here through its map `left`"),
    (NUMERICAL.replace "    gemm(" "    release(output) ;\n    gemm(",
     "gemm(left",
     "E_NUMERICAL_TYPE",
     "release(output) ;",
     "the storage of `destination` was released here through `output`")
  ] do
    let message ← rejection (← fixture source) "check"
    assertPrimary message "main.vast" source marker code
    assertNote message "main.vast" source ended note
  -- A branch before the loan can end another loan of the same name.
  let source :=
      STORAGE.replace "    borrow reader = read(data, layout(0, 1, 1, 1, false));\n"
          "    if true { borrow reader = read(data, layout(0, 1, 1, 1, false)); release(reader); } else { }
    borrow reader = read(data, layout(0, 1, 1, 1, false));
    fill(reader, f64(2));\n"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "fill(reader" "E_RESOURCE_ACCESS"
  expect! !message.contains "was released here", message
  -- A map of an ended branch does not lend its storage to a later loan with
  -- the same name (#1182).
  let source := "mod profiles;
resource fn main() -> Int {
    space v = linear(profiles::RealSmooth, 1);
    basis bv = basis(v);
    allocate data: F64<RR>[1];
    borrow input = write(data, layout(0, 1, 1, 1, false));
    if true { map reader = view(input, bv, bv); } else { }
    release(input);
    drop(data);
    allocate other: F64<RR>[1];
    borrow init = write(other, layout(0, 1, 1, 1, false));
    fill(init, f64(1));
    release(init);
    borrow reader = read(other, layout(0, 1, 1, 1, false));
    fill(reader, f64(2));
    release(reader);
    drop(other);
    value { 0 }
}"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "fill(reader" "E_RESOURCE_ACCESS"
  assertNote message "main.vast" source "borrow reader" "loan is `reader`, introduced here"
  expect! !message.contains "was released here", message
  -- A release in the other arm of a branch did not end this loan.
  let source :=
      STORAGE.replace "release(reader);" "if true { release(reader); } else { drop(data); }"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "drop(data)" "E_RESOURCE_LOAN"
  expect! !message.contains "was released here", message

@[test] def a_view_that_does_not_fit_its_loan_names_both_values : IO Unit := do
  -- (declaration of u, replaced view, primary message) (#1162)
  for (dimension, from', to, expected) in #[
    (3,
     "map right = view(input, bv, bv);",
     "map right = view(input, bu, bv);",
     "map does not fit its loan: the source basis has dimension 3, but the loan has 2 columns"),
    (1,
     "map right = view(input, bv, bv);",
     "map right = view(input, bu, bu);",
     "map does not fit its loan: the target basis has dimension 1, but the loan has 2 rows; the source basis has dimension 1, but the loan has 2 columns"),
    (2,
     "map right = view(input, bv, bv);",
     "vector right = view(input, bv);",
     "vector does not fit its loan: the number of columns of a vector is 1, but the loan has 2 columns")] do
    let source :=
        (NUMERICAL.replace "space u = linear(profiles::RealSmooth, 2);"
                s!"space u = linear(profiles::RealSmooth, {dimension});").replace from' to
    let message ← rejection (← fixture source) "check"
    assertPrimary message "main.vast" source to "E_NUMERICAL_TYPE"
    expect! (← message.textLines[0]?.must).endsWith expected, message

@[test] def imported_callee_body_failure_keeps_the_call_trace_and_unused_body_location : IO Unit := do
  let source :=
      "mod helper;\nresource fn main() -> Int {\n    call helper::broken() -> ();\n    value { 42 }\n}"
  let helper :=
      "pub resource fn broken() -> Unit {\n    allocate hidden: F64<RR>[1];\n    borrow bad = read(hidden, layout(0, 1, 1, 1, false));\n    value { () }\n}"
  let scratch ← fixture source
  discard <| scratch.write "src/helper/mod.vast" helper
  let message ← rejection scratch "check"
  assertPrimary message "helper/mod.vast" helper "borrow bad" "E_RESOURCE_INIT"
  assertNote message "main.vast" source "call helper" "resource callee was invoked here"
  assertNote message "helper/mod.vast" helper "allocate hidden"
      "borrowed allocation is `hidden`, introduced here"
  let unused := source.replace "    call helper::broken() -> ();\n" ""
  discard <| scratch.write "src/main.vast" unused
  let message ← rejection scratch "check"
  assertPrimary message "helper/mod.vast" helper "borrow bad" "E_RESOURCE_INIT"
  expect! !message.contains "resource callee was invoked here", message

@[test] def callee_input_contract_errors_point_at_the_actual_call : IO Unit := do
  let source := "resource fn main() -> Int {
    allocate data: F64<RR>[2];
    borrow init = write(data, layout(0, 2, 1, 2, false));
    fill(init, f64(1)); release(init);
    borrow input = read(data, layout(0, 2, 1, 2, false));
    call consume(input) -> ();
    release(input); drop(data);
    value { 42 }
}
resource fn consume(input: Read<F64<RR>, 1, 1>) -> Unit { value { () } }"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "call consume" "E_RESOURCE_TYPE"
  assertNote message "main.vast" source "borrow input" "call argument is `input`, introduced here"
  assertNote message "main.vast" source "resource fn consume"
      "while checking resource function `consume`"

@[test] def unreturned_owner_points_to_the_function_result : IO Unit := do
  let source :=
      "resource fn main() -> Int {\n    allocate forgotten: F64<RR>[1];\n    value { 42 }\n}"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "{ 42 }" "E_RESOURCE_ESCAPE"

@[test] def real_caller_layout_failure_names_the_callee_borrow_and_caller : IO Unit := do
  let source := "resource fn main() -> Int {
    allocate data: F64<RR>[8];
    borrow init = write(data, layout(0, 8, 1, 8, false));
    fill(init, f64(1)); release(init);
    borrow input = read(data, layout(8, 2, 2, 4, false));
    call inspect(input) -> ();
    release(input); drop(data);
    value { 42 }
}
resource fn inspect(input: Read<F64<RR>, 2, 2>) -> Unit {
    borrow child = read(input, layout(0, 2, 2, 2, false));
    release(child);
    value { () }
}"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "borrow child" "E_RESOURCE_REGION"
  assertNote message "main.vast" source "call inspect" "resource callee was invoked here"
  assertNote message "main.vast" source "input: Read" "parent loan is `input`, introduced here"

@[test] def vector_role_errors_report_the_actual_dual_and_primal_bases : IO Unit := do
  let source := "mod profiles;
resource fn main() -> Int {
    space v = linear(profiles::RealSmooth, 1);
    basis bv = basis(v);
    space vd = dual(v);
    basis bvd = derived(bv, vd);
    allocate input: F64<RR>[1];
    allocate output: F64<RR>[1];
    borrow init = write(input, layout(0, 1, 1, 1, false));
    fill(init, f64(1)); release(init);
    borrow reader = read(input, layout(0, 1, 1, 1, false));
    vector x = view(reader, bv);
    vector phi = view(reader, bvd);
    borrow out = write(output, layout(0, 1, 1, 1, false));
    evaluate(phi, x, out, overwrite, NativeFast);
    release(out); release(reader);
    drop(input); drop(output);
    value { 42 }
}"
  success (← run (← fixture source) "check")
  let swapped := source.replace "evaluate(phi, x," "evaluate(x, phi,"
  let message ← rejection (← fixture swapped) "check"
  assertPrimary message "main.vast" swapped "evaluate(x" "E_NUMERICAL_TYPE"
  assertNote message "main.vast" swapped "basis bv =" "left vector basis is `bv`, introduced here"
  assertNote message "main.vast" swapped "basis bvd ="
      "right vector basis is `bvd`, introduced here"
  let wrongBasis := source.replace "view(reader, bvd)" "view(reader, bv)"
  let message ← rejection (← fixture wrongBasis) "check"
  assertPrimary message "main.vast" wrongBasis "evaluate(phi" "E_NUMERICAL_TYPE"
  assertNote message "main.vast" wrongBasis "basis bv ="
      "left vector basis is `bv`, introduced here"
  assertNote message "main.vast" wrongBasis "vector phi" "left vector is `phi`, introduced here"

@[test] def runtime_ownership_errors_also_keep_source_names : IO Unit := do
  let source := "resource fn main() -> Int {
    let n: Nat = value { 2 };
    runtime_allocate data: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_borrow uninitialized = read(data);
    runtime_release(uninitialized); runtime_drop(data);
    value { 42 }
}"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "runtime_borrow" "E_RUNTIME_SHAPE"
  assertNote message "main.vast" source "runtime_allocate"
      "borrowed runtime allocation is `data`, introduced here"

@[test] def wide_call_argument_notes_do_not_hide_the_callee_context : IO Unit := do
  let values :=
      String.join ((Array.range 40).map (fun i => s!"    let n{i}: Nat = value \{ 0 };\n")).toList
  let arguments := ((Array.range 40).map (fun i => s!"n{i}")).joined ", "
  let parameters := ((Array.range 40).map (fun i => s!"p{i}: Nat")).joined ", "
  let source := s!"resource fn main() -> Int \{\n{values}
    allocate data: F64<RR>[2];
    borrow init = write(data, layout(0, 2, 1, 2, false));
    fill(init, f64(1)); release(init);
    borrow input = read(data, layout(0, 2, 1, 2, false));
    call consume_many({arguments}, input) -> ();
    release(input); drop(data);
    value \{ 42 }
}
resource fn consume_many({parameters}, input: Read<F64<RR>, 1, 1>) -> Unit \{ value \{ () } }"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "call consume_many" "E_RESOURCE_TYPE"
  assertNote message "main.vast" source "resource fn consume_many"
      "while checking resource function `consume_many`"
  expect! (message.textLines.filter (·.contains ": note: ")).size <= 32

@[test] def deep_rejected_calls_keep_the_failing_statement_with_bounded_notes : IO Unit := do
  let mut source := "resource fn main() -> Int { call f0() -> (); value { 42 } }\n"
  for i in [0:40] do
    source := source ++ s!"resource fn f{i}() -> Unit \{ call f{i + 1}() -> (); value \{ () } }\n"
  source :=
      source ++
      "resource fn f40() -> Unit {\n    allocate data: F64<RR>[1];\n    borrow bad = read(data, layout(0, 1, 1, 1, false));\n    value { () }\n}"
  let message ← rejection (← fixture source) "check"
  assertPrimary message "main.vast" source "borrow bad" "E_RESOURCE_INIT"
  expect! message.contains "borrowed allocation is `data`, introduced here", message
  expect! (message.textLines.filter (·.contains ": note: ")).size <= 32

end Vastitas.Test.ResourceDiagnostics
