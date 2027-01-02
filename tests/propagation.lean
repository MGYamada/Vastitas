import tests.common

/-! `?` in a function that the ordinary checker reads, at the public commands:
the positions of `?`, the order of the early returns, one value from both
checkers, loops and their ranks, the rules of the types, geometric objects,
macros and changed requests. -/
namespace Vastitas.Test.Propagation

open Lean (Json toJson)

/-- A loop that changes nothing. A function with it has a form of the ordinary
grammar alone, so the ordinary checker reads the function. -/
private def pad := "let mut pad = 0; while pad < 1 { pad = pad + 1; }"

/-- Functions that give a value or an error, and `show`, which gives one
number for both. The numbers of two errors differ. -/
private def helpers (loop : String) : String := s!"
fn check(n: Int) -> Result<Int, Nat> \{ {loop} if n < 0 \{ Err(nat(0 - n)) } else \{ Ok(n) } }
fn nat(n: Int) -> Nat \{ {loop} let mut k: Nat = 0; for i in 0..n \{ k = k + 1; } k }
fn show(r: Result<Int, Nat>) -> Int \{ {loop} match r \{ Ok(v) => v, Err(e) => 100 + int(e) } }
"

/-- Bodies of a function `f(a: Int, b: Int, c: Bool) -> Result<Int, Nat>`, each
with the arguments and the numbers that `show` gives for its results. -/
private def bodies : Array (String × Array (String × Nat)) := #[
  ("Ok(check(a)? + check(b)?)", #[("1, 2, true", 3), ("-1, -2, true", 101), ("1, -2, true", 102)]),
  ("Ok(check(a + check(b)?)?)", #[("1, 2, true", 3), ("-9, 2, true", 107), ("-9, -2, true", 102)]),
  ("let x = check(a)?; let y: Int = check(x - b)?; check(y)", #[("9, 4, true", 5), ("3, 4, true", 101)]),
  ("let mut x = a; x = check(b)? + x; x = x + 1; Ok(x)", #[("1, 2, true", 4), ("1, -2, true", 102)]),
  ("let _ = check(a)?; Ok(b)", #[("1, 7, true", 7), ("-1, 7, true", 101)]),
  -- An arm of a conditional and the right operand of `&&` and `||`.
  ("Ok(if c { check(a)? } else { b })", #[("-1, 7, false", 7), ("-1, 7, true", 101), ("5, 7, true", 5)]),
  ("let x = if c { check(a)? } else { check(b)? + 1 }; Ok(x)",
    #[("-1, 7, false", 8), ("7, -3, false", 103), ("7, -3, true", 7)]),
  ("if c { let _ = check(a)?; } else { let _ = check(b)?; } Ok(9)",
    #[("-1, 7, false", 9), ("-1, 7, true", 101), ("1, -2, false", 102)]),
  ("if c && check(a)? == 4 { Ok(1) } else { Ok(2) }",
    #[("-1, 0, false", 2), ("-1, 0, true", 101), ("4, 0, true", 1), ("5, 0, true", 2)]),
  ("if c || check(a)? == 4 { Ok(1) } else { Ok(2) }",
    #[("-1, 0, true", 1), ("-1, 0, false", 101), ("4, 0, false", 1), ("5, 0, false", 2)]),
  ("let t = c && check(a)? > 0 && check(b)? > 0; Ok(if t { 1 } else { 2 })",
    #[("-1, -2, false", 2), ("-1, -2, true", 101), ("0, -2, true", 2), ("3, -2, true", 102), ("3, 2, true", 1)]),
  ("let t = !(check(a)? > 3 || c) && !(check(b)? == 0); Ok(if t { 1 } else { 2 })",
    #[("-1, -2, true", 101), ("4, -2, false", 2), ("1, -2, true", 2), ("1, -2, false", 102), ("1, 2, false", 1)]),
  -- The subject and an arm of `match`.
  ("Ok(match Some(check(a)?) { Some(v) => v + check(b)?, None => 0 })", #[("3, 4, true", 7), ("3, -4, true", 104)]),
  ("let o: Option<Int> = if c { Some(a) } else { None }; Ok(match o { Some(v) => check(v)?, None => b })",
    #[("-1, 6, false", 6), ("-1, 6, true", 101), ("3, 6, true", 3)]),
  -- The items, the index and the value of a vector.
  ("let v = [check(a)?, 8, check(b)?]; Ok(match v[2] { Some(x) => x, None => 0 })",
    #[("1, 5, true", 5), ("-1, -5, true", 101), ("1, -5, true", 105)]),
  ("let v = [4, 5, 6]; Ok(match v[check(a)?] { Some(x) => x, None => 30 })",
    #[("1, 0, true", 5), ("3, 0, true", 30), ("-3, 0, true", 103)]),
  -- `Ok` and `Err` take their type from the context of the `?`.
  ("let n: Int = Ok(a)?; Ok(n + 1)", #[("4, 0, true", 5)]),
  ("let n: Int = if c { Ok(a) } else { Err(7) }?; Ok(n)", #[("4, 0, true", 4), ("4, 0, false", 107)]),
  ("let n: Int = { { { { { { { { { { { { Ok(a) } } } } } } } } } } } }?; Ok(n)", #[("4, 0, true", 4)]),
  -- The bounds and the body of `for`.
  ("let mut t = 0; for i in check(a)?..check(b)? { t = t + i; } Ok(t)",
    #[("2, 5, true", 9), ("-2, -5, true", 102), ("2, -5, true", 105)]),
  ("let mut t = 0; for i in 0..a { t = t + check(b - i)?; if t > 20 { break; } } Ok(t)",
    #[("3, 5, true", 12), ("9, 5, true", 101), ("9, 30, true", 30)]),
  ("let mut t = 0; for i in 0..a { for j in 0..b { if i * j > 11 { let _ = check(0 - i)?; } t = t + 1; } } Ok(t)",
    #[("4, 3, true", 12), ("9, 9, true", 102)]),
  -- A block with statements.
  ("let x = { let y = check(a)?; let z = check(b)?; y * z }; Ok(x)",
    #[("3, 4, true", 12), ("3, -4, true", 104), ("-3, -4, true", 103)])]

/-- A program that gives the number of the first wrong result, and 0 where all
of them are right. -/
private def table (loop : String) : String := Id.run do
  let mut functions := helpers loop
  let mut tests := ""
  let mut count := 0
  for (body, cases) in bodies, i in [:bodies.size] do
    functions := functions ++ s!"fn f{i}(a: Int, b: Int, c: Bool) -> Result<Int, Nat> \{ {loop} {body} }\n"
    for (arguments, expected) in cases do
      count := count + 1
      tests := tests ++ s!"    if wrong == 0 \{ if show(f{i}({arguments})) != {expected} \{ wrong = {count}; } }\n"
  return functions ++ s!"fn main() -> Int \{\n    {loop}\n    let mut wrong = 0;\n{tests}    wrong\n}"

/-- Each position of `?` has the first error in the order of evaluation, and a
part that the program does not reach returns none. The checker of macros and IO
gives the same results for the functions without a loop. -/
@[test] def both_checkers_return_the_first_error_of_each_position : IO Unit := do
  native (table pad) #[] (exits 0) "ordinary.vast"
  native (table "") #[] (exits 0) "tokens.vast"

/-- A `?` leaves every loop around it, and a loop with one still has its rank:
the comparisons beside the `?` in a condition count. -/
@[test] def an_error_leaves_the_loops_around_it : IO Unit := do
  let source := helpers pad ++ "
fn sum(limit: Int, from: Int) -> Result<Int, Nat> {
    let mut total = 0;
    let mut i = 0;
    while i < limit { total = total + check(from - i)?; i = i + 1; }
    Ok(total)
}
fn guarded(a: Int) -> Result<Int, Nat> {
    let mut i = 0;
    while 0 <= i && i < 50 && check(a)? > i && !(check(a - i)? == 3) { i = i + 1; }
    Ok(i)
}
fn negated(a: Int) -> Result<Int, Nat> {
    let mut i = 0;
    while !(i >= 50 || check(a - i)? < 2) { i = i + 1; }
    Ok(i)
}
fn nested(a: Int, low: Int) -> Result<Int, Nat> {
    let mut i = 0;
    let mut steps = 0;
    while i < a {
        let mut j = i;
        loop {
            if j <= 0 || check(j - low)? == 9 { break; }
            steps = steps + 1;
            j = j - 1;
        }
        i = i + 1;
        if check(steps)? > 90 { continue; }
        steps = steps + 1;
    }
    Ok(steps)
}
fn found(a: Int) -> Result<Int, Nat> {
    let mut i = 0;
    let first = loop { if i > 3 { break check(a)?; } i = i + 1; };
    Ok(first + i)
}
fn main() -> Int {
    let mut wrong = 0;
    while wrong < 0 { wrong = wrong + 1; }
    if show(sum(3, 5)) != 12 { wrong = 1; }
    if show(sum(9, 5)) != 101 { wrong = 2; }
    if show(guarded(8)) != 5 { wrong = 3; }
    if show(guarded(2)) != 2 { wrong = 4; }
    if show(guarded(-6)) != 106 { wrong = 5; }
    if show(negated(9)) != 8 { wrong = 6; }
    if show(negated(-9)) != 109 { wrong = 7; }
    if show(nested(4, 0)) != 10 { wrong = 8; }
    if show(nested(4, 2)) != 101 { wrong = 9; }
    if show(found(7)) != 11 { wrong = 10; }
    if show(found(-7)) != 107 { wrong = 11; }
    wrong
}"
  native source #[] (exits 0) "loops.vast"
  -- A bound that the loop computes again with a `?` is no bound that it keeps.
  let message ← reject (helpers pad ++ "fn f(a: Int) -> Result<Int, Nat> { let mut i = 0; while i < check(a)? { i = i + 1; } Ok(i) }
fn main() -> Int { 0 }") "E_TERMINATION" "bound.vast"
  expect! message.contains "termination could not be established", message

/-- The value and the error have any two part types, and the function can have
another type of its value. -/
@[test] def an_error_keeps_its_value : IO Unit := do
  let source := s!"
fn text(n: Int) -> Result<String, IOError> \{ {pad} if n < 0 \{ Err(IOError::OutOfRange) } else \{ Ok(\"abc\") } }
fn size(n: Int) -> Result<Nat, IOError> \{ {pad} Ok(text(n)?.byte_len() + 1) }
fn same(n: Int) -> Result<String, IOError> \{ {pad} let s = text(n)?; Ok(s) }
fn items(n: Int) -> Result<Vec<Int>, Pair<Int>> \{ {pad} if n < 0 \{ Err(pair(n, 9)) } else \{ Ok([n, 2]) } }
fn first(n: Int) -> Result<Option<Int>, Pair<Int>> \{ {pad} Ok(items(n)?[0]) }
fn byte(n: Int) -> Result<U8, I64> \{ {pad} if n < 0 \{ Err(-7) } else \{ Ok(200) } }
fn wide(n: Int) -> Result<Int, I64> \{ {pad} Ok(int(byte(n)?) + 1) }
fn main() -> Int \{
    {pad}
    let a = match size(1) \{ Ok(n) => int(n), Err(_) => 90 };
    let b = match size(-1) \{ Ok(_) => 90, Err(IOError::OutOfRange) => 5, Err(_) => 91 };
    let c = match same(1) \{ Ok(s) => if s == \"abc\" \{ 6 } else \{ 92 }, Err(_) => 93 };
    let d = match first(7) \{ Ok(Some(n)) => n, Ok(None) => 94, Err(_) => 95 };
    let e = match first(-3) \{ Ok(_) => 96, Err(p) => pair_first(p) + pair_second(p) };
    let f = match wide(1) \{ Ok(n) => n, Err(_) => 97 };
    let g = match wide(-1) \{ Ok(_) => 98, Err(n) => int(n) };
    a + b + c + d + e + f + g
}"
  -- 4 + 5 + 6 + 7 + 6 + 201 - 7.
  native source #[] (exits 222) "parts.vast"

/-- The rules of the types are those of the checker of macros and IO, with its
messages. -/
@[test] def the_operand_is_a_result_with_the_error_type_of_the_function : IO Unit := do
  for (parameter, result, body, code, text) in #[
      ("a: Int", "Result<Int, Nat>", "Ok(a?)", "E_TYPE", "the operand of ? must be a Result"),
      ("a: Option<Int>", "Result<Int, Nat>", "Ok(a?)", "E_TYPE", "the operand of ? must be a Result"),
      ("a: Result<Int, Nat>", "Result<Int, Nat>", "Ok(a??)", "E_TYPE", "the operand of ? must be a Result"),
      ("a: Result<Int, Nat>", "Result<Int, Int>", "Ok(a?)", "E_RESULT", "? needs a Result return with error type Nat"),
      ("a: Result<Int, IOError>", "Int", "a?", "E_RESULT", "? needs a Result return with error type IOError"),
      ("a: Result<Int, Nat>", "Option<Int>", "Some(a?)", "E_RESULT", "? needs a Result return with error type Nat")] do
    for loop in [pad, ""] do
      let message ← reject s!"fn f({parameter}) -> {result} \{ {loop} {body} }\nfn main() -> Int \{ 0 }" code "types.vast"
      expect! message.contains text, s!"{loop}: {message}"
  for body in ["c ? 1 : 0", "c ? g(1) : 0", "c ? n + 1 : 0", "c ? -1 : 0", "c ? (1) : 0", "c ? { let x: Int = 1; x } : 0",
      "c ? [1][0] : 0", "let x = c ? 1.5 : 2.5; 0", "let s = c ? \"a\" : \"b\"; 0"] do
    for loop in if body.contains '"' || body.contains '[' then [pad] else [pad, ""] do
      let message ← reject s!"fn g(n: Int) -> Int \{ n }\nfn f(n: Int, c: Bool) -> Int \{ {loop} {body} }\nfn main() -> Int \{ 0 }"
        "E_UNSUPPORTED" "choice.vast"
      expect! message.contains "`a ? b : c` is not supported; choose between values with `if … { … } else { … }`", s!"{body}: {message}"
  -- A `:` of the next statement belongs to no `?`.
  let message ← reject s!"fn f(r: Result<Int, Int>) -> Result<Int, Int> \{ {pad} let x = r? let y: Int = 3; Ok(x) }
fn main() -> Int \{ 0 }" "E_PARSE" "semicolon.vast"
  expect! message.contains "expected `;`, found `let`", message
  -- A `?` is no statement, also in a block of a statement.
  for body in ["r?; Ok(1)", "if c { r?; } Ok(1)", "if c { same(r)?; } Ok(1)", "while c { same(r)?; } Ok(1)"] do
    let message ← reject s!"fn same(r: Result<Int, Int>) -> Result<Int, Int> \{ {pad} r }
fn f(r: Result<Int, Int>, c: Bool) -> Result<Int, Int> \{ {pad} {body} }
fn main() -> Int \{ 0 }" "E_UNSUPPORTED" "statement.vast"
    expect! message.contains "expression statements are not supported", s!"{body}: {message}"

/-- An expansion can have a `?`, which returns from the function of the call. -/
@[test] def an_expansion_returns_from_the_function_of_its_call : IO Unit := do
  native ("macro get($x:expr) -> expr { quote { $x? } }
macro sum($x:expr, $y:expr) -> expr { quote { { let first = $x?; first + $y? } } }
" ++ helpers pad ++ "
fn f(n: Int) -> Result<Int, Nat> { let mut t = 0; let mut i = 0; while i < n { t = t + get!(check(3 - i)); i = i + 1; } Ok(t) }
fn g(a: Int, b: Int) -> Result<Int, Nat> { let mut i = 0; while i < 1 { i = i + 1; } Ok(sum!(check(a), check(b)) + i) }
fn main() -> Int {
    let mut wrong = 0;
    while wrong < 0 { wrong = wrong + 1; }
    if show(f(3)) != 6 { wrong = 1; }
    if show(f(9)) != 101 { wrong = 2; }
    if show(g(4, 5)) != 10 { wrong = 3; }
    if show(g(4, -5)) != 105 { wrong = 4; }
    if show(g(-4, -5)) != 104 { wrong = 5; }
    wrong
}") #[] (exits 0) "macros.vast"

/-- The cost of the pass has a bound: a function with many `?`, one after the
other, in one expression and in one condition. -/
@[test] def many_early_returns_stay_within_the_budgets : IO Unit := do
  for n in [25, 50, 100] do
    let steps := " ".intercalate ((List.range n).map fun i => s!"let x{i + 1} = check(x{i} + 1)?;")
    let sum := " + ".intercalate (List.replicate 40 "check(a)?")
    let test := " && ".intercalate (List.replicate 40 "check(a)? == a")
    native (helpers pad ++ s!"
fn long(a: Int) -> Result<Int, Nat> \{ {pad} let x0 = a; {steps} Ok(x{n} - a) }
fn wide(a: Int) -> Result<Int, Nat> \{ {pad} Ok({sum}) }
fn both(a: Int) -> Result<Int, Nat> \{ {pad} if {test} \{ Ok(1) } else \{ Ok(2) } }
fn main() -> Int \{ {pad} show(long(3)) + show(wide(1)) + show(both(6)) }") #[] (exits (n + 41)) "many.vast"

/-- Build the program `source` of a package with `std` and `monad`, run it and
give its exit code, or the error of the compiler. -/
private def packaged (source : String) : IO (Except String UInt32) := do
  let s ← Scratch.empty "propagation package"
  s.writePackage "app" ("use std::geometry::scheme as scheme;\nuse monad::float;\nuse monad::newmath;\n" ++ helpers pad ++ source)
    s!"std = \{ path = \"{(← root) / "stdlib"}\" }\nmonad = \{ path = \"{(← root) / "monad"}\" }"
  let program := s.path / "program"
  let output ← ((← s.cli).args #["build", "--manifest-path", "app/Vastitas.toml", "-o", program.toString]).output
  if !output.success then return .error (← utf8 output.stderr)
  return .ok (← IO.Process.output { cmd := program.toString }).exitCode

/-- A `?` in a floating-point block and in scoped division, and after the
geometric objects of the function. A piece of control flow carries plain values
and creates no geometric object, so what follows a `?` creates none. -/
@[test] def an_early_return_stands_beside_blocks_and_objects : IO Unit := do
  let program := fun (body main : String) =>
    s!"fn f(a: Int) -> Result<Int, Nat> \{ {pad} {body} }\nfn main() -> Int \{ {pad} {main} }"
  let opened := "let made = scheme::pointed(3); unpack made as { witness: X, fields: [q] };"
  for (body, expected) in #[
      ("let x = float NativeFast { floor_int(f64_of_int(check(a)?) * 2.0) }; Ok(x)", 111),
      ("let mut x = 2; float NativeFast { x = x + floor_int(f64_of_int(check(a)?)); } Ok(x)", 109),
      ("Ok(newmath 1 { check(a)? / 0 })", 107),
      (s!"{opened} let n = check(a)?; let r = scheme::apply(scheme::id(X), q); Ok(n + int(scheme::dim(X)))", 110),
      (s!"let m = \{ {opened} int(scheme::dim(X)) }; Ok(m + check(a)?)", 110)] do
    match ← packaged (program body "show(f(4)) + show(f(-3))") with
    | .ok code => expect! code == expected, s!"{body}: {code}"
    | .error message => expect! false, message
  for (body, text) in #[
      (s!"let n = check(a)?; {opened} Ok(n + int(scheme::dim(X)))",
        "a function cannot create or unpack geometric objects after a `?`; write these steps before it"),
      ("let made = scheme::pointed(3); let n = check(a)?; unpack made as { witness: X, fields: [q] }; Ok(n + int(scheme::dim(X)))",
        "a function cannot create or unpack geometric objects after a `?`; write these steps before it"),
      ("let made = scheme::pointed(3); let n = check(a)?; unpack made as { witness: X, fields: [q] }; Ok(check(n)? + int(scheme::dim(X)))",
        "`?` is not available after this `unpack`; write the `unpack` before the first `?`, at the top level of the function"),
      (s!"let m = \{ {opened} check(a)? + int(scheme::dim(X)) }; Ok(m)",
        "`?` is not available after this `unpack`; write the `unpack` before the first `?`, at the top level of the function"),
      (s!"{opened} let Z = if a > 0 \{ let n = check(a)?; X } else \{ X }; Ok(int(scheme::dim(Z)))",
        "`?` is not available inside a conditional whose value is a geometric object; write the `?` before it"),
      (s!"{opened} let Z = if a > 0 && check(a)? > 3 \{ X } else \{ X }; Ok(int(scheme::dim(Z)))",
        "`?` is not available inside a conditional whose value is a geometric object; write the `?` before it")] do
    match ← packaged (program body "show(f(4))") with
    | .ok code => expect! false, s!"{body}: {code}"
    | .error message => expect! message.contains "E_UNSUPPORTED" && message.contains text, message

/-- A `?` has the calls of the runtime that a `match` with the early value
has. Where the function returns the type of the operand, the result itself
goes back, and no step reads its error or builds a second result. -/
@[test] def the_text_builds_no_second_result : IO Unit := do
  let s ← Scratch.empty "propagation preview"
  let calls := fun (body : String) => do
    let file ← s.write "preview.vast" s!"
fn check(n: Int) -> Result<Int, Nat> \{ {pad} if n < 0 \{ Err(3) } else \{ Ok(n) } }
fn count(n: Int) -> Result<Nat, Nat> \{ {pad} if n < 0 \{ Err(3) } else \{ Ok(7) } }
fn f(a: Int) -> Result<Int, Nat> \{ {pad} {body} }
fn main() -> Int \{ {pad} match f(4) \{ Ok(v) => v, Err(_) => 0 } }"
    let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
      "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
    success output
    let text ← utf8 output.stdout
    return #["is_ok", "get_ok", "get_err", "ok", "err"].map fun name =>
      (text.splitOn s!" @vastitas_result_{name}_v1(").length - 1
  let same ← calls "let n = check(a)?; Ok(n + 1)"
  let written ← calls "match check(a) { Ok(n) => Ok(n + 1), Err(e) => Err(e) }"
  expect! written == (same.zip #[0, 0, 1, 0, 1]).map (fun (calls, more) => calls + more), s!"{same} {written}"
  let other ← calls "let n = count(a)?; Ok(int(n) + 1)"
  expect! other == (← calls "match count(a) { Ok(n) => Ok(int(n) + 1), Err(e) => Err(e) }"), s!"{other}"

/-- The kernel reads each `?` again from the source text. -/
@[test] def a_changed_question_mark_does_not_match_its_source : IO Unit := do
  let source := s!"fn f(r: Result<Int, Nat>) -> Result<Int, Nat> \{ {pad} let x: Int = (r?); Ok(x + r?) }
fn main() -> Int \{ 0 }"
  let request ← request source "changed.vast"
  expect! (← kernel request "check")["ok"] == true
  let body := fun (raw : Place) => (flatModule raw)["functions"][0]["body"]
  let original ← (body (← Place.of request)).get
  let place := "/result/args/0/right"
  let part := original.pointer
  expect! (← part s!"{place}/kind") == json% "propagate", original.compress
  let refused := fun (label : String) (edits : Array (String × Json)) (code : String) => do
    let changed ← Place.of original
    for (path, value) in edits do (← changed.pointer path).set value
    let raw ← Place.of request
    (body raw).set (← changed.get)
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"
  refused "no `?`" #[(place, ← part s!"{place}/operand")] "E_TYPE"
  refused "another operand" #[(s!"{place}/operand/name", json% "x")] "E_TYPE"
  refused "a `?` for a variable" #[("/result/args/0/left", ← part place)] "E_FUNCTION_SOURCE"
  refused "a longer `?`" #[(s!"{place}/span/end", toJson ((← (part s!"{place}/span/end")).getNat?.toOption.getD 0 + 1))]
    "E_FUNCTION_SOURCE"
  refused "a field more" #[(place, (← part place).setObjVal! "name" (json% "r"))] "E_PROTOCOL"
  refused "no operand" #[(s!"{place}/operand", Json.null)] "E_PROTOCOL"

end Vastitas.Test.Propagation
