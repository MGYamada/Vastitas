import tests.common

/-! Results of the pure language at the public commands: `Ok`, `Err` and
`match`, the types of the two parts, refused programs, the checker that reads
each function, values that pass between the two checkers and changed
requests. The Lean regression `VastitasPublicTest.ResultRegression` changes
the Core terms. -/
namespace Vastitas.Test.Results

open Lean (Json toJson)

/-- A loop that changes nothing. A function with it has a form of the ordinary
grammar alone, so the ordinary checker reads the function. -/
private def pad := "let mut pad = 0; while pad < 1 { pad = pad + 1; }"

/-- `f` with the parameter `parameter`, the result type `result` and the body
`body` after a loop, and a `main` that returns 0. -/
private def unit (parameter result body : String) : String :=
  s!"fn f({parameter}) -> {result} \{ {pad} {body} }\nfn main() -> Int \{ 0 }\n"

@[test] def a_result_carries_a_value_or_an_error : IO Unit := do
  let source := s!"
fn quotient(a: Int, b: Int) -> Result<Int, Int> \{
    {pad}
    if b == 0 \{ Err(a) } else \{ Ok(a / b) }
}
fn count(limit: Int) -> Result<Nat, Int> \{
    let mut n: Nat = 0;
    let mut k = 0;
    while k < limit \{ n = n + 1; k = k + 1; }
    if limit < 0 \{ Err(limit) } else \{ Ok(n) }
}
fn main() -> Int \{
    {pad}
    let a = match quotient(84, 4) \{ Ok(q) => q, Err(e) => 0 - e };
    let b = match quotient(5, 0) \{ Ok(q) => q, Err(e) => 0 - e };
    let c = match count(7) \{ Ok(n) => int(n), Err(e) => e };
    let d = match count(0 - 3) \{ Ok(n) => int(n), Err(e) => e };
    let kept: Result<Int, Int> = if a > b \{ Ok(a) } else \{ Err(b) };
    let e = match kept \{ Err(_) => 100, Ok(v) => v };
    a + b + c + d + e
}"
  -- 21 - 5 + 7 - 3 + 21.
  native source #[] (exits 41) "result.vast"

/-- The value and the error are integers, integers of a fixed width, pairs,
vectors and options, and a pattern reads through them. -/
@[test] def a_result_holds_the_objects_of_the_exact_runtime : IO Unit := do
  let source := s!"
fn find(items: Vec<Int>, wanted: Int) -> Result<Option<Nat>, Pair<Int>> \{
    let mut at: Option<Nat> = None;
    let mut i: Nat = 0;
    let n = len(items);
    while i < n \{
        at = match get(items, int(i)) \{ Some(item) => if item == wanted \{ Some(i) } else \{ at }, None => at };
        i = i + 1;
    }
    if wanted < 0 \{ Err(pair(wanted, int(len(items)))) } else \{ Ok(at) }
}
fn byte(n: Int) -> Result<U8, I64> \{ {pad} if n < 256 \{ Ok(7) } else \{ Err(-9) } }
fn rest(n: Int) -> Result<Vec<Int>, Nat> \{ {pad} if n < 0 \{ Err(3) } else \{ Ok([n, n + 1]) } }
fn main() -> Int \{
    {pad}
    let items = [4, 8, 15];
    let a = match find(items, 15) \{ Ok(Some(i)) => int(i), Ok(None) => 50, Err(p) => 60 };
    let b = match find(items, 9) \{ Ok(Some(i)) => int(i), Ok(None) => 50, Err(p) => 60 };
    let c = match find(items, 0 - 2) \{ Ok(_) => 70, Err(p) => pair_first(p) + pair_second(p) };
    let d = match byte(5) \{ Ok(value) => int(value), Err(code) => int(code) };
    let e = match byte(500) \{ Ok(value) => int(value), Err(code) => int(code) };
    let f = match rest(20) \{ Ok(values) => int(len(values)), Err(n) => int(n) };
    let g = match rest(0 - 1) \{ Ok(values) => int(len(values)), Err(n) => int(n) };
    a + b + c + d + e + f + g
}"
  -- 2 + 50 + 1 + 7 - 9 + 2 + 3.
  native source #[] (exits 56) "parts.vast"

/-- An arm is evaluated only for the value that its pattern reads, and the
subject once. -/
@[test] def a_match_on_a_result_evaluates_its_subject_once_and_one_arm : IO Unit := do
  let source := s!"
fn step(n: Int) -> Result<Int, Int> \{ {pad} if n / 2 * 2 == n \{ Ok(n / 2) } else \{ Err(n - 1) } }
fn steps(start: Int) -> Int \{
    let mut n = start;
    let mut count = 0;
    let mut fuel = 64;
    while fuel > 0 \{
        fuel = fuel - 1;
        if n > 0 \{
            n = match step(n) \{ Ok(half) => half, Err(less) => less };
            count = count + 1;
        }
    }
    count
}
fn guarded(r: Result<Int, Int>) -> Int \{
    {pad}
    match r \{ Ok(d) => 100 / d, Err(e) => 7 + e }
}
fn main() -> Int \{ {pad} steps(40) * 10 + guarded(Err(0)) + guarded(Ok(50)) }"
  -- 40, 20, 10, 5, 4, 2, 1, 0: seven steps. The arm of `Ok` does not divide by the default value 0.
  native source #[] (exits 79) "once.vast"

@[test] def a_match_on_a_result_is_exhaustive_and_has_no_dead_arm : IO Unit := do
  for (parameter, body, code, text) in #[
      ("r: Result<Int, Int>", "match r { Ok(x) => x }", "E_MATCH", "nonexhaustive match"),
      ("r: Result<Int, Int>", "match r { Err(x) => x }", "E_MATCH", "nonexhaustive match"),
      ("r: Result<Option<Int>, Int>", "match r { Ok(Some(x)) => x, Err(e) => e }", "E_MATCH", "nonexhaustive match"),
      ("r: Result<Int, Option<Int>>", "match r { Ok(x) => x, Err(None) => 0 }", "E_MATCH", "nonexhaustive match"),
      ("r: Result<Int, Int>", "match r { Ok(x) => x, Ok(y) => y, Err(e) => e }", "E_MATCH", "unreachable match arm"),
      ("r: Result<Int, Int>", "match r { Ok(x) => x, Err(e) => e, _ => 0 }", "E_MATCH", "unreachable match arm"),
      ("r: Result<Int, Int>", "match r { _ => 1, Err(e) => e }", "E_MATCH", "unreachable match arm"),
      ("r: Result<Option<Int>, Int>", "match r { Ok(_) => 1, Ok(None) => 2, Err(e) => e }", "E_MATCH",
        "unreachable match arm"),
      ("r: Result<Int, Int>", "match r { }", "E_MATCH", "empty match"),
      ("r: Result<Int, Int>", "match r { Some(x) => x, None => 0 }", "E_TYPE",
        "the pattern `Some(…)` reads an option; the value has the type `Result<Int, Int>`"),
      ("o: Option<Int>", "match o { Ok(x) => x, None => 0 }", "E_TYPE",
        "the pattern `Ok(…)` reads a result; the value has the type `Option<Int>`"),
      ("b: Bool", "match b { Err(x) => x, true => 0 }", "E_TYPE",
        "the pattern `Err(…)` reads a result; the value has the type `Bool`"),
      ("r: Result<Int, Int>", "match r { Ok(x) => x, Err(e) => true }", "E_TYPE", "expected Int, found Bool"),
      ("r: Result<Int, Int>", "match r { Ok(pad) => pad, Err(e) => e }", "E_DUPLICATE",
        "binding 'pad' is already in scope"),
      ("r: Result<Int, Int>", "match r { Ok(0) => 0, Err(e) => e }", "E_PARSE", "expected a pattern"),
      ("n: Int", "match n { x => x }", "E_TYPE",
        "`match` reads a `Bool`, an `Option`, a `Result` or an `IOError`; the value has the type `Int`")] do
    let message ← reject (unit parameter "Int" body) code "match.vast"
    expect! message.contains text, message

/-- The value and the error have an object of the exact runtime. A result is
none, so no option and no result holds a result. `Ok` and `Err` take the type
of the other part from the context. -/
@[test] def a_result_has_two_part_types : IO Unit := do
  let held := "`Nat`, `Int`, an integer of a fixed width, `ErrorKind`, `UTF8Error`, `IOError`, `String`, a pair, a vector or an option"
  for (parameter, result, body, code, text) in #[
      ("r: Result<Bool, Int>", "Int", "1", "E_UNSUPPORTED",
        s!"type `Result<Bool, Int>` is not supported: the value and the error of a result are {held}"),
      ("r: Result<Int, Unit>", "Int", "1", "E_UNSUPPORTED", "type `Result<Int, Unit>` is not supported"),
      ("n: Int", "Result<F64<RR>, Int>", "Err(n)", "E_UNSUPPORTED", "is not supported"),
      ("r: Result<Result<Int, Int>, Int>", "Int", "1", "E_UNSUPPORTED",
        s!"type `Result<Result<Int, Int>, Int>` is not supported: the value and the error of a result are {held}"),
      ("r: Result<Int, Result<Int, Int>>", "Int", "1", "E_UNSUPPORTED",
        "type `Result<Int, Result<Int, Int>>` is not supported"),
      ("o: Option<Result<Int, Int>>", "Int", "1", "E_UNSUPPORTED",
        s!"type `Option<Result<Int, Int>>` is not supported: the payload of an option is {held}"),
      ("r: Result<Option<Bool>, Int>", "Int", "1", "E_UNSUPPORTED",
        s!"type `Result<Option<Bool>, Int>` is not supported: the payload of an option is {held}"),
      -- A part that is no pure value has the same code, from the parser.
      ("r: Result<Scheme, Int>", "Int", "1", "E_UNSUPPORTED", s!"the value and the error of a result are {held}"),
      ("r: Result<Int, Fn<Int, Int>>", "Int", "1", "E_UNSUPPORTED", s!"the value and the error of a result are {held}"),
      ("n: Int", "Int", "let r = Ok(n); n", "E_TYPE", "`Ok` takes the type of its error from its context"),
      ("n: Int", "Int", "let r = Err(n); n", "E_TYPE", "`Err` takes the type of its value from its context"),
      ("n: Int", "Int", "let o: Option<Int> = Ok(n); n", "E_TYPE", "`Ok` takes the type of its error from its context"),
      ("n: Int", "Result<Int, Int>", "Ok(true)", "E_TYPE", "expected Int, found Bool"),
      ("n: Nat", "Result<Int, Int>", "Err(n)", "E_TYPE", "expected Int, found Nat"),
      ("n: Int", "Result<Int, Int>", "Ok(n, n)", "E_ARITY", "Ok expects 1 argument, found 2"),
      ("n: Int", "Result<Int, Int>", "Err()", "E_ARITY", "Err expects 1 argument, found 0"),
      ("r: Result<Int, Int>", "Result<Int, Nat>", "r", "E_TYPE", "Result<Int, Nat>"),
      ("r: Result<Int, Int>", "Result<Nat, Int>", "r", "E_TYPE", "Result<Nat, Int>")] do
    let message ← reject (unit parameter result body) code "parts.vast"
    expect! message.contains text, message
  -- A literal takes its type from the part that the context names.
  native s!"fn f(n: Int) -> Result<U8, I64> \{ {pad} if n < 0 \{ Err(-7) } else \{ Ok(200) } }
fn main() -> Int \{
    {pad}
    let a = match f(1) \{ Ok(value) => int(value), Err(code) => int(code) };
    let b = match f(0 - 1) \{ Ok(value) => int(value), Err(code) => int(code) };
    a + b - 151
}" #[] (exits 42) "literals.vast"
  let message ← reject (unit "n: Int" "Result<U8, I64>" "Ok(256)") "E_TYPE" "range.vast"
  expect! message.contains "U8 literal out of range", message

/-- A type of the source has 64 levels at most, and a result is one level
above the deeper of its two parts. -/
@[test] def a_result_type_nests_to_the_limit_of_types : IO Unit := do
  let written := fun (n : Nat) =>
    let type := "".intercalate (List.replicate n "Option<") ++ "Int" ++ "".intercalate (List.replicate n ">")
    unit s!"r: Result<{type}, Int>" "Int" "match r { Ok(_) => 3, Err(e) => e }"
  expect! (← check (written 62) "written.vast").success
  let message ← reject (written 63) "E_LIMIT" "long.vast"
  expect! message.contains "nesting exceeds the supported limit of 64", message
  let built := fun (n : Nat) =>
    let steps := " ".intercalate ((List.range n).map fun i => s!"let a{i + 1} = Some(a{i});")
    let type := "".intercalate (List.replicate 62 "Option<") ++ "Int" ++ "".intercalate (List.replicate 62 ">")
    s!"fn f(r: Result<{type}, Int>) -> Int \{ {pad} match r \{ Ok(_) => 3, Err(e) => e } }
fn main() -> Int \{ {pad} let a0 = 1; {steps} f(Ok(a{n})) }"
  native (built 62) #[] (exits 3) "built.vast"

/-- A declaration or a binding with the name of a constructor keeps the name. -/
@[test] def a_declared_name_is_no_constructor : IO Unit := do
  native s!"fn Ok(n: Int) -> Int \{ n + 1 }
fn Err(n: Int) -> Int \{ n + 2 }
fn f(n: Int) -> Int \{ {pad} Ok(n) + Err(n) }
fn main() -> Int \{ f(20) - 1 }" #[] (exits 42) "declared.vast"
  native s!"fn f(n: Int) -> Int \{ {pad} let Ok = n + 2; let Err = 1; Ok - Err }
fn main() -> Int \{ f(41) }" #[] (exits 42) "bound.vast"

/-- A function without a form of the ordinary grammar alone stays with the
checker of macros and IO, which reads a `Result<Bool, Int>`. The same function
with a loop goes to the ordinary checker, which has no such value type. -/
@[test] def a_function_without_a_loop_keeps_its_checker : IO Unit := do
  let source := fun (loop : String) => s!"
fn pick(r: Result<Bool, Int>) -> Int \{ {loop} match r \{ Ok(b) => if b \{ 1 } else \{ 2 }, Err(e) => e } }
fn main() -> Int \{ pick(Ok(false)) * 10 + pick(Err(3)) }"
  native (source "") #[] (exits 23) "kept.vast"
  let message ← reject (source pad) "E_UNSUPPORTED" "moved.vast"
  expect! message.contains "type `Result<Bool, Int>` is not supported", message

/-- A result is one object for both routes of compilation: a function with
macros or IO passes one to a function with a loop and reads the one that it
returns. -/
@[test] def a_result_passes_between_the_two_checkers : IO Unit := do
  let source := s!"
fn looped(n: Int) -> Result<Int, Int> \{ {pad} if n < 0 \{ Err(0 - n) } else \{ Ok(n) } }
fn take(r: Result<Int, Int>) -> Int \{ {pad} match r \{ Ok(v) => v, Err(e) => 0 - e } }
fn deep(r: Result<Option<I64>, Vec<Int>>) -> Result<Option<I64>, Vec<Int>> \{ {pad} r }
fn main() -> Int \{
    let a = match looped(0 - 30) \{ Ok(v) => v, Err(e) => e };
    let b = match looped(5) \{ Ok(v) => v, Err(e) => e };
    let given: Result<Int, Int> = Err(0 - 4);
    let c = take(given) + take(Ok(2));
    let first: Result<Option<I64>, Vec<Int>> = Ok(Some(1));
    let d = match deep(first) \{ Ok(Some(v)) => int(v), Ok(None) => 50, Err(items) => 60 };
    let second: Result<Option<I64>, Vec<Int>> = Err([7, 8]);
    let e = match deep(second) \{ Ok(_) => 70, Err(items) => 0 };
    a + b + c + d + e
}"
  -- 30 + 5 + (4 + 2) + 1 + 0.
  native source #[] (exits 42) "crossing.vast"

/-- A part of a result follows the rules of its type. A module that declares
one of the five names of the integer types of a fixed width has no such type
as a part. `int` reads a part of such a type that an arm gives. A lambda
builds and reads a result, and a binding around it with the name of a
constructor is a capture. -/
@[test] def a_part_of_a_result_follows_the_rules_of_its_type : IO Unit := do
  let hierarchy := "abstract type U8;\nsubtype Nat <: U8;\nsubtype Int <: U8;\n"
  for parameter in ["r: Result<U8, Int>", "r: Result<Int, U8>", "r: Result<Int, Option<U8>>",
      "r: Result<Option<Option<U8>>, I64>"] do
    let message ← reject (hierarchy ++ s!"fn g({parameter}) -> Int \{ {pad} 7 }\nfn main() -> Int \{ 7 }") "E_TYPE"
      "taken.vast"
    expect! message.contains "which has no integer type `U8`", s!"{parameter}: {message}"
  native s!"
fn value(r: Result<I64, Int>) -> Int \{ {pad} int(match r \{ Ok(v) => v, Err(e) => 7 }) }
fn error(r: Result<Int, U8>) -> Int \{ {pad} int(match r \{ Err(e) => e, Ok(v) => 2 }) }
fn both(r: Result<U8, I64>) -> Int \{ {pad} match r \{ Ok(b) => int(b), Err(e) => int(e) } }
fn main() -> Int \{
    {pad}
    let a: Result<I64, Int> = Ok(30);
    let b: Result<Int, U8> = Err(200);
    let c: Result<U8, I64> = Err(-197);
    value(a) + value(Err(1)) + error(b) + error(Ok(1)) + both(c)
}" #[] (exits 42) "parts.vast"
  -- 30 + 7 + 200 + 2 - 197.
  let lambda := "fn(x: Int) -> Int { let r: Result<Int, Int> = if x > 3 { Ok(x) } else { Err(x) }; " ++
    "match r { Ok(v) => v, Err(e) => 30 + e } }"
  native s!"fn call(f: Fn<Int, Int>, x: Int) -> Int \{ f(x) }
fn main() -> Int \{ {pad} call({lambda}, 5) + call({lambda}, 2) }" #[] (exits 37) "lambda.vast"
  let message ← reject s!"fn call(f: Fn<Int, Int>, x: Int) -> Int \{ f(x) }
fn main() -> Int \{ {pad} let Ok = 3; call(fn(x: Int) -> Int \{ Ok + x }, 5) }" "E_CAPTURE" "captured.vast"
  expect! message.contains "independent lambda cannot capture `Ok`", message

/-- No stream shows a result. A file with a result type is a file with macros
or IO, where a function has no `show_or_exit`. An ordinary module that shows
the result of a function of another package is refused by the type of the
value, for each of the two calls that write a value. -/
@[test] def a_stream_shows_no_result : IO Unit := do
  let message ← reject s!"fn made() -> Result<Int, Int> \{ {pad} Ok(1) }
fn main() -> StdIO<Int> \{
    StdIO::from_fn(fn(log: &mut StdErr) -> Int !\{io.stderr(log)} \{ let y = log.show_or_exit(made()); 0 })
}" "E_NAME" "shown.vast"
  expect! message.contains "unsupported operation '.show_or_exit'", message
  let s ← Scratch.empty "result stream"
  s.writePackage "library" s!"pub fn made() -> Result<Int, Int> \{ {pad} Ok(1) }" ""
  for (call, program) in #[
      ("show_or_exit", "fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let y = log.show_or_exit(library::made()); 0 }"),
      ("write_line_or_exit",
        "fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(library::made()); 0 }")] do
    s.writePackage "app" s!"fn main() -> StdIO<Int> \{ StdIO::from_fn({program}) }" "library = { path = \"../library\" }"
    let output ← (← s.cli).args #["check", "--manifest-path", "app/Vastitas.toml"] |>.output
    expect! !output.success, call
    let message ← utf8 output.stderr
    expect! message.contains "E_TYPE" &&
      message.contains s!"`{call}` cannot display a value of type Result<Int, Int>", message

@[test] def the_text_names_each_step_on_a_result : IO Unit := do
  let s ← Scratch.empty "result preview"
  let file ← s.write "preview.vast" s!"
fn keep(n: Int) -> Result<Int, Pair<Int>> \{ {pad} if n > 0 \{ Ok(n) } else \{ Err(pair(n, n)) } }
fn open(r: Result<Int, Pair<Int>>) -> Int \{ {pad} match r \{ Ok(n) => n, Err(p) => pair_first(p) } }
fn main() -> Int \{ open(keep(5)) + open(keep(0 - 5)) }"
  let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
    "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
  success output
  let text ← utf8 output.stdout
  for part in #["declare ptr @vastitas_result_ok_v1(ptr)", "declare ptr @vastitas_result_err_v1(ptr)",
      "declare i32 @vastitas_result_is_ok_v1(ptr)", "declare ptr @vastitas_result_get_ok_v1(ptr, i32)",
      "declare ptr @vastitas_result_get_err_v1(ptr, i32)",
      " ; step.result_ok:Int:Pair<Int> ", " ; step.result_err:Int:Pair<Int> ", " ; step.result_is_ok:Int:Pair<Int> ",
      ", i32 0) ; step.result_get_ok:Int:Pair<Int> ", ", i32 1) ; step.result_get_err:Int:Pair<Int> "] do
    expect! text.contains part, part

/-- The kernel reads the patterns and the arms again from the source text. -/
@[test] def a_changed_match_in_the_request_does_not_match_its_source : IO Unit := do
  let source := s!"fn f(r: Result<Option<Int>, Int>, s: Result<Option<Int>, Int>) -> Int \{ {pad} match r \{ Ok(Some(n)) => n, Ok(None) => 1, Err(e) => e } }
fn main() -> Int \{ 0 }"
  let request ← request source "changed.vast"
  expect! (← kernel request "check")["ok"] == true
  let body := fun (raw : Json) => do
    let raw ← Place.of raw
    (flatModule raw)["functions"][0]["body"].take
  let original ← body request
  let part := fun (path : String) => original.pointer s!"/result/{path}"
  let any := fun (path : String) => do
    return Json.mkObj [("kind", "bind"), ("name", "_"), ("span", ← part s!"{path}/span")]
  -- A request that the checker would accept by itself, with another text
  -- than the source: the tokens of the function decide.
  let other : Array (String × Array (String × Json)) :=
      #[
        ("another name", #[("arms/0/pattern/payload/payload/name", json% "m"), ("arms/0/value/name", json% "m")]),
        ("arms in another order", #[("arms/1", ← part "arms/2"), ("arms/2", ← part "arms/1")]),
        ("a name for a value", #[("arms/1/pattern/payload", ← any "arms/1/pattern/payload")]),
        ("another subject", #[("scrutinee/name", json% "s")]),
        ("another value", #[("arms/1/value/value", json% "2")])]
  -- A request that the reader or the checker refuses before the tokens.
  let refused : Array (String × Array (String × Json) × String) :=
      #[
        ("an unknown pattern", #[("arms/2/pattern/kind", json% "failure")], "E_PROTOCOL"),
        ("a pattern without its payload", #[("arms/1/pattern/payload/kind", json% "ok")], "E_PROTOCOL"),
        ("a span outside the text", #[("span/end", json% 1)], "E_PROTOCOL"),
        ("a name for a result without the name of its error", #[("arms/2/pattern", ← any "arms/2/pattern")], "E_NAME"),
        ("`Err` for `Ok`", #[("arms/0/pattern/kind", json% "err")], "E_TYPE"),
        ("`Some` for `Ok`", #[("arms/1/pattern/kind", json% "some")], "E_TYPE"),
        ("a subject of another type", #[("scrutinee/name", json% "pad")], "E_TYPE"),
        ("a value of another type", #[("arms/0/value/name", json% "r")], "E_TYPE")]
  let cases := other.map (fun (label, edits) => (label, edits, "E_FUNCTION_SOURCE")) ++ refused
  for (label, edits, code) in cases do
    let changed ← Place.of original
    for (path, value) in edits do
      let place ← changed.pointer s!"/result/{path}"
      expect! (← place.get) != value, s!"{label}: {path}"
      place.set value
    let raw ← Place.of request
    (flatModule raw)["functions"][0]["body"].set (← changed.get)
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"

/-- The type of a result in a request has its two parts, and the kernel reads
no other field. -/
@[test] def the_request_names_the_two_parts_of_a_result_type : IO Unit := do
  let source := s!"fn f(r: Result<Int, Nat>) -> Int \{ {pad} match r \{ Ok(v) => 1, Err(e) => 2 } }
fn main() -> Int \{ 0 }"
  let request ← request source "type.vast"
  expect! (← kernel request "check")["ok"] == true
  let type := fun (raw : Place) => (flatModule raw)["functions"][0]["params"][0]["ty"]
  let original ← (type (← Place.of request)).get
  expect! original == json% {"kind": "result", "value": {"kind": "named", "name": "Int"},
    "error": {"kind": "named", "name": "Nat"}}, original.compress
  for (label, changed, code) in #[
      ("the parts in the other order", json% {"kind": "result", "value": {"kind": "named", "name": "Nat"},
        "error": {"kind": "named", "name": "Int"}}, "E_FUNCTION_SOURCE"),
      ("no error", json% {"kind": "result", "value": {"kind": "named", "name": "Int"}}, "E_PROTOCOL"),
      ("a field more", json% {"kind": "result", "value": {"kind": "named", "name": "Int"},
        "error": {"kind": "named", "name": "Nat"}, "payload": {"kind": "named", "name": "Int"}}, "E_PROTOCOL"),
      ("a part that is no value type", json% {"kind": "result", "value": {"kind": "named", "name": "Int"},
        "error": {"kind": "function", "params": [], "return_type": {"kind": "named", "name": "Int"}}}, "E_PROTOCOL")] do
    let raw ← Place.of request
    (type raw).set changed
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"

end Vastitas.Test.Results
