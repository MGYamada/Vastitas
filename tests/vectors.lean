import tests.common

/-! Vectors of integers of the pure language at the public commands: literals,
the length, the read of an item, the brackets after a conditional, refused
programs, the checker that reads each function, values that pass between the
two checkers and changed requests. The Lean regression
`VastitasPublicTest.VectorRegression` changes the Core terms and the LLVM text. -/
namespace Vastitas.Test.Vectors

open Lean (Json toJson)

/-- A loop that changes nothing. A function with it has a form of the ordinary
grammar alone, so the ordinary checker reads the function. -/
private def pad := "let mut pad = 0; while pad < 1 { pad = pad + 1; }"

/-- `f` with the parameter `parameter`, the result type `result` and the body
`body` after a loop, and a `main` that returns 0. -/
private def unit (parameter result body : String) : String :=
  s!"fn f({parameter}) -> {result} \{ {pad} {body} }\nfn main() -> Int \{ 0 }\n"

@[test] def a_vector_has_a_length_and_reads_its_items : IO Unit := do
  let source := s!"
fn sum(xs: Vec<Int>) -> Int \{
    let mut total = 0;
    let mut i: Nat = 0;
    let n = xs.len();
    while i < n \{
        total = total + match xs.get(i) \{ Some(x) => x, None => 1000 };
        i = i + 1;
    }
    for j in 0..len(xs) \{
        total = total + match xs[j] \{ Some(x) => x, None => 1000 };
    }
    total
}
fn or(o: Option<Int>, d: Int) -> Int \{ {pad} match o \{ Some(x) => x, None => d } }
fn main() -> Int \{
    {pad}
    let xs = [5, -2, 9,];
    let none: Vec<Int> = [];
    let low: Int = -1;
    // 24, then the items at 2 and 0, then four reads outside the vector.
    sum(xs) + or(xs[2], 100) + or(get(xs, 0), 100)
      + or(xs[3], 1) + or(xs[low], 2) + or(xs[99999999999999999999999999999999], 4) + or(none[0], 8)
      + int(len(none)) + int([7, 7].len()) + or([3, 4][1], 100)
}"
  native source #[] (exits 59) "items.vast"

/-- One expression in the brackets after a conditional with `else` reads an
item of its value. No expression, or a comma after the first one, makes a
vector: the result of the block. -/
@[test] def brackets_after_a_conditional_read_an_item_or_make_a_vector : IO Unit := do
  let source := s!"
fn item(flag: Bool, i: Nat) -> Option<Int> \{
    {pad}
    let xs = [10, 20, 30];
    let ys = [1, 2];
    if flag \{ xs } else \{ ys } [i]
}
fn several(flag: Bool) -> Vec<Int> \{
    let mut k = 0;
    while k < 3 \{ k = k + 1; }
    if flag \{ k = k + 1; } else \{ k = k + 2; }
    [k, 7]
}
fn one(flag: Bool) -> Vec<Int> \{
    let mut k = 0;
    while k < 3 \{ k = k + 1; }
    if flag \{ k = k + 1; } else \{ k = k + 2; }
    [k,]
}
fn empty(flag: Bool) -> Vec<Int> \{
    let mut k = 0;
    while k < 3 \{ k = k + 1; }
    if flag \{ k = k + 1; } else \{ k = k + 2; }
    []
}
fn after_loop() -> Vec<Int> \{
    let mut k = 0;
    loop \{ k = k + 1; if k > 2 \{ break; } }
    [k]
}
fn or(o: Option<Int>, d: Int) -> Int \{ {pad} match o \{ Some(x) => x, None => d } }
fn main() -> Int \{
    {pad}
    or(item(true, 2), 0) + or(item(false, 2), 1) + or(several(true)[0], 0) + or(several(false)[1], 0)
      + or(one(false)[0], 0) + int(one(true).len()) + int(empty(true).len()) + or(after_loop()[0], 0)
}"
  -- 30 + 1 + 4 + 7 + 5 + 1 + 0 + 3.
  native source #[] (exits 51) "brackets.vast"
  for (body, result, code, text) in #[
      -- One expression reads an item, and a conditional statement has no value.
      ("let mut k = 0; if n > 0 { k = 1; } else { k = 2; } [k]", "Vec<Int>", "E_UNSUPPORTED",
        "an assignment inside an expression cannot change 'k'"),
      -- A comma makes a vector after a statement, and the arms of a statement have no value.
      ("let xs = [n]; if n > 0 { xs } else { xs } [0,]", "Vec<Int>", "E_TYPE", "an `if` statement have no value"),
      ("let xs = [n]; if n > 0 { xs } else { xs } []", "Vec<Int>", "E_TYPE", "an `if` statement have no value"),
      ("let xs = [n]; if n > 0 { xs } else { xs } [0][0]", "Option<Int>", "E_TYPE",
        "an index reads a vector; the value has the type `Option<Int>`")] do
    let message ← reject (unit "n: Int" result body) code "after.vast"
    expect! message.contains text, message

@[test] def a_vector_holds_integers : IO Unit := do
  for (parameter, result, body, code, text) in #[
      ("n: Int", "Vec<Int>", "[true]", "E_TYPE", "expected Int, found Bool"),
      ("n: Nat", "Vec<Int>", "[n]", "E_TYPE", "expected Int, found Nat"),
      ("xs: Vec<Int>", "Vec<Int>", "[xs]", "E_TYPE", "expected Int, found Vec<Int>"),
      ("xs: Vec<Int>", "Vec<Int>", "[xs.len()]", "E_TYPE", "expected Int, found Nat"),
      ("xs: Vec<Bool>", "Int", "1", "E_UNSUPPORTED", "the items of a vector are `Int`"),
      ("xs: Vec<Nat>", "Int", "1", "E_UNSUPPORTED", "the items of a vector are `Int`"),
      ("xs: Vec<Int>", "Vec<Nat>", "xs", "E_UNSUPPORTED", "the items of a vector are `Int`"),
      ("xs: Vec<Vec<Int>>", "Int", "1", "E_UNSUPPORTED", "type `Vec` is not supported"),
      ("xs: Vec<Int>", "Vec<Option<Int>>", "[]", "E_UNSUPPORTED", "type `Vec` is not supported"),
      ("xs: Vec<Int>", "Int", "xs[0]", "E_TYPE", "expected Int, found Option<Int>"),
      ("xs: Vec<Int>", "Bool", "xs == xs", "E_OPERATOR", "operator requires compatible scalar operands"),
      ("xs: Vec<Int>", "Vec<Int>", "xs + xs", "E_OPERATOR", "operator requires compatible scalar operands")] do
    let message ← reject (unit parameter result body) code "items.vast"
    expect! message.contains text, message

@[test] def the_length_and_the_read_take_a_vector : IO Unit := do
  for (parameter, result, body, code, text) in #[
      ("n: Int", "Nat", "len(n)", "E_TYPE", "`len` reads a vector; the value has the type `Int`"),
      ("n: Int", "Nat", "n.len()", "E_TYPE", "`len` reads a vector; the value has the type `Int`"),
      ("n: Int", "Option<Int>", "n[0]", "E_TYPE", "an index reads a vector; the value has the type `Int`"),
      ("n: Int", "Option<Int>", "get(n, 0)", "E_TYPE", "an index reads a vector; the value has the type `Int`"),
      ("xs: Vec<Int>", "Option<Int>", "xs[true]", "E_TYPE",
        "the index of a vector is a `Nat` or an `Int`; the value has the type `Bool`"),
      ("xs: Vec<Int>", "Option<Int>", "xs.get(xs)", "E_TYPE",
        "the index of a vector is a `Nat` or an `Int`; the value has the type `Vec<Int>`"),
      ("xs: Vec<Int>", "Nat", "len(xs, xs)", "E_ARITY", "len expects 1 argument, found 2"),
      ("xs: Vec<Int>", "Nat", "len()", "E_ARITY", "len expects 1 argument, found 0"),
      ("xs: Vec<Int>", "Option<Int>", "get(xs)", "E_ARITY", "get expects 2 arguments, found 1"),
      ("xs: Vec<Int>", "Nat", "xs.len(1)", "E_ARITY", "`len` of a vector expects 0 arguments, found 1"),
      ("xs: Vec<Int>", "Option<Int>", "xs.get()", "E_ARITY", "`get` of a vector expects 1 argument, found 0"),
      ("xs: Vec<Int>", "Option<Int>", "xs.get(1, 2)", "E_ARITY", "`get` of a vector expects 1 argument, found 2"),
      -- The ordinary grammar has these two methods and no other.
      ("xs: Vec<Int>", "Vec<Int>", "xs.push(1)", "E_PARSE", "expected `}`, found `.`")] do
    let message ← reject (unit parameter result body) code "read.vast"
    expect! message.contains text, message

/-- A vector literal has at most 512 items, in the compiler and in the kernel. -/
@[test] def a_vector_literal_has_a_limit_on_its_items : IO Unit := do
  let literal := fun (n : Nat) => "[" ++ ", ".intercalate ((List.range n).map fun i => toString (i % 3)) ++ "]"
  let source := fun (n : Nat) =>
    s!"fn main() -> Int \{ {pad} let xs = {literal n}; int(xs.len()) - 500 + match xs[511] \{ Some(x) => x, None => 100 } }"
  -- 512 items, and the item at 511 is 511 % 3.
  native (source 512) #[] (exits 13) "most.vast"
  let message ← reject (source 513) "E_LIMIT" "more.vast"
  expect! message.contains "a vector literal has at most 512 items", message
  -- The kernel counts the items of a request again.
  let request ← Place.of (← request (source 2) "two.vast")
  let items := (flatModule request)["functions"][0]["body"]["statements"][2]["value"]["items"]
  let item ← items[0].get
  items.set (Json.arr (Array.replicate 513 item))
  let response ← kernel (← request.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_LIMIT", response.compress

/-- A declaration or a binding with the name `len` or `get` keeps the name. -/
@[test] def a_declared_name_is_no_built_in_function : IO Unit := do
  native s!"fn len(xs: Vec<Int>) -> Int \{ {pad} 40 }
fn get(xs: Vec<Int>, i: Int) -> Int \{ {pad} i }
fn main() -> Int \{ {pad} len([1]) + get([], 2) }" #[] (exits 42) "declared.vast"
  native s!"fn f(xs: Vec<Int>) -> Int \{ {pad} let len = 40; let get = 2; len + get }
fn main() -> Int \{ f([]) }" #[] (exits 42) "bound.vast"
  let message ← reject (unit "xs: Vec<Int>" "Nat" "let len = 3; len(xs)") "E_TYPE" "called.vast"
  expect! message.contains "a data value is not callable", message

/-- A function without a form of the ordinary grammar alone stays with the
checker of macros and IO, which reads a `Vec<I64>`. A function with a `while`
goes to the ordinary checker, which has the type `I64` and no `Vec<I64>`. -/
@[test] def a_function_without_a_loop_keeps_its_checker : IO Unit := do
  let source := fun (type loop : String) => s!"
fn size(xs: {type}) -> Nat \{ {loop} xs.len() }
fn main() -> Int \{ int(size([1, 2])) + 40 }"
  native (source "Vec<I64>" "") #[] (exits 42) "kept.vast"
  native (source "Vec<Int>" "") #[] (exits 42) "plain.vast"
  native (source "Vec<Int>" pad) #[] (exits 42) "moved.vast"
  let message ← reject (source "Vec<I64>" pad) "E_UNSUPPORTED" "both.vast"
  expect! message.contains "the items of a vector are `Int`", message

/-- A vector, an option and an option of a vector pass between a function of
the checker of macros and IO and a function of the ordinary checker. -/
@[test] def values_pass_between_the_two_checkers : IO Unit := do
  let source := "
fn largest(xs: Vec<Int>) -> Option<Int> {
    let n = len(xs);
    let mut best: Option<Int> = None;
    let mut i: Nat = 0;
    while i < n {
        best = match xs[i] {
            Some(x) => match best { Some(b) => if x > b { Some(x) } else { Some(b) }, None => Some(x) },
            None => best,
        };
        i = i + 1;
    }
    best
}
fn evens(n: Int) -> Vec<Int> {
    let mut i = 0;
    while i < n { i = i + 1; }
    [0, 2, 4, i]
}
fn first(o: Option<Vec<Int>>) -> Int {
    let mut i = 0;
    while i < 1 { i = i + 1; }
    match o { Some(v) => match v[0] { Some(x) => x, None => 0 - 1 }, None => 0 - 2 }
}
fn main() -> Int {
    let xs = [3, 9, -4, 7];
    let a = match largest(xs) { Some(x) => x, None => 0 };
    let b = match largest([]) { Some(x) => 100, None => 1 };
    let ys = evens(5);
    let c = match ys[3] { Some(x) => x, None => 0 };
    let d = ys.len();
    let e = first(Some(ys)) + first(None) + first(Some([8]));
    a + b + c + int(d) + e
}"
  -- 9 + 1 + 5 + 4 + (0 - 2 + 8).
  native source #[] (exits 25) "crossing.vast"

/-- A lambda builds a vector and reads its length and its items, and a binding
around it with the name `len` is a capture. -/
@[test] def a_lambda_reads_a_vector : IO Unit := do
  native s!"fn call(f: Fn<Int, Int>, x: Int) -> Int \{ f(x) }
fn main() -> Int \{
    {pad}
    call(fn(x: Int) -> Int \{ let xs = [x, x + 1, x + 2]; int(len(xs)) + match get(xs, 2) \{ Some(v) => v, None => 0 } }, 5)
}" #[] (exits 10) "lambda.vast"
  let message ← reject s!"fn call(f: Fn<Int, Int>, x: Int) -> Int \{ f(x) }
fn main() -> Int \{ {pad} let len = 3; call(fn(x: Int) -> Int \{ len + x }, 5) }" "E_CAPTURE" "captured.vast"
  expect! message.contains "independent lambda cannot capture `len`", message

/-- A stream shows no vector. In a single file, a vector beside a stream
statement selects the checker of macros and IO for that statement, which has
no such statement. A request can hold both, and the check refuses the
statement, so no later stage meets a value without a text. -/
@[test] def a_stream_shows_no_vector : IO Unit := do
  let message ← reject "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let y = log.show_or_exit([1]); 0 })
}" "E_NAME" "shown.vast"
  expect! message.contains "unsupported operation '.show_or_exit'", message
  let message ← reject "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit([1, 2]); 0 })
}" "E_NAME" "line.vast"
  expect! message.contains "unsupported operation '.write_line_or_exit'", message
  let request ← Place.of (← request s!"fn items() -> Int \{ {pad} 1 }
fn main() -> StdIO<Int> \{
    StdIO::from_fn(fn(log: &mut StdErr) -> Int !\{io.stderr(log)} \{ let y = log.show_or_exit(items()); 0 })
}" "shown.vast")
  expect! (← kernel (← request.get) "check")["ok"] == true
  let items := (flatModule request)["functions"][0]
  items["return_type"].set (json% {"kind": "vec", "element": {"kind": "named", "name": "Int"}})
  let result := items["body"]["result"]
  result.set (Json.mkObj [("kind", "vector"), ("items", Json.arr #[]), ("span", (← result.get)["span"])])
  let response ← kernel (← request.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_TYPE", response.compress
  expect! response["diagnostics"][0]["message"].compress.contains
    "`show_or_exit` cannot display a value of type Vec<Int>", response.compress

@[test] def the_text_names_each_step_on_a_vector : IO Unit := do
  let s ← Scratch.empty "vector preview"
  let file ← s.write "preview.vast" s!"
fn build(n: Int) -> Vec<Int> \{ {pad} [n, n + 1] }
fn read(xs: Vec<Int>) -> Int \{ {pad} int(xs.len()) + match xs[1] \{ Some(x) => x, None => 0 } }
fn main() -> Int \{ read(build(5)) }"
  let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
    "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
  success output
  let text ← utf8 output.stdout
  for part in #["declare ptr @vastitas_vec_new_v1(i32)", "declare ptr @vastitas_vec_push_v1(ptr, ptr)",
      "declare ptr @vastitas_vec_len_v1(ptr)", "declare ptr @vastitas_vec_get_v1(ptr, ptr)",
      " = call ptr @vastitas_vec_new_v1(i32 ", ") ; step.vec_new ", ") ; step.vec_push ", ") ; step.vec_len ",
      ") ; step.vec_get "] do
    expect! text.contains part, part

/-- The kernel reads the items, the index and the method again from the source text. -/
@[test] def a_changed_vector_in_the_request_does_not_match_its_source : IO Unit := do
  let source := s!"fn f(xs: Vec<Int>, ys: Vec<Int>) -> Int \{ {pad} let zs = [1, 2, 3]; let n = xs.len(); match xs[1] \{ Some(v) => v, None => 0 } }
fn main() -> Int \{ 0 }"
  let request ← request source "changed.vast"
  expect! (← kernel request "check")["ok"] == true
  let body := fun (raw : Json) => do
    let raw ← Place.of raw
    (flatModule raw)["functions"][0]["body"].take
  let original ← body request
  let part := fun (path : String) => original.pointer s!"/{path}"
  let literal := "statements/2/value"
  let length := "statements/3/value"
  let read := "result/scrutinee"
  let method := Json.mkObj [("kind", "method"), ("name", "get"), ("receiver", ← part s!"{read}/value"),
    ("args", Json.arr #[← part s!"{read}/index"]), ("span", ← part s!"{read}/span")]
  -- A request that the checker would accept by itself, with another text
  -- than the source: the tokens of the function decide.
  let other : Array (String × Array (String × Json)) :=
      #[
        ("another item", #[(s!"{literal}/items/0/value", json% "5")]),
        ("items in another order", #[(s!"{literal}/items/0", ← part s!"{literal}/items/1"),
          (s!"{literal}/items/1", ← part s!"{literal}/items/0")]),
        ("an item less", #[(s!"{literal}/items", Json.arr #[← part s!"{literal}/items/0", ← part s!"{literal}/items/1"])]),
        ("another receiver", #[(s!"{length}/receiver/name", json% "ys")]),
        ("another index", #[(s!"{read}/index/value", json% "2")]),
        ("another subject", #[(s!"{read}/value/name", json% "ys")]),
        ("a method for the brackets", #[(read, method)])]
  -- A request that the reader or the checker refuses before the tokens.
  let refused : Array (String × Array (String × Json) × String) :=
      #[
        ("an unknown method", #[(s!"{length}/name", json% "size")], "E_PROTOCOL"),
        ("a method without its argument", #[(s!"{length}/name", json% "get")], "E_PROTOCOL"),
        ("a span outside the text", #[(s!"{literal}/span/end", json% 1)], "E_PROTOCOL"),
        ("an item of another type", #[(s!"{literal}/items/0", ← part s!"{read}/value")], "E_TYPE"),
        ("a subject of another type", #[(s!"{read}/value/name", json% "pad")], "E_TYPE"),
        ("an index of another type", #[(s!"{read}/index", ← part s!"{read}/value")], "E_TYPE")]
  let cases := other.map (fun (label, edits) => (label, edits, "E_FUNCTION_SOURCE")) ++ refused
  for (label, edits, code) in cases do
    let changed ← Place.of original
    for (path, value) in edits do
      let place ← changed.pointer s!"/{path}"
      expect! (← place.get) != value, s!"{label}: {path}"
      place.set value
    let raw ← Place.of request
    (flatModule raw)["functions"][0]["body"].set (← changed.get)
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"
  -- The type of the items is `Int`.
  let raw ← Place.of request
  (flatModule raw)["functions"][0]["params"][0]["ty"]["element"]["name"].set (json% "Nat")
  let response ← kernel (← raw.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_PROTOCOL", response.compress

/-- No statement begins with `.`, so a method of a vector after a conditional
or a floating-point block at the start of a statement takes its value. -/
@[test] def a_method_after_a_conditional_takes_its_value : IO Unit := do
  let source := s!"
fn length(flag: Bool, xs: Vec<Int>) -> Nat \{ {pad} if flag \{ xs } else \{ [] } .len() }
fn second(flag: Bool, xs: Vec<Int>) -> Option<Int> \{ {pad} if flag \{ xs } else \{ [8, 9] } .get(1) }
fn or(o: Option<Int>, d: Int) -> Int \{ {pad} match o \{ Some(x) => x, None => d } }
fn main() -> Int \{
    {pad}
    int(length(true, [1, 2, 3])) * 10 + int(length(false, [1])) + or(second(false, []), 0) + or(second(true, [4]), 2)
}"
  -- 30 + 0 + 9 + 2.
  native source #[] (exits 41) "method.vast"
  for (body, result, code, text) in #[
      -- The conditional is an expression there, and its arms must have a value.
      ("let mut k = 0; if n > 0 { k = 1; } else { k = 2; } .len()", "Nat", "E_UNSUPPORTED",
        "an assignment inside an expression cannot change 'k'"),
      ("if n > 0 { } else { } .len()", "Nat", "E_TYPE", "`len` reads a vector; the value has the type `Unit`"),
      -- Another name after `.` is no method, and the conditional stays a statement.
      ("let xs = [n]; if n > 0 { xs } else { xs } .size()", "Nat", "E_PARSE", "expected an expression, found `.`"),
      ("let xs = [n]; if n > 0 { xs } else { xs } .len", "Nat", "E_PARSE", "expected an expression, found `.`")] do
    let message ← reject (unit "n: Int" result body) code "after.vast"
    expect! message.contains text, message
  let s ← Scratch.empty "vector after float"
  s.copySources ((← root) / "monad") "monad" #[]
  s.copyStdlib #["src/category"] #[]
  s.writePackage "app" s!"use monad::float;
fn length(xs: Vec<Int>) -> Nat \{ {pad} float NativeFast \{ xs } .len() }
fn first(xs: Vec<Int>) -> Option<Int> \{ {pad} float NativeFast \{ xs } .get(0) }
fn main() -> Int \{
    {pad}
    int(length([4, 5])) * 10 + match first([7]) \{ Some(x) => x, None => 0 }
}" r#"monad = { path = "../monad" }"#
  -- 20 + 7.
  expect! (← s.buildAndRun "app/Vastitas.toml") == exits 27

/-- The brackets after a floating-point block at the start of a statement
follow the rule of a conditional, and the kernel reads them again from the
source text. -/
@[test] def the_brackets_after_a_float_block_follow_the_conditional : IO Unit := do
  let s ← Scratch.empty "vector after float"
  s.copySources ((← root) / "monad") "monad" #[]
  s.copyStdlib #["src/category"] #[]
  let package := fun (functions : String) =>
    s.writePackage "app" s!"use monad::float;\n{functions}" r#"monad = { path = "../monad" }"#
  package s!"
fn item(xs: Vec<Int>) -> Option<Int> \{ {pad} float NativeFast \{ xs } [1] }
fn bound(xs: Vec<Int>) -> Option<Int> \{ {pad} let r = float NativeFast \{ xs } [0]; r }
fn one(k: Int) -> Vec<Int> \{ {pad} float NativeFast \{ let q = 1.0 + 2.0; } [k,] }
fn two(k: Int) -> Vec<Int> \{ {pad} float NativeFast \{ let q = 1.0 + 2.0; } [k, k] }
fn none(k: Int) -> Vec<Int> \{ {pad} float NativeFast \{ let q = 1.0 + 2.0; } [] }
fn or(o: Option<Int>) -> Int \{ {pad} match o \{ Some(x) => x, None => 0 } }
fn main() -> Int \{
    {pad}
    or(item([0, 3])) * 10 + or(bound([4])) + int(one(5).len()) + int(two(5).len()) + int(none(5).len())
}"
  -- 30 + 4 + 1 + 2 + 0.
  expect! (← s.buildAndRun "app/Vastitas.toml") == exits 37
  for (function, code, text) in #[
      -- One expression reads an item of the value of the block, which has none here.
      ("fn f(k: Int) -> Vec<Int> { float NativeFast { let q = 1.0 + 2.0; } [k] }", "E_TYPE",
        "an index reads a vector; the value has the type `Unit`"),
      -- A comma makes a vector after the statement, and a statement has no value.
      ("fn f(xs: Vec<Int>) -> Vec<Int> { float NativeFast { xs } [0,] }", "E_TYPE",
        "a loop body and an `if` statement have no value")] do
    package s!"{function.replace "{ float" s!"\{ {pad} float"}\nfn main() -> Int \{ 0 }"
    let output ← (← s.command "check" "app/Vastitas.toml").output
    let message ← expectCode output code
    expect! message.contains text, message
  let statement := fun (brackets : String) =>
    s!"fn f(k: Int) -> Vec<Int> \{ {pad} float NativeFast \{ let q = 1.0 + 2.0; } {brackets} }\nfn main() -> Int \{ 0 }"
  let value := fun (brackets : String) =>
    s!"fn f(xs: Vec<Int>) -> Option<Int> \{ {pad} float NativeFast \{ xs } {brackets} }\nfn main() -> Int \{ 0 }"
  let captured := fun (functions : String) => do
    package functions
    let raw ← s.captured "app/Vastitas.toml" currentProtocol
    let app ← ((← raw["packages"].items).findIdx? (fun (p : Json) => p["name"] == "app")).must
    return (raw, s!"/packages/{app}/modules/0/functions/0/body")
  -- Each pair has the same spans: a space stands where the comma stood. The
  -- tree of the first text is no reading of the second.
  for (accepted, other) in #[(statement "[k,]", statement "[k ]"), (value "[0 ]", value "[0,]")] do
    let (original, body) ← captured accepted
    expect! (← kernel original "check")["ok"] == true
    let tree ← original.pointer body
    let (changed, _) ← captured other
    let changed ← Place.of changed
    (← changed.pointer body).set tree
    let response ← kernel (← changed.get) "check"
    expect! response["ok"] == false, response.compress
    expect! response["diagnostics"][0]["code"] == "E_FUNCTION_SOURCE", response.compress

/-- The kernel reads the brackets after a conditional again from the source
text: one expression reads an item, and a comma makes a vector. -/
@[test] def the_kernel_reads_the_brackets_after_a_conditional_again : IO Unit := do
  let statement := fun (brackets : String) =>
    s!"fn f(flag: Bool) -> Vec<Int> \{ let mut k = 0; while k < 1 \{ k = k + 1; } if flag \{ k = 1; } else \{ k = 2; } {brackets} }
fn main() -> Int \{ 0 }"
  let value := fun (brackets : String) =>
    s!"fn f(flag: Bool, xs: Vec<Int>, ys: Vec<Int>) -> Option<Int> \{ {pad} if flag \{ xs } else \{ ys } {brackets} }
fn main() -> Int \{ 0 }"
  -- Each pair has the same spans: a space stands where the comma stood. The
  -- tree of the first text is no reading of the second.
  for (accepted, other) in #[(statement "[k,]", statement "[k ]"), (value "[0 ]", value "[0,]")] do
    let original ← request accepted "accepted.vast"
    expect! (← kernel original "check")["ok"] == true
    let tree ← (flatModule (← Place.of original))["functions"][0]["body"].take
    let changed ← Place.of (← request other "other.vast")
    (flatModule changed)["functions"][0]["body"].set tree
    let response ← kernel (← changed.get) "check"
    expect! response["ok"] == false, response.compress
    expect! response["diagnostics"][0]["code"] == "E_FUNCTION_SOURCE", response.compress

end Vastitas.Test.Vectors
