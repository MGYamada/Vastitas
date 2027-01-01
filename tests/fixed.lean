import tests.common

/-! Integers of a fixed width of the pure language at the public commands:
literals, comparisons, the conversion to `Int`, refused programs, the checker
that reads each function, values that pass between the two checkers and
changed requests. The Lean regression `VastitasPublicTest.FixedRegression`
changes the Core terms. -/
namespace Vastitas.Test.Fixed

open Lean (Json toJson)

/-- A loop that changes nothing. A function with it has a form of the ordinary
grammar alone, so the ordinary checker reads the function. -/
private def pad := "let mut pad = 0; while pad < 1 { pad = pad + 1; }"

/-- `f` with the parameters `parameters`, the result type `result` and the
body `body` after a loop, and a `main` that returns 0. -/
private def unit (parameters result body : String) : String :=
  s!"fn f({parameters}) -> {result} \{ {pad} {body} }\nfn main() -> Int \{ 0 }\n"

private def kinds : Array (String × Int × Int) :=
  #[("I64", -9223372036854775808, 9223372036854775807), ("I32", -2147483648, 2147483647), ("U8", 0, 255),
    ("USize", 0, 18446744073709551615), ("U64", 0, 18446744073709551615)]

@[test] def a_fixed_width_integer_has_literals_comparisons_and_a_conversion : IO Unit := do
  let source := s!"
fn larger(a: I64, b: I64) -> I64 \{ {pad} if a < b \{ b } else \{ a } }
fn within(x: U8, from: U8, to: U8) -> Bool \{ {pad} from <= x && x <= to && x != 0 }
fn same(a: USize, b: USize) -> Bool \{ {pad} a == b }
fn top() -> U64 \{ {pad} 18446744073709551615 }
fn low() -> I32 \{ {pad} -2147483648 }
fn sign(x: I32) -> Int \{ {pad} if x < 0 \{ -1 } else \{ if x > 0 \{ 1 } else \{ 0 } } }
fn main() -> Int \{
    {pad}
    let a: I64 = 40;
    let b: I64 = -9223372036854775808;
    let mut best: I64 = b;
    let mut n = 0;
    while n < 2 \{ best = larger(best, a); n = n + 1; }
    let digit = if within(53, 48, 57) \{ 10 } else \{ 0 };
    let outside = if within(7, 48, 57) \{ 100 } else \{ 0 };
    let equal = if same(5, 5) \{ 1 } else \{ 0 };
    let most = if top() == 18446744073709551615 \{ 1 } else \{ 0 };
    let least = if low() >= -2147483648 && low() <= -2147483648 \{ 1 } else \{ 0 };
    int(best) + digit + outside + equal + most + least + sign(low()) + sign(0) + sign(9)
}"
  -- 40 + 10 + 0 + 1 + 1 + 1 + (-1 + 0 + 1).
  native source #[] (exits 53) "fixed.vast"

/-- A literal takes the type of its context, and its value stays in the range
of the type, at both ends of each range. A type without a sign has no literal
with a minus sign. -/
@[test] def a_literal_stays_in_the_range_of_its_type : IO Unit := do
  for (type, least, greatest) in kinds do
    let program := fun (value : Int) =>
      s!"fn f() -> {type} \{ {pad} {value} }\nfn main() -> Int \{ {pad} if f() == {value} \{ 42 } else \{ 0 } }\n"
    native (program least) #[] (exits 42) "least.vast"
    native (program greatest) #[] (exits 42) "greatest.vast"
    for value in #[least - 1, greatest + 1] do
      let message ← reject (program value) "E_TYPE" "outside.vast"
      let expected := if value < 0 && least == 0 then s!"expected Int, found {type}" else s!"{type} literal out of range"
      expect! message.contains expected, message
  -- A literal takes the type from a binding, an argument, a branch and the other operand.
  for (parameters, result, body) in #[
      ("a: U8", "Bool", "let b: U8 = 256; a == b"),
      ("a: U8", "Bool", "a < 256"),
      ("a: U8", "Bool", "256 > a"),
      ("a: U8", "U8", "if a < 3 { 256 } else { a }"),
      ("a: U8", "Option<U8>", "Some(256)")] do
    let message ← reject (unit parameters result body) "E_TYPE" "context.vast"
    expect! message.contains "U8 literal out of range", message

/-- A minus sign in front of a literal belongs to a type with a sign. Under a
type without one it is the negation of an `Int`, also in front of `0`, and
the two checkers agree: the function with a loop is read by the ordinary
checker and the function without one by the checker of macros and IO. -/
@[test] def a_type_without_a_sign_has_no_minus_literal : IO Unit := do
  for loop in [pad, ""] do
    for type in ["U8", "USize", "U64"] do
      for body in ["a == -0", "a == -1", s!"let b: {type} = -0; a == b"] do
        let message ← reject s!"fn f(a: {type}) -> Bool \{ {loop} {body} }\nfn main() -> Int \{ 0 }\n" "E_TYPE" "unsigned.vast"
        expect! message.contains s!"expected Int, found {type}", message
    for type in ["I32", "I64"] do
      native s!"fn f(a: {type}) -> Bool \{ {loop} a == -0 }\nfn main() -> Int \{ if f(0) \{ 42 } else \{ 0 } }\n"
        #[] (exits 42) "signed.vast"

/-- A value of a type of a fixed width is converted by `int` alone, and the
types have no arithmetic. -/
@[test] def a_fixed_width_integer_converts_explicitly : IO Unit := do
  let help := "help: `int(...)` converts a value of an integer type of a fixed width to `Int`; " ++
    "such a value is never converted implicitly"
  for (parameters, result, body, text) in #[
      ("a: I64", "Int", "a", "expected Int, found I64"),
      ("a: I64", "Nat", "let n: Nat = a; n", "expected Nat, found I64"),
      ("a: Int", "I64", "a", "expected I64, found Int"),
      ("a: Nat", "U8", "a", "expected U8, found Nat"),
      ("a: I64, n: Int", "Bool", "a == n", "expected I64, found Int"),
      ("a: I64", "Bool", "let b = 5; a < b", "expected I64, found Int"),
      ("a: USize, b: U8", "Bool", "a == b", "expected USize, found U8"),
      ("a: USize, b: U64", "Bool", "a == b", "expected USize, found U64"),
      ("a: I64", "I64", "-a", "expected Int, found I64"),
      ("a: I64", "Int", "int(-a)", "expected Int, found I64"),
      ("a: I64, b: I64", "Int", "int(a + b)", "expected Nat, found I64"),
      ("a: I64, n: Nat", "Int", "int(if a < 3 { n } else { a })", "expected Nat, found I64"),
      ("a: I64, n: Nat", "Int", "int(if a < 3 { a } else { n })", "expected I64, found Nat")] do
    let message ← reject (unit parameters result body) "E_TYPE" "convert.vast"
    expect! message.contains text, message
    expect! message.contains help, message
  let message ← reject (unit "a: Int" "Int" "int(a)") "E_TYPE" "int.vast"
  expect! message.contains "expected Nat, found Int", message
  expect! !message.contains help, message
  let message ← reject (unit "a: I64" "Int" "int(a, a)") "E_ARITY" "arity.vast"
  expect! message.contains "int expects 1 argument, found 2", message
  for (type, _, _) in kinds do
    for operator in #["+", "-", "*", "/"] do
      let message ← reject (unit s!"a: {type}, b: {type}" type s!"a {operator} b") "E_OPERATOR" "arithmetic.vast"
      expect! message.contains (s!"a value of type {type} has the comparisons with a value of type {type} only; " ++
        "convert it with `int(...)` before arithmetic or a comparison with another type"), message
  -- The conversion reads a `Nat`, a variable and the result of a call.
  native s!"fn pass(a: U8) -> U8 \{ {pad} a }
fn main() -> Int \{
    {pad}
    let n: Nat = 5;
    let a: I64 = -3;
    let b: U8 = 30;
    int(n) + int(7) + int(a) + int(b) + int(pass(3))
}" #[] (exits 42) "forms.vast"
  -- It reads a conditional, a `match` and a block with such a variable as a result.
  native s!"fn sum(a: I64, b: I64, o: Option<I64>) -> Int \{
    {pad}
    int(if a < b \{ a } else \{ b }) + int(match o \{ Some(v) => v, None => b }) + int(\{ let c = a; b })
        + int(if a < b \{ 7 } else \{ b }) + int(match o \{ Some(v) => v, None => 0 })
}
fn main() -> Int \{
    {pad}
    let a: I64 = 30;
    let b: I64 = 2;
    sum(a, b, Some(6)) + sum(b, a, None) - 20
}" #[] (exits 67) "results.vast"
  -- A literal in such an expression keeps the type that the context of `int` gives it.
  native s!"fn main() -> Int \{ {pad} let n: Nat = 1; int(if n < 3 \{ 40 } else \{ 2 }) + int(\{ 2 }) }" #[] (exits 42)
    "literals.vast"
  -- An expression without a literal among its results has its own type: calls
  -- in the branches, a block with a binding of its own and a `match` on a call.
  native s!"fn fixed() -> I64 \{ {pad} 10 }
fn find(n: U8) -> Option<U8> \{ {pad} if n < 10 \{ Some(n) } else \{ None } }
fn zero() -> U8 \{ {pad} 0 }
fn count() -> Nat \{ {pad} 4 }
fn main() -> Int \{
    {pad}
    let flag = pad < 5;
    let k: Nat = 1;
    int(if flag \{ fixed() } else \{ fixed() }) + int(\{ let x: I64 = 20; x })
        + int(match find(7) \{ Some(v) => v, None => zero() }) + int(if flag \{ count() } else \{ k })
        + int(\{ let j = k; j })
}" #[] (exits 42) "own.vast"
  -- A literal beside the payload of a call takes the type `Nat` from `int`.
  let message ← reject s!"fn find(n: U8) -> Option<U8> \{ {pad} if n < 10 \{ Some(n) } else \{ None } }
fn main() -> Int \{ {pad} int(match find(7) \{ Some(v) => v, None => 0 }) }" "E_TYPE" "beside.vast"
  expect! message.contains "expected Nat, found U8", message
  -- An `Int` stays refused, in a variable and in a conditional.
  let message ← reject (unit "a: Int" "Int" "int(if a < 3 { a } else { a })") "E_TYPE" "integer.vast"
  expect! message.contains "expected Nat, found Int", message

/-- The conversion of a value of a fixed width bounds a loop, as the
conversion of a `Nat` does. -/
@[test] def a_conversion_bounds_a_loop : IO Unit := do
  native "
fn count(a: U8, b: I64) -> Int {
    let mut n = 0;
    let mut m = 0;
    while n < int(a) && m + 1 <= int(b) { n = n + 1; m = m + 2; }
    n * 10 + m
}
fn main() -> Int { let a: U8 = 200; let b: I64 = 5; count(a, b) }" #[] (exits 36) "bound.vast"
  -- A comparison of two values of a fixed width bounds no loop: the types have no arithmetic.
  let message ← reject "fn f(a: I64) -> Int { let mut b = a; while b < 3 { b = 3; } 1 }\nfn main() -> Int { 0 }"
    "E_TERMINATION" "rank.vast"
  expect! message.contains "this loop has no condition that bounds a number that it changes", message

/-- A type of a fixed width is the payload of an option. It is no item of a
vector, no element of a pair and no part of a function type. -/
@[test] def a_fixed_width_type_stands_in_an_option_alone : IO Unit := do
  native s!"fn keep(a: I64) -> Option<I64> \{ {pad} if a < 0 \{ None } else \{ Some(a) } }
fn read(a: Option<U8>) -> Int \{ {pad} match a \{ Some(v) => int(v), None => -1 } }
fn main() -> Int \{
    {pad}
    let x: I64 = 5;
    let y: I64 = -5;
    let first = match keep(x) \{ Some(v) => int(v), None => 100 };
    let second = match keep(y) \{ Some(v) => int(v), None => 1 };
    first + second + read(Some(37)) + read(None)
}" #[] (exits 42) "option.vast"
  for (parameters, code, text) in #[
      ("xs: Vec<I64>", "E_UNSUPPORTED", "the items of a vector are `Int`"),
      ("xs: Vec<U8>", "E_UNSUPPORTED", "the items of a vector are `Int`"),
      ("p: Pair<I64>", "E_TYPE", "Pair elements must be Nat or Int"),
      ("g: Fn<I64, Int>", "E_TYPE", "parameter 1 is `I64`"),
      ("a: I128", "E_NAME", "undefined name 'I128' in this module")] do
    let message ← reject (unit parameters "Int" "1") code "place.vast"
    expect! message.contains text, message
  -- A name of a type is no reserved word.
  native s!"fn f(a: I64) -> Int \{ {pad} let I64 = 35; I64 + int(a) }
fn main() -> Int \{ f(7) }" #[] (exits 42) "name.vast"

/-- A function without a form of the ordinary grammar alone stays with the
checker of macros and IO, and a function with a loop goes to the ordinary
checker. Both read the types, the literals, the comparisons and `int`. -/
@[test] def a_function_without_a_loop_keeps_its_checker : IO Unit := do
  let source := fun (loop : String) => s!"
fn below(a: I64, b: I64) -> Bool \{ {loop} a < b }
fn main() -> Int \{ let x: I64 = 1; let y: I64 = 2; if below(x, y) \{ 42 } else \{ 0 } }"
  native (source "") #[] (exits 42) "kept.vast"
  native (source pad) #[] (exits 42) "moved.vast"
  -- A vector of a type of a fixed width belongs to the checker of macros and IO alone.
  let sized := fun (loop : String) => s!"
fn size(xs: Vec<I64>) -> Nat \{ {loop} xs.len() }
fn main() -> Int \{ int(size([1, 2])) + 40 }"
  native (sized "") #[] (exits 42) "vector.vast"
  let message ← reject (sized pad) "E_UNSUPPORTED" "both.vast"
  expect! message.contains "the items of a vector are `Int`", message
  -- A file with one of the types declares each function once.
  let message ← reject "fn f(x: I64) -> Int { 1 }\nfn f(x: Int) -> Int { 2 }\nfn main() -> Int { 0 }" "E_DUPLICATE"
    "methods.vast"
  expect! message.contains "duplicate definition 'f'", message

/-- A value of each type passes between a function of the checker of macros
and IO and a function of the ordinary checker, as an argument and as a
result, at both ends of its range. -/
@[test] def values_pass_between_the_two_checkers : IO Unit := do
  let source := s!"
fn bigger(a: I64, b: I64) -> I64 \{ {pad} if a < b \{ b } else \{ a } }
fn small(x: U8) -> Option<U8> \{ {pad} if x < 10 \{ Some(x) } else \{ None } }
fn wide(x: I32) -> Int \{ {pad} int(x) }
fn size(n: Int) -> USize \{ let mut i = 0; while i < n \{ i = i + 1; } 7 }
fn top() -> U64 \{ {pad} 18446744073709551615 }
fn low() -> I64 \{ {pad} -9223372036854775808 }
fn main() -> Int \{
    let a: I64 = 40;
    let b: I64 = -3;
    let c = bigger(a, b);
    let d: U8 = 5;
    let e = match small(d) \{ Some(v) => int(v), None => 100 };
    let f = match small(200) \{ Some(v) => 100, None => 1 };
    let w: I32 = -2;
    let t = top();
    let m: U64 = 18446744073709551615;
    let g = if t == m \{ 10 } else \{ 0 };
    let l = low();
    let k: I64 = -9223372036854775808;
    let h = if l == k \{ 100 } else \{ 0 };
    int(c) + e + f + wide(w) + int(size(0)) + g + h
}"
  -- 40 + 5 + 1 - 2 + 7 + 10 + 100.
  native source #[] (exits 161) "crossing.vast"

/-- A literal is a constant, the conversion of a value with a sign adds no
call and the conversion of a value without a sign is the conversion of a
`Nat`. -/
@[test] def the_text_has_no_call_for_a_value_with_a_sign : IO Unit := do
  let s ← Scratch.empty "fixed preview"
  let preview := fun (name source : String) => do
    let file ← s.write name source
    let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
      "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
    success output
    utf8 output.stdout
  let signed ← preview "signed.vast" s!"
fn wide(a: I64) -> Int \{ {pad} int(a) }
fn main() -> Int \{ {pad} wide(-5) }"
  expect! !signed.contains "nat_to_int", signed
  expect! signed.contains "c\"-5\\00\"", signed
  let unsigned ← preview "unsigned.vast" s!"
fn wide(a: U8) -> Int \{ {pad} int(a) }
fn main() -> Int \{ {pad} wide(200) }"
  for part in #["declare ptr @vastitas_nat_to_int_v1(ptr)", " = call ptr @vastitas_nat_to_int_v1(ptr %",
      " = call ptr @vastitas_nat_decimal_v1(ptr @", "c\"200\\00\""] do
    expect! unsigned.contains part, part

/-- The kernel reads the types and the literals again from the source text,
and it checks the range of a literal of a request. -/
@[test] def a_changed_type_in_the_request_does_not_match_its_source : IO Unit := do
  let source := s!"fn f(a: I64, b: U8) -> Int \{ {pad} let c: U8 = 200; if b < c \{ int(a) } else \{ 0 } }
fn main() -> Int \{ 0 }"
  let request ← request source "changed.vast"
  expect! (← kernel request "check")["ok"] == true
  let named := fun (name : String) => Json.mkObj [("kind", "named"), ("name", name)]
  let function := fun (raw : Place) => (flatModule raw)["functions"][0]
  for (label, code, edit) in #[
      -- Another type that the checker accepts by itself: the tokens decide.
      ("another width", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "I32")),
      ("an unbounded parameter", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "Nat")),
      ("another literal", "E_FUNCTION_SOURCE",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["value"]["value"].set (json% "201")),
      -- A request that the reader or the checker refuses before the tokens.
      ("a literal outside the range", "E_TYPE",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["value"]["value"].set (json% "256")),
      ("two widths in a comparison", "E_TYPE",
        fun (raw : Place) => (function raw)["params"][1]["ty"].set (named "U64")),
      ("another annotation", "E_TYPE",
        fun (raw : Place) => (function raw)["body"]["statements"][2]["annotation"].set (named "I64")),
      ("another result", "E_TYPE",
        fun (raw : Place) => (function raw)["return_type"].set (named "I64")),
      ("an unknown width", "E_PROTOCOL",
        fun (raw : Place) => (function raw)["params"][0]["ty"].set (named "I128"))] do
    let raw ← Place.of request
    edit raw
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"

/-- The five names are not reserved. A module whose declaration has one of
them has that declaration under the name and no integer type of the name. So
a program that declares an abstract type `U8` keeps its meaning: the
parameter `x: U8` selects the methods of the abstract type, and 300 is an
`Int` there. -/
@[test] def a_declared_name_is_no_fixed_width_type : IO Unit := do
  let hierarchy := "abstract type U8;\nsubtype Nat <: U8;\nsubtype Int <: U8;\n"
  native (hierarchy ++ "fn classify(x: U8) -> Int { if x < 1000 { 7 } else { 9 } }\nfn main() -> Int { classify(300) + 35 }")
    #[] (exits 42) "abstract.vast"
  native ("abstract type I64 <: Number;\nsubtype Int <: I64;\nsubtype Nat <: I64;\n" ++
    "fn classify(x) domain((Nat), (Int));\nfn classify(x: I64) -> Int { 7 }\n" ++
    "fn main() -> Int { let n: Nat = 1; classify(n) + 35 }") #[] (exits 42) "header.vast"
  -- The module has no integer type of that name in an annotation, a result
  -- or a payload, with a loop or without one, in a function or in a method.
  let none := "which has no integer type `U8`"
  for function in ["fn g() -> Int { let y: U8 = 5; 7 }", s!"fn g() -> Int \{ {pad} let y: U8 = 5; 7 }",
      "fn g() -> U8 { 5 }", "fn g(o: Option<U8>) -> Int { 7 }",
      "fn g(x) domain((Nat));\nfn g(x: Nat) -> Int { let y: U8 = 5; 7 }"] do
    let message ← reject (hierarchy ++ function ++ "\nfn main() -> Int { 7 }") "E_TYPE" "taken.vast"
    expect! message.contains none, message
  -- A function has the name too. The parameter names no abstract type, as
  -- before the integer types, and an annotation names no integer type.
  let message ← reject "fn U8(x: Int) -> Int { x }\nfn f(a: U8) -> Int { 7 }\nfn main() -> Int { f(5) }" "E_TYPE" "function.vast"
  expect! message.contains "expected an abstract type declaration", message
  let message ← reject s!"fn U8(x: Int) -> Int \{ x }\nfn f() -> Int \{ {pad} let a: U8 = 7; int(a) }\nfn main() -> Int \{ f() }"
    "E_TYPE" "local.vast"
  expect! message.contains none, message
  -- A variable of that name inside a function binds no name of the module.
  native s!"fn f(a: U8) -> Int \{ {pad} let U8 = 35; U8 + int(a) }\nfn main() -> Int \{ f(7) }" #[] (exits 42) "variable.vast"

/-- One source has one reading, whatever the request says. Where the module
declares the abstract type `U8`, the kernel refuses the request that reads
the parameter as an integer of a fixed width. Where no abstract type has the
name, it refuses the request that reads a selector. -/
@[test] def the_request_does_not_choose_the_reading_of_a_name : IO Unit := do
  let source := "abstract type U8;\nsubtype Nat <: U8;\nsubtype Int <: U8;\n" ++
    "fn classify(x: U8) -> Int { 7 }\nfn main() -> Int { classify(200) }"
  let selector ← request source "selector.vast"
  expect! (← kernel selector "check")["ok"] == true
  let raw ← Place.of selector
  let module := flatModule raw
  let method ← module["methods"][0].get
  let function := match method with
    | .obj fields => Json.obj ((fields.erase "requires").insert "public" true)
    | other => other
  let main ← module["functions"][0].get
  module["functions"].set (.arr #[function, main])
  module["methods"].set (.arr #[])
  module["generics"].set (.arr #[])
  let response ← kernel (← raw.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_TYPE", response.compress
  expect! response["diagnostics"][0]["message"].getStr?.toOption.any (·.contains "which has no integer type `U8`"),
    response.compress
  -- No abstract type has the name: a selector `I64` names nothing.
  let methods ← request "fn f(x: Int) -> Int { 1 }\nfn f(x: Nat) -> Int { 2 }\nfn main() -> Int { f(3) }" "methods.vast"
  expect! (← kernel methods "check")["ok"] == true
  let raw ← Place.of methods
  (flatModule raw)["methods"][0]["params"][0]["ty"].set (Json.mkObj [("kind", "named"), ("name", "I64")])
  let response ← kernel (← raw.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == "E_NAME", response.compress

end Vastitas.Test.Fixed
