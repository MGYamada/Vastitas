import tests.common

/-! Options and `match` of the pure language at the public commands: values,
nested options, refused programs, the checker that reads each function and
changed requests. The Lean regression `VastitasPublicTest.OptionRegression`
changes the Core terms and the LLVM text. -/
namespace Vastitas.Test.Options

open Lean (Json toJson)

/-- A loop that changes nothing. A function with it has a form of the ordinary
grammar alone, so the ordinary checker reads the function. -/
private def pad := "let mut pad = 0; while pad < 1 { pad = pad + 1; }"

/-- `f` with the parameter `parameter`, the result type `result` and the body
`body` after a loop, and a `main` that returns 0. -/
private def unit (parameter result body : String) : String :=
  s!"fn f({parameter}) -> {result} \{ {pad} {body} }\nfn main() -> Int \{ 0 }\n"

@[test] def an_option_carries_the_result_of_a_search : IO Unit := do
  let source := "
fn find(limit: Nat, target: Nat) -> Option<Nat> {
    let mut i: Nat = 0;
    let mut found: Nat = 0;
    let mut hit = false;
    while i < limit {
        if i * i == target { found = i; hit = true; }
        i = i + 1;
    }
    if hit { Some(found) } else { None }
}
fn root_or_zero(target: Nat) -> Nat {
    let mut steps = 0;
    while steps < 1 { steps = steps + 1; }
    match find(20, target) {
        Some(r) => r,
        None => 0,
    }
}
fn main() -> Int { int(root_or_zero(49) + root_or_zero(50) + root_or_zero(144)) }"
  native source #[] (exits 19) "search.vast"

@[test] def options_nest_and_hold_pairs : IO Unit := do
  let source := s!"
fn wrap(n: Nat) -> Option<Option<Nat>> \{
    let mut k = n;
    while k > 100 \{ k = k - 100; }
    if k == 0 \{ None } else \{ if k == 1 \{ Some(None) } else \{ Some(Some(k)) } }
}
fn depth(o: Option<Option<Nat>>) -> Nat \{
    {pad}
    match o \{
        None => 0,
        Some(None) => 1,
        Some(Some(n)) => n,
    }
}
fn first_or(o: Option<Pair<Int>>, d: Int) -> Int \{
    {pad}
    match o \{ Some(p) => pair_first(p), _ => d }
}
fn flip(b: Bool) -> Bool \{
    {pad}
    match b \{ true => false, false => true }
}
fn main() -> Int \{
    {pad}
    let a = depth(wrap(0)) + depth(wrap(1)) + depth(wrap(7));
    let p: Option<Pair<Int>> = Some(pair(30, 5));
    let q: Option<Pair<Int>> = None;
    let c = first_or(p, 1) + first_or(q, 3);
    let t = if flip(false) \{ 1 } else \{ 100 };
    let match = 41;
    int(a) + c + t - match
}"
  native source #[] (exits 1) "nested.vast"

/-- An arm is evaluated only for the value that its pattern reads, and the
scrutinee is evaluated once. -/
@[test] def a_match_evaluates_its_scrutinee_once_and_one_arm : IO Unit := do
  let source := s!"
fn half(n: Int) -> Option<Int> \{
    {pad}
    if n - n / 2 * 2 == 0 \{ Some(n / 2) } else \{ None }
}
fn steps(start: Int) -> Int \{
    let mut n = start;
    let mut count = 0;
    let mut fuel = 64;
    while fuel > 0 \{
        fuel = fuel - 1;
        if n > 1 \{
            n = match half(n) \{ Some(h) => h, None => n - 1 };
            count = count + 1;
        }
    }
    count
}
fn guarded(o: Option<Int>) -> Int \{
    {pad}
    match o \{ Some(d) => 100 / d, None => 7 }
}
fn main() -> Int \{ {pad} steps(40) * 10 + guarded(None) + guarded(Some(50)) }"
  -- 40, 20, 10, 5, 4, 2, 1: six steps.
  native source #[] (exits 69) "once.vast"

@[test] def a_match_is_exhaustive_and_has_no_dead_arm : IO Unit := do
  for (parameter, body, code, text) in #[
      ("o: Option<Int>", "match o { Some(x) => x }", "E_MATCH", "nonexhaustive match"),
      ("o: Option<Option<Int>>", "match o { Some(Some(x)) => x, None => 0 }", "E_MATCH", "nonexhaustive match"),
      ("b: Bool", "match b { true => 1 }", "E_MATCH", "nonexhaustive match"),
      ("o: Option<Int>", "match o { _ => 1, None => 0 }", "E_MATCH", "unreachable match arm"),
      ("o: Option<Int>", "match o { }", "E_MATCH", "empty match"),
      ("o: Option<Int>", "match o { true => 1, false => 0 }", "E_TYPE", "the pattern `true` reads a `Bool`"),
      ("o: Option<Int>", "match o { Some(x) => x, None => true }", "E_TYPE", "expected Int, found Bool"),
      ("o: Option<Int>", "match o { Some(pad) => pad, None => 0 }", "E_DUPLICATE", "binding 'pad' is already in scope"),
      ("n: Int", "match n { x => x }", "E_TYPE", "`match` reads a `Bool`, an `Option`, a `Result` or an `IOError`; the value has the type `Int`")] do
    let message ← reject (unit parameter "Int" body) code "match.vast"
    expect! message.contains text, message

@[test] def an_option_has_one_payload_type : IO Unit := do
  for (parameter, result, body, code, text) in #[
      ("o: Option<Bool>", "Int", "1", "E_UNSUPPORTED", "type `Option<Bool>` is not supported"),
      ("n: Int", "Option<F64<RR>>", "None", "E_UNSUPPORTED", "is not supported"),
      -- A payload that is no pure value has the same code, from the parser or from `Some`.
      ("o: Option<Scheme>", "Int", "1", "E_UNSUPPORTED", "the payload of an option is `Nat`, `Int`, an integer of a fixed width, `ErrorKind`, `UTF8Error`, `IOError`, `String`, a pair, a vector or an option"),
      ("o: Option<Fn<Int, Int>>", "Int", "1", "E_UNSUPPORTED", "the payload of an option is"),
      ("n: Int", "Int", "let X = Affine(QQ, 2); let o = Some(X); n", "E_UNSUPPORTED", "the payload of an option is"),
      ("n: Int", "Int", "let o = None; n", "E_TYPE", "`None` takes its type from its context"),
      ("n: Int", "Option<Int>", "Some(true)", "E_TYPE", "expected Int, found Bool"),
      ("n: Nat", "Option<Int>", "Some(n)", "E_TYPE", "expected Int, found Nat"),
      ("o: Option<Int>", "Option<Nat>", "o", "E_TYPE", "Option<Nat>")] do
    let message ← reject (unit parameter result body) code "payload.vast"
    expect! message.contains text, message

/-- A stream shows no option. The check refuses the statement, so no later
stage meets a value without a text. -/
@[test] def a_stream_shows_no_option : IO Unit := do
  let message ← reject "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} { let y = log.show_or_exit(Some(1)); 0 })
}" "E_TYPE" "shown.vast"
  expect! message.contains "`show_or_exit` cannot display a value of type Option<Int>", message
  let message ← reject "fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(out: &mut StdOut) -> Int !{io.stdout(out)} { out.write_line_or_exit(Some(1)); 0 })
}" "E_TYPE" "line.vast"
  expect! message.contains "`write_line_or_exit` cannot display a value of type Option<Int>", message

/-- `Some` builds a type that no text of the source holds. Such a type keeps
the limit on the nesting of a type of the source: 64 levels, which are 63
options around a payload. -/
@[test] def an_option_type_nests_to_the_limit_of_types : IO Unit := do
  let built := fun (n : Nat) =>
    let steps := " ".intercalate ((List.range n).map fun i => s!"let a{i + 1} = Some(a{i});")
    s!"fn main() -> Int \{ {pad} let a0 = 1; {steps} match a{n} \{ Some(_) => 3, None => 4 } }"
  let written := fun (n : Nat) =>
    let type := "".intercalate (List.replicate n "Option<") ++ "Int" ++ "".intercalate (List.replicate n ">")
    unit s!"o: {type}" "Int" "match o { Some(_) => 3, None => 4 }"
  native (built 63) #[] (exits 3) "built.vast"
  let message ← reject (built 64) "E_LIMIT" "deeper.vast"
  expect! message.contains "type nesting exceeds the supported limit of 64", message
  expect! (← check (written 63) "written.vast").success
  let message ← reject (written 64) "E_LIMIT" "long.vast"
  expect! message.contains "nesting exceeds the supported limit of 64", message

/-- A declaration or a binding with the name of a constructor keeps the name. -/
@[test] def a_declared_name_is_no_constructor : IO Unit := do
  native s!"fn Some(n: Int) -> Int \{ n + 1 }
fn f(n: Int) -> Int \{ {pad} Some(n) }
fn main() -> Int \{ f(41) }" #[] (exits 42) "declared.vast"
  native s!"fn f(n: Int) -> Int \{ {pad} let None = n + 2; None }
fn main() -> Int \{ f(40) }" #[] (exits 42) "bound.vast"

/-- A function without a form of the ordinary grammar alone stays with the
checker of macros and IO, which reads an `Option<Bool>`. The same function
with a loop goes to the ordinary checker, which has no such payload. -/
@[test] def a_function_without_a_loop_keeps_its_checker : IO Unit := do
  let source := fun (loop : String) => s!"
fn pick(o: Option<Bool>) -> Int \{ {loop} match o \{ Some(b) => if b \{ 1 } else \{ 2 }, None => 3 } }
fn main() -> Int \{ pick(Some(false)) * 10 + pick(None) }"
  native (source "") #[] (exits 23) "kept.vast"
  let message ← reject (source pad) "E_UNSUPPORTED" "moved.vast"
  expect! message.contains "type `Option<Bool>` is not supported", message

@[test] def the_text_names_each_step_on_an_option : IO Unit := do
  let s ← Scratch.empty "option preview"
  let file ← s.write "preview.vast" s!"
fn keep(n: Int) -> Option<Int> \{ {pad} if n > 0 \{ Some(n) } else \{ None } }
fn open(o: Option<Int>) -> Int \{ {pad} match o \{ Some(n) => n, None => 0 } }
fn main() -> Int \{ open(keep(5)) + open(keep(0 - 5)) }"
  let output ← ((← cli).args #["check", file.toString, "--llvm-preview", "--target-triple", "aarch64-apple-darwin",
    "--data-layout", "e-m:o-i64:64-n32:64-S128"]).output
  success output
  let text ← utf8 output.stdout
  for part in #["declare ptr @vastitas_option_none_v1(i32)", "declare ptr @vastitas_option_some_v1(ptr)",
      "declare i32 @vastitas_option_is_some_v1(ptr)", "declare ptr @vastitas_option_get_v1(ptr, i32)",
      " ; step.option_none:Int ", " ; step.option_some:Int ", " ; step.option_is_some:Int ",
      ", i32 0) ; step.option_get:Int "] do
    expect! text.contains part, part

/-- The kernel reads the patterns and the arms again from the source text. -/
@[test] def a_changed_match_in_the_request_does_not_match_its_source : IO Unit := do
  let source := s!"fn f(o: Option<Option<Int>>, p: Option<Option<Int>>) -> Int \{ {pad} match o \{ Some(Some(n)) => n, Some(None) => 1, None => 0 } }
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
  let rest := Json.mkObj [("pattern", ← any "arms/2/pattern"), ("value", ← part "arms/2/value")]
  -- A request that the checker would accept by itself, with another text
  -- than the source: the tokens of the function decide.
  let other : Array (String × Array (String × Json)) :=
      #[
        ("another name", #[("arms/0/pattern/payload/payload/name", json% "m"), ("arms/0/value/name", json% "m")]),
        ("arms in another order", #[("arms/1", ← part "arms/2"), ("arms/2", ← part "arms/1")]),
        ("a name for `None`", #[("arms/2/pattern", ← any "arms/2/pattern")]),
        ("a name for a payload", #[("arms/1/pattern/payload", ← any "arms/1/pattern/payload")]),
        ("an arm less", #[("arms", Json.arr #[← part "arms/0", rest])]),
        ("another subject", #[("scrutinee/name", json% "p")]),
        ("another value", #[("arms/1/value/value", json% "2")])]
  -- A request that the reader or the checker refuses before the tokens.
  let refused : Array (String × Array (String × Json) × String) :=
      #[
        ("an unknown pattern", #[("arms/2/pattern/kind", json% "wildcard")], "E_PROTOCOL"),
        ("a payload of `None`", #[("arms/1/pattern/kind", json% "none")], "E_PROTOCOL"),
        ("a pattern without its payload", #[("arms/2/pattern/kind", json% "some")], "E_PROTOCOL"),
        ("a span outside the text", #[("span/end", json% 1)], "E_PROTOCOL"),
        ("no arm", #[("arms", json% [])], "E_MATCH"),
        ("a subject of another type", #[("scrutinee/name", json% "pad")], "E_TYPE"),
        ("a value of another type", #[("arms/0/value/name", json% "o")], "E_TYPE")]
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

end Vastitas.Test.Options
