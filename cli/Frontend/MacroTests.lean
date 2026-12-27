import cli.Frontend.Output

namespace Vastitas.Frontend.Macro.Tests

private def source (s : String) : Source := ⟨.empty, s, 17⟩
private def render (s : String) := (capture (source s)).toOption.map Capture.stringify

#guard render "" == some ""
#guard render "x: Int" == some "x: Int"
#guard render "x +" == some "x +"
#guard render " a+b  // last" == some "a+b"
#guard render "  40 // 初期値\r\n  + \t 2  " == some "40 + 2"
#guard render "answer!([x, {y}])" == some "answer!([x, {y}])"
#guard render "\"あ  // \\\" b\"" == some "\"あ  // \\\" b\""
#guard render "quote { _show(&mut err, $e, &label)? }" ==
  some "quote { _show(&mut err, $e, &label)? }"
#guard ["([)]", "]", "{{}", "/* */", "x //\u200b", "\"a\\\""].all fun s => (render s).isNone
#guard match capture (source " // あ\n[x}") with
  | .error d => d.span.start == 27 && d.span.line == 2 && d.span.column == 3
  | _ => false
#guard (capture (source "((x))") { limits with nesting := 1 }).toOption.isNone
#guard (capture (source "(x)") limits { tokens := 2 }).toOption.isNone
#guard (capture (source "(x)") limits { tokens := 3 }).toOption.isSome
#guard (capture (source "あ") { limits with bytes := 2 }).toOption.isNone

private def copies (text : String) (count : Nat) : String := Id.run do
  let mut out := ""
  for _ in [:count] do out := out ++ text
  return out

#guard [1, limits.nesting-1, limits.nesting, limits.nesting+1].all fun n =>
  (render (copies "(" n ++ "x" ++ copies ")" n)).isSome == (n ≤ limits.nesting)
#guard let bound := ({} : Budget).tokens
       [1, 1024, bound, bound+1].all fun n =>
         (capture (source (copies "x " n))).toOption.isSome == (n ≤ bound)

private def choose (ps : Array Pattern) (ss : Array String) (budget : Budget := {}) : String :=
  match ss.mapM (fun s => classify (source s)) with
  | .error d => d.code
  | .ok args =>
    match select ps args {} budget with
    | .ok i => toString i
    | .error d => d.message

private def one (f : Fragment) : Pattern := ⟨#[f], none⟩
private def pairOf (a b : Fragment) : Pattern := ⟨#[a, b], none⟩
private def two := pairOf .expr .expr
private def many : Pattern := ⟨#[.literal], some .literal⟩
private def both := pairOf .literal .literal

#guard choose #[one .expr] #["x +"] == "E_PARSE"
#guard choose #[one .tt, one .expr] #["+"] == "0"
#guard choose #[one .tt, one .expr] #["x + y"] == "1"
#guard choose #[one .tt, one .expr] #["(42)"] == "ambiguous macro declarations"
#guard choose #[one .literal, one .expr] #["-42"] == "1"
#guard choose #[one .literal, one .expr] #["(42)"] == "1"
#guard choose #[one .expr, one .literal] #["true"] == "1"
#guard choose #[one .tt, one .expr, one .ident] #["x"] == "2"
#guard choose #[one .stringLiteral] #["42"] == "no matching macro declaration"
#guard choose #[one .stringLiteral, one .literal] #["\"abc\""] == "0"
#guard choose #[two, many] #["x", "2"] == "0"
#guard choose #[two, many] #["1", "2", "3"] == "1"
#guard choose #[two, many] #["1", "2"] == "ambiguous macro declarations"
#guard choose #[two, many, both] #["1", "2"] == "2"
#guard choose #[both, many, two] #["1", "2"] == "0"
#guard choose #[two, both, both] #["1", "2"] == "ambiguous macro declarations"
#guard choose #[pairOf .literal .expr, pairOf .expr .literal] #["1", "2"] ==
  "ambiguous macro declarations"
#guard choose #[two, both] #["1", "2"] { work := 5 } == "macro pattern comparison budget exceeded"

private def owner : Owner := ⟨"demo@1", #["out"]⟩
private def label := "macro label($e: expr) -> expr { quote { stringify!($e) } }"

private def applyLabel (s : String) (fresh := 0) (budget : Budget := {}) := do
  let other := { owner with path := #["another"] }
  let ds ← #[owner, other].mapM fun o => declare o (source label)
  let call ← invocation (source s)
  expand ds owner call.name call.site fresh (← call.arguments) limits budget

#guard match applyLabel "label!(a + b)" with
  | .ok #[t, _, _, a, _, b, _] =>
    t.token.value == "stringify" && a.token.value == "a" && b.token.value == "b" &&
      a.origin == .caller 0 && a.token.span.start == 24 && t.origin != a.origin
  | _ => false
#guard match applyLabel "label!(x)" 7, applyLabel "label!(x)" 8 with
  | .ok a, .ok b => a[0]?.map (·.origin) != b[0]?.map (·.origin)
  | _, _ => false
#guard (applyLabel "label!(f(1, 2))").toOption.isSome
#guard (applyLabel "label!(x)" 0 {tokens := 4}).toOption.isNone
#guard ["label!(x +)", "label!(x,y)", "label!()", "label!(,)", "other!(x)", "label!(x) y"].all
  fun s => (applyLabel s).toOption.isNone
#guard (invocation (source "stringify!(x +, answer!())")).toOption.map
  (·.interior.stringify) == some "x +, answer!()"
#guard ["macro m($e: expr) -> expr { quote { $missing } }",
        "macro m($x: tt, $x: tt) -> expr { quote { $x } }",
        "macro m() -> expr { quote {} }",
        "macro m($x: unknown) -> expr { quote { $x } }"].all
  fun s => (declare owner (source s)).toOption.isNone

private def formatted (s : String) (budget : Budget := {}) : Option (Array Part) :=
  ((invocation (source s)).bind (·.println budget)).toOption.map (·.parts)

#guard formatted "println!()" == some #[.text "\n"]
#guard formatted "println!(\"{{answer}}\")" == some #[.text "{answer}\n"]
#guard match formatted "println!(\"値 {x:08b} {} {:06}\", 1, f(4, 5))" with
  | some #[.text "値 ", .field a, .text " ", .field b, .text " ", .field c, .text "\n"] =>
    a.arg == .named "x" && a.binary && a.width == 8 && a.span.column == 13 &&
      b.arg == .positional 0 && !b.binary && b.width == 0 &&
      c.arg == .positional 1 && !c.binary && c.width == 6
  | _ => false
#guard (formatted "println!(\"{pixels:0729}\")" { width := 729 }).isSome
#guard (formatted "println!(\"{pixels:0730}\")" { width := 729 }).isNone
#guard ["println!(42)", "println!(answer)", "println!(\"{}\")", "println!(\"{}\", +)",
        "println!(\"{x}\", 1)", "println!(\"{x + 1}\")", "println!(\"{x:4}\")",
        "println!(\"{x:0_1}\")", "println!(\"{x:x}\")", "println!(\"{\")", "println!(\"}\")",
        "println!(\"{x:099999999999999999999999999999999999999999999999999}\")"].all
  fun s => (formatted s).isNone

private def output (s : String) (effects : Array Effect) :=
  (invocation (source s)).bind fun call =>
    call.output owner ⟨#[some .stdout, none, some .stderr], effects⟩

#guard match output "show!(40 // 初期値\n  + 2)" #[⟨.stderr, 2⟩] with
  | .ok ⟨o, _, 2, .showValue v "40 + 2"⟩ => o == owner && v.span.start == 23
  | _ => false
#guard match output "println!(\"{x} {}\", f(1))" #[⟨.stdout, 0⟩] with
  | .ok ⟨_, _, 0, .printLine line⟩ => line.values.size == 1
  | _ => false
#guard [#[], #[⟨.stdout, 0⟩], #[⟨.stderr, 0⟩], #[⟨.stderr, 1⟩], #[⟨.stderr, 3⟩],
        #[⟨.stderr, 2⟩, ⟨.stderr, 2⟩]].all fun es => (output "show!(x)" es).toOption.isNone
#guard (output "println!()" #[⟨.stderr, 2⟩]).toOption.isNone
#guard ["show!()", "show!(x +)", "show!(+)", "show!(x, y)"].all fun s =>
  (output s #[⟨.stderr, 2⟩]).toOption.isNone

end Vastitas.Frontend.Macro.Tests
