import cli.Flat

/-! Pure frontend regressions. The native CLI tests separately capture and
replay complete requests through the independent kernel. -/
namespace Vastitas.Flat.Tests

private def limits : Limits := ⟨64, 128, 1073741824⟩

private def unit (texts : Array String) : Except (Array Diagnostic) Module := do
  let paths := (Array.range texts.size).map fun i => s!"{i}.vast".toUTF8
  let files ← (sources paths texts).mapError fun e => #[e]
  parse limits files

private def rejects (texts : Array String) (code : String) : Bool :=
  match unit texts with
  | .error #[d] => d.code == code
  | _ => false

#guard rejects #[] "E_INPUT"
#guard rejects #["fn main() -> Int {", "0 }"] "E_PARSE"
#guard rejects #["", "fn main() -> Int { 0 }"] "E_LIBRARY"
#guard rejects #["fn main() -> Int { 1 }", "fn main() -> Int { 2 }"] "E_DUPLICATE"
#guard rejects #["fn a() -> Int { b() }", "fn b() -> Int { a() }"] "E_RECURSION"
#guard rejects #["fn f(x:Int) -> Int { fn() -> Int { x }() }"] "E_CAPTURE"
#guard rejects #["fn main() -> Int { let a = { let t = 1; t }; t }"] "E_NAME"
#guard rejects #["not_a_declaration //\u202e"] "E_LEX"
#guard rejects #["\t  // ASCII text\t\u2066\nfn main() -> Int { 0 }"] "E_LEX"
#guard rejects #["// ASCII text\rfn main() -> Int { 0 }"] "E_LEX"

#guard match unit #["// first\r\n \t   fn f() -> Int { missing }"] with
  | .error #[d] => d.code == "E_NAME" && d.span.line == 2 && d.span.column == 22
  | _ => false

#guard match Parser.parseFile limits ⟨.empty, "x", UInt64.size-1⟩ {} with
  | .error d => d.code == "E_LIMIT"
  | _ => false

#guard match unit #["// α\n", "// β\r\nfn f() -> Int { missing }"] with
  | .error #[d] =>
    d.code == "E_NAME" && d.span.line == 2 && d.span.column == 17 &&
    d.span.start == "// α\n".utf8ByteSize + 1 + "// β\r\nfn f() -> Int { ".utf8ByteSize
  | _ => false

#guard match unit #["fn main() -> Int { f(41) }", "fn f(n:Int) -> Int { n+1 }", "fn f(b:Bool) -> Int { 0 }"] with
  | .ok m => m.functions.size == 1 && m.generics.size == 1 && m.methods.size == 2
  | _ => false

private def closeAssignment : Bool := Id.run do
  let file : Source := ⟨.empty, ">=", 0⟩
  let .ok (token, next) := lex file {} | return false
  let .ok closer state := Parser.closeType.run { limits, file, token, next } | return false
  return closer == (⟨0,1,1,1⟩ : Span) && state.previous == closer &&
    state.token.value == "=" && state.token.span == (⟨1,2,1,2⟩ : Span)

#guard closeAssignment

private def bounded : Bool := Id.run do
  let paths := #["entry.vast".toUTF8, "helper.vast".toUTF8]
  let texts := #["fn main() -> Int { let x = show!(f()); x }",
    "// \"quoted\"\\\tπ\nfn f() -> Int { 42 }"]
  let encode := fun n => compile 10 { limits with bytes := n } paths texts
  let .ok (request, true) := encode limits.bytes | return false
  let .ok (exact, true) := encode request.size | return false
  let .error #[d] := encode (request.size - 1) | return false
  return request == exact && d.code == "E_LIMIT" && d.span == {}

#guard bounded

end Vastitas.Flat.Tests
