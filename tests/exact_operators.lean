import tests.common

namespace Vastitas.Test.ExactOperators

open Lean (Json toJson)
open System (FilePath)

@[test] def branch_local_operator_aliases_preserve_literal_inference : IO Unit := do
  let s ← Scratch.empty "branch aliases"
  s.writePackage "app" "
use std::operator::sub as minus;
fn main() -> Int {
    let n: Nat = 3;
    let outer = add;
    let a = if true { std::operator::add(1, 2) } else { n };
    let b = if true { outer(1, 2) } else { n };
    let c = if true { let f = std::operator::add; f(1, 2) } else { n };
    let d = if true { let f = minus; let g = f; g(1, 2) } else { n };
    let e = if true { let g = outer; g(1, 2) } else { n };
    if a == b && b == c && c == e && d == 0 { 42 } else { 1 }
}"
      ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42

@[test] def branch_lookup_does_not_reclassify_fixed_functions_as_operators : IO Unit := do
  let s ← Scratch.empty "fixed functions"
  for binding in #["let f = local;", "let f: Fn<(Int, Int), Int> = add;"] do
    let source := s!"fn local(x: Int, y: Int) -> Int \{ x + y }
            fn main() -> Int \{ let n: Nat = 3;
                let v = if true \{ {binding} f(1,2) } else \{ n }; int(v) }"
    s.writePackage "app" source ""
    discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_TYPE"

@[test] def named_and_glyph_exact_methods_agree_on_all_integer_keys : IO Unit := do
  let source := "
fn main() -> Int {
    let n: Nat = 5; let z: Nat = 0; let a: Int = -7;
    if std::operator::add(n,n) == n+n && std::operator::sub(z,n) == z-n
        && std::operator::mul(a,a) == a*a && std::operator::neg(a) == -a
        && std::operator::sub(a,2) == a-2 && std::operator::mul(n,n) == n*n
        && std::operator::add(a,2) == a+2
        && div(n,n) == n/n && div(a,n) == -2 && div(n,a) == 0
        && div(a,a) == 1 && div(a,z) == 0 && div(z,z) == z
        && std::operator::div(a,n) == a/n && 24 / 3 * 2 / 4 == 4
        && -7 / -3 == 3 { 42 } else { 0 }
}"
  native source #[] (exits 42) "exact-operators.vast"

@[test] def imported_operator_alias_and_same_spelling_local_family_are_distinct : IO Unit := do
  let s ← Scratch.empty "canonical operators"
  s.writePackage "app"
      "use std::operator::sub as cut; fn sub(a: Int, b: Int) -> Int { 90 } fn main() -> Int { let n: Nat = 1; if self::sub(0,1) == 90 && cut(n,2) == n-2 && cut(0,1) == n-n && cut(0,1) == -1 { 42 } else { 0 } }"
      ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  s.writePackage "other" "pub fn sub(a: Int,b: Int) -> Int { 99 }" ""
  s.writePackage "app" "fn main() -> Int { std::operator::sub(1,2) }" "std={path='../other'}"
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_NAME"

@[test] def division_promotion_does_not_admit_other_mixed_keys_or_nat_negation : IO Unit := do
  discard <| reject "fn f() -> Int { 7 % 2 }" "E_UNSUPPORTED" "rem.vast"
  discard <| reject "fn f() -> Int { fdiv(7,2) }" "E_NAME" "floor.vast"
  discard <| reject "fn div(x:Int,y:Int) -> Int { 99 } fn main() -> Int { div(3,2) }" "E_NAME"
      "ambiguous.vast"
  discard <| reject "fn f(n: Nat, i: Int) -> Int { std::operator::mul(n,i) }" "E_TYPE" "mixed.vast"
  discard <| reject "fn f(n: Nat) -> Int { std::operator::neg(n) }" "E_TYPE" "neg.vast"
  discard <| reject "fn f() -> Int { std::operator::div(true,true) }" "E_OPERATOR" "bool.vast"
  discard <| reject "fn f() -> Int { std::operator::div(1) }" "E_ARITY" "arity.vast"
  discard <| reject "fn f() -> Int { 4 /* 2 */ }" "E_UNSUPPORTED" "comment.vast"

@[test] def returned_revision_binds_spelling_and_both_mixed_division_keys : IO Unit := do
  let s ← Scratch.empty "operator revision"
  s.writePackage "app" "
use std::operator::div as quotient;
fn f(n: Nat, i: Int) -> Int {
    let a = n / i; let b = quotient(n,i); let c = i / n; let d = div(i,n);
    let e = n / n; let g = i / i; a
}
fn main() -> Int { f(1,2) }" ""
  let request ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  let response ← kernel (← request.get) "function-revision"
  let revision := response["function_revision"]
  let sites ← revision["pure"]["operator_sites"].items
  expect! sites.size == 6, s!"{repr sites}"
  expect! (← sites[0]?.must) == (← sites[1]?.must)
  expect! (← sites[2]?.must) == (← sites[3]?.must)
  let signatures ← sites.mapM (fun (site : Json) => do
        expect! site["id"]["package"]["source"] == "vastitas:compat:operators"
        expect! site["id"]["name"] == "div"
        return site["key"])
  expect! toJson signatures ==
      json% [["Nat", "Int"],
       ["Nat", "Int"],
       ["Int", "Nat"],
       ["Int", "Nat"],
       ["Nat", "Nat"],
       ["Int", "Int"]]
  request["expected_function_revision"].set revision
  expect! (← kernel (← request.get) "check")["function_revision_matched"] == true
  request["expected_function_revision"]["pure"]["operator_sites"][0]["key"].set
      (json% ["Int", "Int"])
  expect! (← kernel (← request.get) "check-entry")["ok"] == false

@[test] def a_lifted_lambda_cannot_capture_or_reinterpret_a_div_binding : IO Unit := do
  let s ← Scratch.empty "division capture"
  let source :=
      "fn main() -> Int { let div = fn(x:Int,y:Int)->Int { 99 }; let f = fn()->Int { div(7,2) }; f() }"
  s.writePackage "app" source ""
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_CAPTURE"
  for mode in #["check", "check-entry", "function-revision"] do
    assertWireRejected (← kernel raw mode) "E_CAPTURE"
  s.writePackage "app" (source.replace "{ div(7,2)" "{ std::operator::div(7,2)") ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 3

@[test] def exact_operator_families_are_static_values_with_checked_method_bodies : IO Unit := do
  let s ← Scratch.empty "operator Fn values"
  let program := "
use std::operator::sub as minus;
fn get() -> Fn<(Int,Nat),Int> { std::operator::div }
fn higher(f: Fn<(Nat,Int),Int>, n:Nat) -> Int { f(n,-2) }
fn main() -> Int {
    let op = minus; let n:Nat = 5; let z:Nat=0; let unbound = div;
    if op(n,8) == 0 && op(2,5) == z && get()(-7,n) == -2 && higher(unbound,n) == -2 { 42 } else { 1 }
}"
  s.writePackage "app" program ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  let request ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  let result ← kernel (← request.get) "function-revision"
  let revision := result["function_revision"]
  let families :=
      (← revision["families"].items).filter
          (fun (r : Json) => r["id"]["package"]["source"] == "vastitas:compat:operators")
  expect! families.size == 2
  expect! (← families.anyM
      (fun (r : Json) => do
        (pure (r["id"]["name"] == "sub")) <&&> (return (← r["dispatch"].items).size == 2)))
  expect! (← families.anyM
      (fun (r : Json) => do
        (pure (r["id"]["name"] == "div")) <&&> (return (← r["dispatch"].items).size == 4)))
  expect! (← revision["pure"]["static_uses"].items).any
      (fun (u : Json) => u["selection"]["id"]["name"] == "div")
  request["expected_function_revision"].set revision
  expect! (← kernel (← request.get) "check-entry")["function_revision_matched"] == true
  let bad := program.replace "Fn<(Int,Nat),Int>" "Fn<(Int,Nat),Bool>"
  s.writePackage "app" bad ""
  discard <| expectCode (← s.checkManifest "app/Vastitas.toml") "E_TYPE"
  native "fn main()->Int { let minus = std::operator::neg; minus(-42) }" #[] (exits 42)
      "flat-operator.vast"

@[test] def all_prelude_calls_and_values_select_the_canonical_owner : IO Unit := do
  let s ← Scratch.empty "arithmetic prelude"
  let source := "fn main() -> Int {
      let a = add; let s = sub; let m = mul; let n = neg; let d = div;
      if add(4,3) == a(4,3) && sub(4,3) == s(4,3) && mul(4,3) == m(4,3)
        && neg(4) == n(4) && div(4,3) == d(4,3) && a(4,3) == 4+3
        && s(4,3) == 4-3 && m(4,3) == 4*3 && n(4) == -4 && d(4,3) == 4/3 { 42 } else { 0 } }"
  s.writePackage "app" source ""
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  let req ← s.captured "app/Vastitas.toml" currentProtocol
  let resp ← kernel req "function-revision"
  let receipt := resp["function_revision"]
  for name in #["add", "sub", "neg", "mul", "div"] do
    let family ← ((← receipt["families"].items).find?
        (fun (f : Json) => f["id"]["name"] == name)).must
    expect! family["id"]["package"]["source"] == "vastitas:compat:operators"
    expect! (← receipt["pure"]["operator_sites"].items).any
        (fun (s : Json) => s["id"] == family["id"])

@[test] def short_qualified_and_glyph_spelling_record_the_same_checked_site : IO Unit := do
  let p ← Scratch.empty "arithmetic spelling revision"
  p.writePackage "app" "
fn main()->Int {
    let a=add(4,3); let b=std::operator::add(4,3); let c=4+3;
    let e=sub(4,3); let f=std::operator::sub(4,3); let g=4-3;
    let i=mul(4,3); let j=std::operator::mul(4,3); let k=4*3;
    let m=neg(3); let n=std::operator::neg(3); let o= -3;
    let q=div(4,3); let r=std::operator::div(4,3); let s=4/3; 42
}"
      ""
  let req ← p.captured "app/Vastitas.toml" currentProtocol
  let response ← kernel req "function-revision"
  let sites ← response["function_revision"]["pure"]["operator_sites"].items
  expect! sites.size == 15
  for (triple, op) in (sites.chunks 3).zip #["add", "sub", "mul", "neg", "div"] do
    expect! (← triple[0]?.must)["id"]["name"] == op
    expect! (← triple[0]?.must)["id"]["package"]["source"] ==
        "vastitas:compat:operators"
    expect! (← triple[0]?.must) == (← triple[1]?.must)
    expect! (← triple[1]?.must) == (← triple[2]?.must)

@[test] def a_short_name_cannot_select_a_conflicting_function_import_or_local_value : IO Unit := do
  let p ← Scratch.empty "conflicting operator names"
  p.writePackage "lib" "pub fn sum(x:Int,y:Int)->Int {90}" ""
  for src in #[
    "fn add(x:Int,y:Int)->Int {90} fn main()->Int { let f = add; f(1,2) }",
    "use lib::sum as mul; fn main()->Int { mul(1,2) }",
    "use lib::sum as div; fn main()->Int { let f = div; f(1,2) }",
    "use std::operator::add as sub; fn main()->Int { sub(4,3) }",
    "use std::operator::add as sub; fn main()->Int { let f = sub; f(4,3) }",
    "fn main()->Int { let neg = fn(x:Int)->Int { 99 }; let f = neg; f(1) }",
    "fn f(mul:Fn<(Int,Int),Int>)->Int { mul(1,2) } fn main()->Int { 0 }"] do
    p.writePackage "app" src "lib={path='../lib'}"
    let req ← p.captured "app/Vastitas.toml" currentProtocol
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel req mode) "E_NAME"
  native
      "fn mul(a:Int,b:Int)->Int { 42 } fn main()->Int { let f = self::mul; if f(1,2) == self::mul(1,2) { 42 } else { 0 } }"
      #[] (exits 42) "flat-local-operator.vast"

@[test] def the_revision_names_the_sole_method_and_result_at_every_integer_key : IO Unit := do
  let cases :=
      #[
        ("add", "n+n", "n,n", #["Nat", "Nat"], 0, "Nat"),
        ("add", "i+i", "i,i", #["Int", "Int"], 1, "Int"),
        ("sub", "n-n", "n,n", #["Nat", "Nat"], 0, "Nat"),
        ("sub", "i-i", "i,i", #["Int", "Int"], 1, "Int"),
        ("mul", "n*n", "n,n", #["Nat", "Nat"], 0, "Nat"),
        ("mul", "i*i", "i,i", #["Int", "Int"], 1, "Int"),
        ("neg", "-i", "i", #["Int"], 0, "Int"),
        ("div", "n/n", "n,n", #["Nat", "Nat"], 0, "Nat"),
        ("div", "n/i", "n,i", #["Nat", "Int"], 1, "Int"),
        ("div", "i/n", "i,n", #["Int", "Nat"], 2, "Int"),
        ("div", "i/i", "i,i", #["Int", "Int"], 3, "Int")]
  let mut source := "fn probe(n: Nat, i: Int) -> Int {\n"
  for (index, (name, glyph, arguments, _, _, result)) in cases.enumerated do
    source := source ++ s!"let glyph{index}: {result} = {glyph};\n"
    source := source ++ s!"let named{index}: {result} = std::operator::{name}({arguments});\n"
  source := source ++ "i }\nfn main() -> Int { probe(5,7) }\n"
  let s ← Scratch.empty "integer method revision"
  s.writePackage "app" source ""
  let wire ← Place.of (← s.captured "app/Vastitas.toml" currentProtocol)
  let response ← kernel (← wire.get) "function-revision"
  let revision := response["function_revision"]
  let sites ← revision["pure"]["operator_sites"].items
  expect! sites.size == 2 * cases.size
  for (sites, (name, _, _, key, ordinal, result)) in (sites.chunks 2).zip cases do
    expect! (← sites[0]?.must) == (← sites[1]?.must)
    expect! (← sites[0]?.must)["id"]["name"] == name
    expect! (← sites[0]?.must)["id"]["package"]["source"] ==
        "vastitas:compat:operators"
    expect! (← sites[0]?.must)["key"] == toJson key
    expect! (← sites[0]?.must)["method"] ==
        json% {"ordinal": $(ordinal), "result": $(result)}
  wire["expected_function_revision"].set revision
  expect! (← kernel (← wire.get) "check")["function_revision_matched"] == true
  let mixed ← (sites.findIdx? (fun (s : Json) => s["key"] == json% ["Nat", "Int"])).must
  for method in #[json% {"ordinal": 2, "result": "Int"}, json% {"ordinal": 1, "result": "Nat"}] do
    let changed ← Place.of (← wire.get)
    changed["expected_function_revision"]["pure"]["operator_sites"][mixed]["method"].set method
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← changed.get) mode) "E_FUNCTION_REVISION"

end Vastitas.Test.ExactOperators
