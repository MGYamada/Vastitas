import tests.common

/-! Bodyless contracts extend callable domains, without entering dispatch selection. -/
namespace Vastitas.Test.AbstractContracts

open Lean (Json toJson)
open System (FilePath)

def TYPES : String := "abstract type Numeric; subtype Nat <: Numeric; subtype Int <: Numeric;"

def METHODS : String := "fn widen(x: Nat) -> Int { int(x) } fn widen(x: Int) -> Int { x }"

def CONTRACT : String := "fn widen(x: Numeric) -> Int domain((Numeric));"

def reject (source : String) (code : String) : IO Unit := do
  discard <| Test.reject source code "contracts.vast"
  let raw ← request source "contracts.vast"
  discard <| assertRejected raw code

@[test] def abstract_domains_extend_empty_generic_domains_with_and_without_functions : IO Unit := do
  for main in #[
    "fn main() -> Int { let f = fn(x: Int) -> Int { widen(x) }; let n: Nat = 20; widen(n) + f(22) }",
    "fn main() -> Int { let n: Nat = 20; widen(n) + widen(22) }"] do
    let source := s!"{TYPES} fn widen(x) domain(); {CONTRACT} {METHODS} {main}"
    native source #[] (exits 42) "contracts.vast"
  let s ← Scratch.empty "contract library"
  let library ← s.write "library.vast" s!"{TYPES} fn widen(x) domain(); {CONTRACT} {METHODS}"
  native "fn main() -> Int { widen(42) }" #[library] (exits 42) "contracts.vast"

@[test] def callable_union_and_overlapping_contracts_are_order_independent : IO Unit := do
  let declarations :=
      #[
        TYPES,
        "fn widen(x) domain((Bool));",
        CONTRACT,
        "fn widen(x: Any) -> Int domain((Nat), (Bool), (Nat));",
        "fn widen(x: Int) -> Int domain((Int));",
        "fn widen(x: Bool) -> Int { if x { 2 } else { 0 } }",
        METHODS]
  for reversed in #[false, true] do
    let mut parts := declarations
    if reversed then
      parts := parts.reverse
    native
        (parts.joined "\n" ++
            "fn main() -> Int { let n: Nat = 20; widen(n) + widen(20) + widen(true) }") #[]
        (exits 42) "contracts.vast"

@[test] def empty_domains_are_explicit_and_nullary_contracts_are_callable : IO Unit := do
  success
      (← check "abstract type Empty; fn f(x) domain(); fn f(x: Empty) -> Int domain();"
          "contracts.vast")
  reject "abstract type Empty; fn f(x) domain(); fn f(x: Empty) -> Int domain((Empty));"
      "E_CONTRACT_EMPTY"
  reject
      "abstract type Empty; fn f(x) domain(); fn f(x: Any) -> Int domain((Int), (Empty)); fn f(x: Int) -> Int { x }"
      "E_CONTRACT_EMPTY"
  native "fn f() domain(); fn f() -> Int domain(()); fn f() -> Int { 42 } fn main() -> Int { f() }"
      #[] (exits 42) "contracts.vast"
  reject "fn f() domain(); fn f() requires (HasEq) -> Int domain(()); fn f() -> Int { 42 }"
      "E_CONTRACT_DOMAIN"

@[test] def each_contract_domain_must_satisfy_its_selectors_and_capabilities : IO Unit := do
  for (contract, code) in #[
    ("fn f(x: Int) -> Int domain((Number));", "E_CONTRACT_DOMAIN"),
    ("fn f(x: Any) requires (HasOrder) -> Int domain((Any));", "E_CONTRACT_DOMAIN"),
    ("fn f(x: Any) requires (Unknown) -> Int domain();", "E_CAPABILITY"),
    ("fn f(x: Any) -> Int domain((Int, Int));", "E_ARITY"),
    ("fn f() -> Int domain();", "E_ARITY"),
    ("fn f(x: Any) -> Int domain((Missing));", "E_NAME")] do
    reject s!"fn f(x) domain(); {contract} fn f(x: Any) -> Int \{ 0 }" code
  native
      "abstract type A; abstract type B; subtype Int <: A; subtype Int <: B; fn f(x) domain(); fn f(x: A) requires (HasOrder) -> Int domain((B)); fn f(x: Int) -> Int { x } fn main() -> Int { f(42) }"
      #[] (exits 42) "contracts.vast"

@[test] def contracts_never_supply_candidates_or_select_by_result_type : IO Unit := do
  reject s!"{TYPES} fn widen(x) domain(); {CONTRACT}" "E_DISPATCH_COVERAGE"
  reject
      s!"{TYPES} fn widen(x) domain(); {CONTRACT} fn widen(x: Any) requires (HasOrder) -> Int \{ 0 } fn widen(x: Numeric) -> Int \{ 0 }"
      "E_DISPATCH_AMBIGUOUS"
  reject
      "fn f(x) domain(); fn f(x: Number) -> Int domain((Nat)); fn f(x: Number) -> Int { 0 } fn f(x: Nat) -> Nat { x }"
      "E_CONTRACT_RESULT"
  reject
      s!"{TYPES} fn widen(x) domain(); {CONTRACT} {METHODS} fn widen(x: Nat) -> Nat domain((Nat));"
      "E_CONTRACT_RESULT"
  -- Even nonwinning and domain-external concrete bodies are independently checked.
  reject
      "fn f(x) domain(); fn f(x: Int) -> Int domain((Int)); fn f(x: Any) -> Int { x } fn f(x: Int) -> Int { x }"
      "E_TYPE"
  reject
      "fn f(x) domain(); fn f(x: Int) -> Int domain((Int)); fn f(x: Int) -> Int { x } fn f(x: Bool) -> Int { x }"
      "E_TYPE"

@[test] def pair_contract_results_are_exact_and_do_not_admit_numeric_coercions : IO Unit := do
  native
      "fn f(x) domain(); fn f(x: Int) -> Pair<Int> domain((Int)); fn f(x: Int) -> Pair<Int> { pair(x, x) } fn main() -> Int { pair_first(f(21)) + pair_second(f(21)) }"
      #[] (exits 42) "contracts.vast"
  reject
      "fn f(x) domain(); fn f(x: Int) -> Pair<Nat> domain((Int)); fn f(x: Int) -> Pair<Int> { pair(x, x) }"
      "E_CONTRACT_RESULT"
  reject
      "fn f(x) domain(); fn f(x: Nat) -> Int domain((Nat)); fn f(x: Nat) -> Int { int(x) } fn main() -> Int { f(1) }"
      "E_DISPATCH_DOMAIN"

@[test] def raw_contract_ir_cannot_bypass_result_domain_or_protocol_checks : IO Unit := do
  let raw ← request s!"{TYPES} fn widen(x) domain(); {CONTRACT} {METHODS}" "contracts.vast"
  expect! raw["version"] == currentProtocol
  let module ← Place.of raw["packages"][0]["modules"][0]
  expect! ((← module["abstract_methods"][0].get).get? "body").isNone
  expect! (← kernel raw "check")["ok"] == true
  for (mutation, code) in #[
    ("result", "E_CONTRACT_RESULT"),
    ("body", "E_PROTOCOL"),
    ("winner", "E_PROTOCOL"),
    ("domain", "E_CONTRACT_DOMAIN"),
    ("span", "E_PROTOCOL"),
    -- An extra parameter changes the contract's arity, which the kernel
    -- compares with its generic's first.
    ("extra parameter", "E_ARITY"),
    ("function", "E_PROTOCOL")
  ] do
    let bad ← Place.of raw
    let contract := (flatModule bad)["abstract_methods"][0]
    match mutation with
    | "result" => contract["return_type"]["name"].set (json% "Nat")
    | "body" => contract["body"].set (← module["methods"][0]["body"].take)
    | "winner" => contract["selected"].set (json% 0)
    | "domain" => contract["domain"][0][0]["path"].set (json% ["Bool"])
    | "span" => contract["domain"][0][0]["span"]["line"].set (json% 0)
    | "extra parameter" =>
      let param ← contract["params"][0].get
      contract["params"].push param
    | _ =>
      contract["return_type"].set
          (json% {"kind": "function",
           "params": [],
           "return_type": {"kind": "named", "name": "Int"}})
    discard <| assertRejected (← bad.get) code

/-- A forged 2-ary contract that repeats a parameter name, with the arity of
its generic, reaches the kernel's duplicate-parameter check in `check` and
in `emit`. -/
@[test] def raw_contract_ir_cannot_repeat_a_parameter_name : IO Unit := do
  let raw ← request
      s!"{TYPES} fn join(x, y) domain(); fn join(x: Numeric, y: Numeric) -> Int domain((Numeric, Numeric)); fn join(x: Numeric, y: Numeric) -> Int \{ 1 }"
      "contracts.vast"
  expect! (← kernel raw "check")["ok"] == true
  let bad ← Place.of raw
  let params := (flatModule bad)["abstract_methods"][0]["params"]
  expect! (← params.get).items?.map (·.size) == some 2, s!"{(← params.get).compress}"
  params[1]["name"].set (← params[0]["name"].get)
  for mode in #["check", "check-entry"] do
    let response ← kernel (← bad.get) mode
    assertWireRejected response "E_DUPLICATE"
    expect! response["diagnostics"][0]["message"] == "duplicate abstract method parameter",
      s!"{response.compress}"

@[test] def package_contracts_resolve_aliases_but_keep_exact_generic_owner_authority : IO Unit := do
  let s ← Scratch.empty "contract packages"
  s.writePackage "lib"
      "pub mod types { pub abstract type Numeric; subtype Int <: Numeric; } pub use types::Numeric as N; pub fn f(x) domain(); fn f(x: N) -> Int domain((N)); fn f(x: Int) -> Int { x }"
      ""
  s.writePackage "app" "use dep::f as call; fn main() -> Int { call(42) }" "dep={path='../lib'}"
  success
      (← (← cli).within s.path |>.args #["check", "--manifest-path", "app/Vastitas.toml"] |>.output)
  success
      (← (← cli).within s.path
          |>.args #["build", "--manifest-path", "app/Vastitas.toml", "-o", "program"]
          |>.output)
  let output ← (Command.new (s.path / "program")).output
  expect! (← ran output) == exits 42
  for (source, code) in #[
    ("fn dep::f(x: Int) -> Int domain((Int));", "E_OWNER"),
    ("use dep::f as imported; fn imported(x: Int) -> Int domain();", "E_OWNER"),
    ("pub fn f(x) domain(); mod child { fn super::f(x: Int) -> Int domain(); }", "E_OWNER")] do
    discard <| s.write "app/main.vast" source
    let output ← (← cli).within s.path
        |>.args #["check", "--manifest-path", "app/Vastitas.toml"]
        |>.output
    expect! !output.success
    discard <| expectCode output code

@[test] def raw_package_contracts_cannot_forge_edit_rights_or_erase_contracts : IO Unit := do
  let s ← Scratch.empty "contract authority"
  s.writePackage "lib"
      "pub fn f(x) domain(); fn f(x: Int) -> Int domain((Int)); fn f(x: Int) -> Int { x }" ""
  s.writePackage "app" "fn main() -> Int { dep::f(42) }" "dep={path='../lib'}"
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  expect! (← kernel raw "check")["ok"] == true
  let packages ← raw["packages"].items
  let lib ← (packages.findIdx? (fun (p : Json) => p["name"] == "lib")).must
  let app ← (packages.findIdx? (fun (p : Json) => p["name"] == "app")).must
  let bad ← Place.of raw
  let contract ← Place.of (← bad["packages"][lib]["modules"][0]["abstract_methods"][0].get)
  contract["name"].set (json% "dep::f")
  bad["packages"][app]["modules"][0]["abstract_methods"].set (json% [$((← contract.get))])
  discard <| assertRejected (← bad.get) "E_OWNER"
  let bad ← Place.of raw
  bad["packages"][lib]["modules"][0]["abstract_methods"][0]["domain"][0][0]["path"].set
      (json% ["Nat"])
  discard <| assertRejected (← bad.get) "E_CONTRACT_DOMAIN"

@[test] def tuple_domains_expand_products_and_preserve_the_key_space_limit : IO Unit := do
  native
      s!"{TYPES} fn f(x, y) domain(); fn f(x: Numeric, y: Bool) requires (HasEq) -> Int domain((Numeric, Bool)); fn f(x: Nat, y: Bool) -> Int \{ if y \{ int(x) } else \{ 0 } } fn f(x: Int, y: Bool) -> Int \{ if y \{ x } else \{ 0 } } fn main() -> Int \{ let n: Nat = 20; f(n, true) + f(22, true) }"
      #[] (exits 42) "contracts.vast"
  reject
      "fn f(a,b,c,d,e,farg,g) domain(); fn f(a: Any,b: Any,c: Any,d: Any,e: Any,farg: Any,g: Any) -> Int domain();"
      "E_LIMIT"
  -- A malformed base domain is not silently discarded by canonical union.
  reject "fn f(x) domain((Int, Int)); fn f(x: Int) -> Int domain();" "E_DISPATCH_DOMAIN"

end Vastitas.Test.AbstractContracts
