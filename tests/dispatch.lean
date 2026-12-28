import tests.common

/-! Stage 1a source declarations must be independently resolved by the Lean kernel. -/
namespace Vastitas.Test.Dispatch

open Lean (Json toJson)
open System (FilePath)

/-- The name of each test's source file; it has a space. -/
def FILE : String := "dispatch input.vast"

def check (source : String) : IO Output := do
  Test.check source FILE

def reject (source : String) (code : String) : IO String := do
  Test.reject source code FILE

def native (source : String) (libraries : Array FilePath) (expected : Run) : IO Unit := do
  Test.native source libraries expected FILE

def request (source : String) : IO Json := do
  Test.request source "forged-dispatch.vast"

def kernel (request : Json) : IO Json := do
  Test.kernel request "check-entry"

def assertRejected (request : Json) (code : String) : IO Json := do
  let expectedVersion := request["version"]
  let response ← Test.assertRejected request code
  expect! response["version"] == expectedVersion, s!"{response.compress}"
  return response

@[test] def native_generic_arithmetic_uses_explicit_source_libraries : IO Unit := do
  let libraries ← #["generic.vast", "nat.vast", "int.vast"].mapM
      (fun (file : String) => do return (← root) / "stdlib/src/arithmetic" / file)
  Test.native (← read "examples/book/dispatch/dispatch-arithmetic.vast") libraries
      (shows #["maximum(nat_to_int(total), 41) = 42"]) FILE

@[test] def unused_specializations_are_checked_and_recorded_once_per_family : IO Unit := do
  let source := fun (parameters : Array String) => do
    let typed := parameters.map (fun p => s!"{p}: Any")
    request s!"fn wide({parameters.joined ","}) domain();
fn wide({typed.joined ","}) -> Int \{ 0 }
fn unused() -> Int \{ 7 }
fn main() -> Int \{ 42 }"
  -- The checker accepts all 4^6 specializations of six parameters.
  -- The LLVM module contains just the entry.
  let limit ← source #["a", "b", "c", "d", "e", "f"]
  expect! (← Test.kernel limit "check-entry")["ok"] == true
  let build := #["llvm-build", llvmTriple, llvmLayout]
  let result ← kernelWithArgs limit build
  expect! result["ok"] == true
  let names ← result["llvm"]["unreachable"].items
  expect! names.size == 2 && names.any (·.text?.any (·.endsWith "::wide")) &&
      names.any (·.text?.any (·.endsWith "::unused"))
  expect! (← (← lowered limit).functions).size == 1
  discard <| reject "fn wide(x) domain();
fn wide(x: Any) -> Int { x + 1 }
fn main() -> Int { 0 }" "E_TYPE"

@[test] def four_thousand_uncalled_root_functions_have_dispositions : IO Unit := do
  let names := (Array.range 4096).map (fun i => s!"f{i}")
  let body := String.join (names.toList.map (fun name => s!"fn {name}(x: Int) -> Int \{ x + 1 }\n"))
  let program := body ++ "fn main() -> Int { 42 }"
  let response ← kernelWithArgs (← request program) #["llvm-build", llvmTriple, llvmLayout]
  expect! response["ok"] == true
  let absent ← (← response["llvm"]["unreachable"].items).mapM fun n => do
    return (← n.text).splitOn "::" |>.getLast!
  expect! absent.size == names.size && absent.qsort (· < ·) == names.qsort (· < ·)
  native program #[] (exits 42)
  discard <| reject "fn unused() -> Int { false } fn main() -> Int { 42 }" "E_TYPE"

@[test] def specialization_cycles_use_readable_names : IO Unit := do
  let message ← reject "fn recursive(x) domain((Int));
fn recursive(x: Int) -> Int { recursive(x) }" "E_RECURSION"
  expect! message.contains "`recursive(Int)` → `recursive(Int)`", message
  expect! !message.contains "__vastitas_", message

@[test] def native_dispatch_lowering_preserves_dependent_geometry_and_packages : IO Unit := do
  native "fn scalar_dimension(n) domain((Nat));
fn scalar_dimension(n: Nat) -> Int { int(n) }
fn make_ordinary(n: Nat) -> Pointed<Scheme, QQ> {
    let A = Affine(QQ, n);
    pack { scheme: A, point: origin(A) }
}
fn make_smooth(n: Nat) -> Pointed<CInfScheme, CInfReal> {
    let B = Affine(CInfReal, n);
    pack { scheme: B, point: origin(B) }
}
fn keep_ordinary(X: Scheme, p: Point<X, Base(QQ)>) -> Point<X, Base(QQ)> {
    apply(id(X), p)
}
fn keep_smooth(Y: CInfScheme, p: Point<Y, Base(CInfReal)>) -> Point<Y, Base(CInfReal)> {
    apply(compose(id(Y), id(Y)), p)
}
fn main() -> Int {
    unpack make_ordinary(3) as { scheme: X, point: p };
    let q: Point<X, Base(QQ)> = keep_ordinary(X, p);
    let ordinary = pack { scheme: X, point: apply(id(X), q) };
    unpack ordinary as { scheme: Z, point: r };
    let checked: Point<Z, Base(QQ)> = keep_ordinary(Z, r);
    unpack make_smooth(4) as { scheme: Y, point: s };
    let t: Point<Y, Base(CInfReal)> = keep_smooth(Y, s);
    scalar_dimension(dim(Z)) + scalar_dimension(dim(Y)) + 35
}"
      #[] (exits 42)

@[test] def library_method_diagnostics_keep_original_files_and_lines_after_lowering : IO Unit := do
  let scratch ← Scratch.empty "dispatch"
  let application ← scratch.write FILE "fn broken(x) domain((Int));\nfn main() -> Int { broken(0) }"
  let library := scratch.path / "method body.vast"
  write library "// library declaration\n\nfn broken(x: Int) -> Int {\n    true\n}\n"
  let output ← (← cli).arg "check" |>.arg application |>.arg "--lib" |>.arg library |>.output
  expect! !output.success
  let message ← utf8 output.stderr
  expect! message.contains s!"{library}:4:5: E_TYPE: ", message
  write application "fn cross(x) domain((Int));\nfn main() -> Int { cross(0) }"
  let broad := scratch.path / "broad method.vast"
  let ordered := scratch.path / "ordered method.vast"
  write broad "// broad\nfn cross(x: Number) -> Int { 1 }\n"
  write ordered "// capability method\n\nfn cross(x: Any) -> Int requires (HasOrder) { 2 }\n"
  let output ← (← cli).arg "check"
      |>.arg application
      |>.arg "--lib"
      |>.arg broad
      |>.arg "--lib"
      |>.arg ordered
      |>.output
  expect! !output.success
  let message ← utf8 output.stderr
  expect! message.contains ": E_DISPATCH_AMBIGUOUS: ", message
  expect! message.contains s!"{broad}:2:1: note: ", message
  expect! message.contains s!"{ordered}:3:1: note: ", message

@[test] def native_nominal_and_capability_selection_is_declaration_order_independent : IO Unit := do
  let families := "fn choose(value) domain((Int), (Nat), (Bool), (Unit));
fn rank(value) domain((Int), (Nat), (Bool), (Unit));"
  let methods :=
      #[
        "fn choose(x: Any) -> Int { 10 }",
        "fn choose(x: Number) -> Int { 20 }",
        "fn choose(x: Int) -> Int { 30 }",
        "fn rank(x: Any) -> Int requires (HasEq) { 1 }",
        "fn rank(x: Any) -> Int requires (HasOrder) { 2 }"]
  let main := "fn main() -> Int {
    let n: Nat = 0;
    let selection = choose(0) == 30 && choose(n) == 20 && choose(true) == 10 && choose(()) == 10;
    let capabilities = rank(0) == 2 && rank(n) == 2 && rank(false) == 1 && rank(()) == 1;
    if selection && capabilities { 42 } else { -1 }
}"
  for ordered in #[methods, methods.reverse] do
    native s!"{families}\n{ordered.joined "\n"}\n{main}" #[] (exits 42)

@[test] def empty_families_and_zero_argument_domains_have_distinct_meanings : IO Unit := do
  native "fn empty(x) domain();
fn constant() domain(());
fn constant() -> Int { 42 }
fn main() -> Int { constant() }" #[] (exits 42)
  discard <| reject "fn empty(x) domain();
fn empty(x: Int) -> Int { 42 }
fn main() -> Int { empty(0) }" "E_DISPATCH_DOMAIN"
  discard <| reject "fn constant() domain(());
fn constant() -> Int requires (HasEq) { 42 }" "E_CAPABILITY"

@[test] def coverage_is_checked_without_call_sites : IO Unit := do
  discard <| reject "fn missing(x) domain((Int));" "E_DISPATCH_COVERAGE"
  discard <| reject "fn partial(x) domain((Int), (Nat));
fn partial(x: Int) -> Int { x }" "E_DISPATCH_COVERAGE"

@[test] def ambiguity_outside_the_callable_domain_cannot_be_hidden : IO Unit := do
  let message ← reject "fn cross(x, y) domain((Bool, Bool));
fn cross(x: Any, y: Any) -> Int { 0 }
fn cross(x: Number, y: Any) -> Int { 1 }
fn cross(x: Any, y: Number) -> Int { 2 }" "E_DISPATCH_AMBIGUOUS"
  expect! message.contains "cross", message

@[test] def specificity_uses_the_product_order_not_current_inhabitants : IO Unit := do
  discard <| reject "fn cross(x) domain((Int), (Nat));
fn cross(x: Number) -> Int { 1 }
fn cross(x: Any) -> Int requires (HasOrder) { 2 }" "E_DISPATCH_AMBIGUOUS"
  let message ← reject "fn describe(x) domain((Int), (Nat));
fn describe(x: Number) -> Int requires (HasOrder) { 1 }
fn describe(x: Int) -> Int { 2 }" "E_DISPATCH_AMBIGUOUS"
  for expected in #[
    "describe(Number) requires (HasOrder)",
    "describe(Int)",
    "has narrower selectors",
    "does not require HasOrder",
    "has stronger requirements",
    "help: declare `describe(Int) requires (HasOrder)`"] do
    expect! message.contains expected, s!"missing {expected}: {message}"

@[test] def pairwise_repairs_do_not_discharge_a_triple_ambiguity : IO Unit := do
  discard <| reject "fn triple(x, y, z) domain((Int, Int, Int));
fn triple(x: Int, y: Any, z: Any) -> Int { 1 }
fn triple(x: Any, y: Int, z: Any) -> Int { 2 }
fn triple(x: Any, y: Any, z: Int) -> Int { 3 }
fn triple(x: Int, y: Int, z: Any) -> Int { 4 }
fn triple(x: Int, y: Any, z: Int) -> Int { 5 }
fn triple(x: Any, y: Int, z: Int) -> Int { 6 }" "E_DISPATCH_AMBIGUOUS"

@[test] def canonical_capability_duplicates_and_impossible_requirements_are_rejected : IO Unit := do
  discard <| reject "fn duplicate(x) domain((Int));
fn duplicate(x: Int) -> Int requires (HasOrder) { 1 }
fn duplicate(x: Int) -> Int requires (HasEq, HasOrder) { 2 }" "E_DUPLICATE"
  discard <| reject "fn impossible(x) domain((Bool));
fn impossible(x: Bool) -> Int requires (HasOrder) { 1 }" "E_CAPABILITY"
  discard <| reject "fn unknown(x) domain((Int));
fn unknown(x: Int) -> Int requires (HasMetric) { 1 }" "E_CAPABILITY"

@[test] def key_limit_applies_to_the_whole_universe_even_for_an_empty_domain : IO Unit := do
  success (← check "fn boundary(p0, p1, p2, p3, p4, p5) domain();")
  discard <| reject "fn excessive(p0, p1, p2, p3, p4, p5, p6) domain();" "E_LIMIT"

@[test] def every_applicable_body_is_checked_including_nonwinners_and_unexported_keys : IO Unit := do
  discard <| reject "fn hidden(x) domain((Int), (Nat));
fn hidden(x: Number) -> Int { x }
fn hidden(x: Int) -> Int { 1 }
fn hidden(x: Nat) -> Int { 2 }" "E_TYPE"
  discard <| reject "fn hidden(x) domain((Int));
fn hidden(x: Number) -> Int { x }
fn hidden(x: Int) -> Int { 1 }" "E_TYPE"

@[test] def expected_result_types_do_not_select_a_different_overload : IO Unit := do
  discard <| reject "fn identity(x) domain((Int), (Nat));
fn identity(x: Int) -> Int { x }
fn identity(x: Nat) -> Nat { x }
fn main() -> Int { let n: Nat = identity(1); 0 }" "E_TYPE"
  discard <| reject "fn add(x, y) domain((Int, Int), (Nat, Nat));
fn add(x: Int, y: Int) -> Int { x + y }
fn add(x: Nat, y: Nat) -> Nat { x + y }
fn main() -> Int { let n: Nat = 1; self::add(n, 1) }" "E_DISPATCH_DOMAIN"

@[test] def recursion_is_checked_after_concrete_method_selection : IO Unit := do
  discard <| reject "fn recursive(x) domain((Int));
fn recursive(x: Int) -> Int { recursive(x) }" "E_RECURSION"
  native "fn promote(x) domain((Int), (Nat));
fn promote(x: Nat) -> Int { promote(int(x)) }
fn promote(x: Int) -> Int { x + 1 }
fn main() -> Int { let n: Nat = 41; promote(n) }" #[] (exits 42)

@[test] def forged_protocol_capabilities_and_candidate_hints_cannot_bypass_the_kernel : IO Unit := do
  let valid ← request "fn pick(x) domain((Bool));
fn pick(x: Bool) -> Int requires (HasEq) { 42 }
fn main() -> Int { pick(true) }"
  expect! (← kernel valid)["ok"] == true
  let otherProtocol ← Place.of valid
  otherProtocol["version"].set (json% 1)
  discard <| assertRejected (← otherProtocol.get) "E_PROTOCOL"
  let forgedFacts ← Place.of valid
  (flatModule forgedFacts)["methods"][0]["requires"].set (json% ["HasOrder"])
  discard <| assertRejected (← forgedFacts.get) "E_CAPABILITY"
  -- No field can claim a capability: a claimed fact, at the top of the
  -- request or as nested evidence, is an unknown field.
  let claimed ← Place.of (← forgedFacts.get)
  claimed["capabilities"].set (json% {"Bool": ["HasEq", "HasOrder"]})
  discard <| assertRejected (← claimed.get) "E_PROTOCOL"
  (flatModule forgedFacts)["generics"][0]["available_capabilities"].set (json% ["HasOrder"])
  (flatModule forgedFacts)["methods"][0]["capability_evidence"].set (json% {"HasOrder": true})
  discard <| assertRejected (← forgedFacts.get) "E_PROTOCOL"
  let ambiguous ← Place.of (← request "fn cross(x) domain((Int));
fn cross(x: Number) -> Int { 1 }
fn cross(x: Any) -> Int requires (HasOrder) { 2 }
fn main() -> Int { cross(0) }")
  discard <| assertRejected (← ambiguous.get) "E_DISPATCH_AMBIGUOUS"
  -- A claimed certificate or selection is an unknown field.
  let certified ← Place.of (← ambiguous.get)
  certified["dispatch_certificate"].set (json% {"coherent": true, "covered": true})
  discard <| assertRejected (← certified.get) "E_PROTOCOL"
  (flatModule ambiguous)["generics"][0]["selected_method"].set (json% 0)
  (flatModule ambiguous)["functions"][0]["body"]["result"]["candidate"].set (json% 0)
  discard <| assertRejected (← ambiguous.get) "E_PROTOCOL"

@[test] def forged_private_names_and_dispatch_types_are_independently_rejected : IO Unit := do
  let valid ← request "fn pick(x) domain((Int));
fn pick(x: Int) -> Int { x }
fn main() -> Int { pick(42) }"
  -- No source declaration has a reserved name, so a call or a variable of
  -- one does not resolve; a binder of one is reserved.
  let privateCall ← Place.of valid
  (flatModule privateCall)["functions"][0]["body"]["result"]["callee"].set
      (json% "__vastitas_method_0_0")
  discard <| assertRejected (← privateCall.get) "E_NAME"
  let privateBinding ← Place.of valid
  (flatModule privateBinding)["methods"][0]["params"][0]["name"].set (json% "__vastitas_parameter")
  discard <| assertRejected (← privateBinding.get) "E_RESERVED"
  let privateVariable ← Place.of valid
  (flatModule privateVariable)["methods"][0]["body"]["result"]["name"].set
      (json% "__vastitas_parameter")
  discard <| assertRejected (← privateVariable.get) "E_NAME"
  let invalidDomain ← Place.of valid
  (flatModule invalidDomain)["generics"][0]["domain"][0][0]["name"].set (json% "Number")
  discard <| assertRejected (← invalidDomain.get) "E_TYPE"
  let invalidSelector ← Place.of valid
  -- `Scheme` is no scalar selector, and the module declares no such name.
  (flatModule invalidSelector)["methods"][0]["params"][0]["ty"]["name"].set (json% "Scheme")
  discard <| assertRejected (← invalidSelector.get) "E_NAME"
  -- A selector that names a declared function or generic resolves, but it
  -- is no abstract type.
  for name in #["main", "pick"] do
    let declaredSelector ← Place.of valid
    (flatModule declaredSelector)["methods"][0]["params"][0]["ty"]["name"].set (toJson name)
    let response ← assertRejected (← declaredSelector.get) "E_TYPE"
    expect! response["diagnostics"][0]["message"] == "expected an abstract type declaration",
      s!"{name}: {response.compress}"

end Vastitas.Test.Dispatch
