import tests.common

/-! Stage 1b function values are independently checked and specialized by Lean. -/
namespace Vastitas.Test.Functions

open Lean (Json toJson)
open System (FilePath)

/-- The name of each test's source file; it has a space. -/
def FILE : String := "function input.vast"

def check (source : String) : IO Output := do
  Test.check source FILE

def reject (source : String) (code : String) : IO String := do
  Test.reject source code FILE

def native (source : String) (libraries : Array FilePath) (expected : Run) : IO Unit := do
  Test.native source libraries expected FILE

def request (source : String) : IO Json := do
  Test.request source "forged-dispatch.vast"

/-- The functions of the flat unit's request. -/
def functions (request : Place) : Place := (flatModule request)["functions"]

def kernel (request : Json) : IO Json := do
  Test.kernel request "check-entry"

def assertRejected (request : Json) (code : String) : IO Unit := do
  let response ← Test.assertRejected request code
  expect! response["version"] == currentProtocol, s!"{response.compress}"

@[test] def independent_function_budgets_do_not_depend_on_order_or_unused_lambdas : IO Unit := do
  let mut functions := #["fn main() -> Int { f0() }"]
  for i in [0:1499] do
    functions := functions.push s!"fn f{i}() -> Int \{ f{i + 1}() }"
  functions := functions.push "fn f1499() -> Int { 42 }"
  for reversed in #[false, true] do
    if reversed then
      functions := functions.reverse
    for lambda in #["", "\nfn unused() -> Int { let g = fn(x: Int) -> Int { x }; g(1) }"] do
      success (← check (functions.joined "\n" ++ lambda))
  let body := String.join ((Array.range 4100).map (fun i => s!"let x{i} = 0;\n")).toList
  for lambda in #["", "fn unused() -> Int { let g = fn(x: Int) -> Int { x }; g(1) }"] do
    discard <| reject s!"fn main() -> Int \{ {body} 42 }\n{lambda}" "E_LIMIT"

@[test] def function_result_dependencies_resume_with_the_original_static_target : IO Unit := do
  native
      "fn main() -> Int { first()(41) }\nfn first() -> Fn<Int, Int> { second() }\nfn second() -> Fn<Int, Int> { fn(value: Int) -> Int { value + 1 } }"
      #[] (exits 42)
  discard <| reject
      "fn first() -> Fn<Int, Int> { second() }\nfn second() -> Fn<Int, Int> { first() }\nfn main() -> Int { first()(1) }"
      "E_RECURSION"

@[test] def shared_specializations_preserve_native_results_and_recursion_diagnostics : IO Unit := do
  let declarations :=
      #[
        "fn relay(callback: Fn<Int, Int>, x: Int) -> Int { callback(x) }",
        "fn leaf(x: Int) -> Int { x }",
        "fn left(x: Int) -> Int { relay(leaf, x) }",
        "fn right(x: Int) -> Int { relay(leaf, x) }"]
  for reversed in #[false, true] do
    let mut functions := declarations
    if reversed then
      functions := functions.reverse
    for main in #[
      "fn main() -> Int { left(10) + right(22) + left(10) }",
      "fn main() -> Int { let g = fn(x: Int) -> Int { x }; g(left(10) + right(22) + left(10)) }"] do
      native (functions.joined "\n" ++ main) #[] (exits 42)
  for extra in #["", "fn unused() -> Int { let g = fn(x: Int) -> Int { x }; g(0) }"] do
    let message ← reject
        s!"fn main() -> Int \{ a() }\nfn a() -> Int \{ b() }\nfn b() -> Int \{ a() }\n{extra}"
        "E_RECURSION"
    expect! message.contains "`a` → `b` → `a`", message

def forwardingChain (count : Nat) (returnsFunction : Bool) (reversed : Bool) : String := Id.run do
  let resultType := if returnsFunction then "Fn<Int, Int>" else "Int"
  let mut declarations := (Array.range count).map (fun index =>
            let body := if index == 0 then if returnsFunction then "g" else "g(41)" else s!"forward{index - 1}(g)"
            s!"fn forward{index}(g: Fn<Int, Int>) -> {resultType} \{ {body} }")
  if reversed then
    declarations := declarations.reverse
  declarations := declarations.push "fn add1(x: Int) -> Int { x + 1 }"
  let invoke := if returnsFunction then "(41)" else ""
  declarations := declarations.push s!"fn main() -> Int \{ forward{count - 1}(add1){invoke} }"
  return declarations.joined "\n"

@[test] def forwarded_signature_probes_do_not_exhaust_the_specialization_limit : IO Unit := do
  for returnsFunction in #[false, true] do
    for reversed in #[false, true] do
      let source := forwardingChain 90 returnsFunction reversed
      success (← check source)
      native source #[] (exits 42)
    success (← check (forwardingChain 180 returnsFunction false))

@[test] def forwarded_factory_results_preserve_concrete_identity_across_wrappers : IO Unit := do
  let mut definitions :=
      #[
        "fn add1(x: Int) -> Int { x + 1 }",
        "fn factory(u: Unit) -> Fn<Int, Int> { add1 }",
        "fn pick(a: Fn<Int, Int>, b: Fn<Int, Int>) -> Fn<Int, Int> { if true { a } else { b } }"]
  for index in [0:90] do
    let body := if index == 0 then "g(())" else s!"forward{index - 1}(g)"
    definitions :=
        definitions.push
            s!"fn forward{index}(g: Fn<Unit, Fn<Int, Int>>) -> Fn<Int, Int> \{ {body} }"
  definitions :=
      definitions.push
          "fn main() -> Int { let direct = factory(()); let via = forward89(factory); let repeated = forward89(factory); pick(pick(direct, via), repeated)(41) }"
  let source := definitions.joined "\n"
  success (← check source)
  native source #[] (exits 42)

@[test] def indexed_packages_use_the_same_probe_reuse_checker : IO Unit := do
  let scratch ← Scratch.empty "functions"
  discard <| scratch.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='probe_reuse'\nversion='0.1.0'\nroot='src/main.vast'\n"
  discard <| scratch.write "src/main.vast"
      s!"indexed marker ProbeMarker;\n{forwardingChain 90 true false}"
  expect! (← scratch.checkBuildAndRun "Vastitas.toml") == exits 42

@[test] def probe_reuse_preserves_aliases_returned_inputs_and_concrete_target_choices : IO Unit := do
  let definitions := "
fn add1(x: Int) -> Int { x + 1 }
fn add2(x: Int) -> Int { x + 2 }
fn first(a: Fn<Int, Int>, b: Fn<Int, Int>) -> Fn<Int, Int> { a }
fn pick(flag: Bool, a: Fn<Int, Int>, b: Fn<Int, Int>) -> Fn<Int, Int> { if flag { a } else { b } }
fn keep(a: Fn<Int, Int>) -> Fn<Int, Int> { first(a, a) }
fn relay(a: Fn<Int, Int>, b: Fn<Int, Int>) -> Fn<Int, Int> {
    let returned = first(a, b);
    let again = first(a, b);
    pick(false, returned, again)
}"
  native
      s!"{definitions}\nfn main() -> Int \{ let selected = relay(add1, add2); pick(false, keep(add1), selected)(41) }"
      #[] (exits 42)
  for args in #["add1, add2", "keep(add1), keep(add2)"] do
    discard <| reject s!"{definitions}\nfn main() -> Int \{ pick(true, {args})(41) }"
        "E_STATIC_CALL"
  discard <| reject
      s!"{forwardingChain 90 false
          false}\nfn unused(a: Fn<Int, Int>) -> Int \{ let checked = forward89(a); a(false) }"
      "E_TYPE"
  let forged ← Place.of (← request
      s!"{definitions}\nfn main() -> Int \{ pick(true, add1, add1)(41) }")
  let main ← (functions forged).last
  main["body"]["result"]["callee"]["args"][2]["name"].set (json% "add2")
  assertRejected (← forged.get) "E_STATIC_CALL"

@[test] def lambdas_cannot_shadow_enclosing_parameters_lets_or_unpacked_objects : IO Unit := do
  for source in #[
    "fn main() -> Int { let x = 41; let f = fn(x: Int) -> Int { x + 1 }; f(x) }",
    "fn outer(x: Int) -> Int { let f = fn() -> Int { let x = 1; x }; f() }",
    "fn main() -> Int { let X = Affine(RationalBase, 1); let f = fn() -> Int { let p = { let Y = Affine(RationalBase, 1); pack { scheme: Y, point: origin(Y) } }; unpack p as { scheme: X, point: point }; 0 }; f() }"] do
    discard <| reject source "E_SHADOW"
  let forged ← Place.of (← request
      "fn main() -> Int { let x = 41; let f = fn(y: Int) -> Int { y + 1 }; f(x) }")
  (functions forged)[0]["body"]["statements"][1]["value"]["params"][0]["name"].set (json% "x")
  (functions forged)[0]["body"]["statements"][1]["value"]["body"]["result"]["left"]["name"].set
      (json% "x")
  assertRejected (← forged.get) "E_SHADOW"
  native
      "fn main() -> Int { let f = fn(x: Int) -> Int { x + 1 }; let g = fn(x: Int) -> Int { x + 1 }; f(g(40)) }"
      #[] (exits 42)

@[test] def native_function_values_pass_return_and_invoke : IO Unit := do
  native (← read "examples/book/functions/functions.vast") #[]
      (shows #["invoke(keep(increment), 41) = 42"])
  native "fn inc(x: Int) -> Int { x + 1 }
fn keep(callback: Fn<Int, Int>) -> Fn<Int, Int> { callback }
fn choose(flag: Bool, a: Fn<Int, Int>, b: Fn<Int, Int>) -> Fn<Int, Int> { if flag { a } else { b } }
fn factory(unused: Int) -> Fn<Int, Int> { let checked = unused + 2; fn(x: Int) -> Int { x + 1 } }
fn main() -> Int { let first = keep(inc); let selected = choose(false, first, inc); selected(factory(8)(40)) }" #[] (exits 42)

@[test] def native_function_arity_and_nested_fn_types : IO Unit := do
  native "fn main() -> Int {
 let truth = fn(x: Bool) -> Bool { !x };
 let natural = fn(n: Nat) -> Nat { n - 1 };
 let ignore = fn(u: Unit) -> Unit { u };
 let done = ignore(());
 if truth(false) { int(natural(43)) } else { 0 }
}"
      #[] (exits 42)
  native "fn binary(callback: Fn<(Int, Int), Int>, x: Int, y: Int) -> Int { callback(x, y) }
fn nullary(callback: Fn<(), Int>) -> Int { callback() }
fn unitary(callback: Fn<Unit, Int>) -> Int { callback(()) }
fn main() -> Int {
 let transform: Fn<Fn<Int, Int>, Fn<Int, Int>> = fn(callback: Fn<Int, Int>) -> Fn<Int, Int> { callback };
 let plus: Fn<(Int, Int), Int> = fn(x: Int, y: Int) -> Int { x + y };
 let zero: Fn<(), Int> = fn() -> Int { 20 };
 let one: Fn<Unit, Int> = fn(ignored: Unit) -> Int { 21 };
 let inc = fn(x: Int) -> Int { x + 1 };
 transform(inc)(binary(plus, nullary(zero), unitary(one)))
}"
      #[] (exits 42)

@[test] def native_nested_independent_lambdas_and_geometry_inside_bodies : IO Unit := do
  native "fn main() -> Int {
 let factory = fn(ignored: Int) -> Fn<Nat, Int> {
   fn(n: Nat) -> Int { let X = Affine(RationalBase, n); let p = origin(X); let q = apply(id(X), p); int(dim(X)) }
 };
 factory(0)(42)
}"
      #[] (exits 42)

@[test] def function_lowering_preserves_existing_dependent_geometry : IO Unit := do
  let source :=
      ((← read "examples/book/geometry/pointed.vast").replace "fn main() -> Int {"
              "fn main() -> Int { let scalar = fn(x: Int) -> Int { x };").replace "{ 0 } else"
          "{ scalar(0) } else"
  expect! source.contains "{ scalar(0) } else", source
  native source #[] (exits 0)
  discard <| reject "fn main() -> Int {
 let callback = fn(x: Int) -> Int { x };
 let X = Affine(RationalBase, 1); let Y = Affine(RationalBase, 1);
 let p = origin(X); let q = apply(id(Y), p); callback(0)
}"
      "E_ENDPOINT"

@[test] def named_functions_can_be_values_without_fn_annotations : IO Unit := do
  native "fn main() -> Int { let unused = fn() -> Int { main() }; 42 }" #[] (exits 42)
  native "fn inc(x: Int) -> Int { x + 1 } fn main() -> Int { let alias = inc; alias(41) }" #[]
      (exits 42)
  native "fn inc(x: Int) -> Int { x + 1 } fn main() -> Int { (if true { inc } else { inc })(41) }"
      #[] (exits 42)

@[test] def invocation_after_else_if_applies_to_the_entire_chain : IO Unit := do
  let source := "fn inc(x: Int) -> Int { x + 1 }
fn factory() -> Fn<Int, Int> { inc }
fn main() -> Int {
 let first = if true { inc } else if false { inc } else { inc }(41);
 let middle = if false { inc } else if true { inc } else { inc }(41);
 let last = if false { inc } else if false { inc } else if false { inc } else { inc }(41);
 let chained = if true { factory } else if false { factory } else { factory }()(41);
 first + middle + last + chained
}"
  success (← check source)
  native source #[] (exits 168)

@[test] def functions_and_dispatch_call_each_other_and_keep_library_locations : IO Unit := do
  native "fn offset(x) domain((Int));
fn offset(x: Int) -> Int { run(fn(y: Int) -> Int { y + 1 }, x) }
fn run(callback: Fn<Int, Int>, x: Int) -> Int { callback(x) }
fn main() -> Int { let wrapped = fn(x: Int) -> Int { offset(x) }; run(wrapped, 41) }" #[] (exits 42)
  let scratch ← Scratch.empty "functions"
  let library := scratch.path / "functions.vast"
  write library "fn run(callback: Fn<Int, Int>, x: Int) -> Int { callback(x) }"
  let helper := scratch.path / "increment.vast"
  write helper "fn increment(x: Int) -> Int { x + 1 }"
  native "fn main() -> Int { run(increment, 41) }" #[library, helper] (exits 42)

@[test] def inferred_family_alias_selects_by_arguments_and_can_pass_or_return_at_one_key : IO Unit := do
  let source := "fn rank(x: Bool) -> Int { if x { 10 } else { 0 } }
fn rank(x: Int) -> Int { x + 1 }
fn run(f: Fn<Int, Int>) -> Int { f(19) }
fn ranked() -> Fn<Bool, Int> { rank }
fn main() -> Int {
    let f = rank;
    let second = f;
    second(true) + f(1) + run(second) + ranked()(true)
}"
  success (← check source)
  native source #[] (exits 42)
  discard <| reject (source.replace "ranked() -> Fn<Bool, Int>" "ranked() -> Fn<Bool, Bool>")
      "E_TYPE"
  discard <| reject (source.replace "second(true)" "second(())") "E_DISPATCH_DOMAIN"

@[test] def captures_including_function_values_are_rejected : IO Unit := do
  for source in #[
    "fn main() -> Int { let x = 1; let f = fn(y: Int) -> Int { x + y }; f(41) }",
    "fn outer(callback: Fn<Int, Int>) -> Fn<Int, Int> { fn(x: Int) -> Int { callback(x) } }",
    "fn main() -> Int { let x = 1; let f = fn() -> Fn<(), Int> { fn() -> Int { x } }; 0 }",
    "fn main() -> Int { let X = Affine(RationalBase, 1); let f = fn() -> Int { let Y = Affine(RationalBase, 1); let p: Point<X, Base(RationalBase)> = origin(Y); 0 }; 0 }"] do
    discard <| reject source "E_CAPTURE"

@[test] def invalid_function_contracts_and_unresolved_targets_are_rejected : IO Unit := do
  for (source, code) in #[
    ("fn main() -> Int { let f: fn(Int) -> Int = fn(x: Int) -> Int { x }; 0 }", "E_PARSE"),
    ("fn Fn() -> Int { 0 }", "E_RESERVED"),
    ("fn main() -> Int { let trigger = fn() -> Int { 0 }; let value = 1; value() }", "E_TYPE"),
    ("fn g(x) domain((Int)); fn g(x: Int) -> Int { x } fn main() -> Int { let callback: Fn<Int, Bool> = g; 0 }",
     "E_TYPE"),
    ("fn main() -> Int { let callback = fn(x: Int) -> Int { missing }; 0 }", "E_NAME"),
    ("fn main() -> Int { let f = fn(x: Int) -> Int { x }; f(true) }", "E_TYPE"),
    ("fn main() -> Int { let f = fn() -> Int { 1 }; f(()) }", "E_ARITY"),
    ("fn main() -> Int { let f: Fn<(), Int> = fn(u: Unit) -> Int { 0 }; 0 }", "E_TYPE"),
    ("fn unused(callback: Fn<Int, Int>) -> Int { true }", "E_TYPE"),
    ("fn unused(callback: Fn<Int, Int>) -> Int { callback(true) }", "E_TYPE"),
    ("fn unused(callback: Fn<Int, Int>) -> Fn<Int, Int> { if true { fn(x: Int) -> Int { x } } else { fn(y: Int) -> Int { y + 1 } } }",
     "E_STATIC_CALL"),
    ("fn unused(callback: Fn<Fn<Int, Int>, Int>) -> Int { callback(if 1 { fn(x: Int) -> Int { x } } else { fn(y: Int) -> Int { y } }) }",
     "E_TYPE"),
    ("fn main() -> Int { let unused = fn(x: Int) -> Int { true }; 0 }", "E_TYPE"),
    ("fn main() -> Int { let unused = fn(X: Scheme) -> Int { 0 }; 0 }", "E_TYPE"),
    ("fn main() -> Int { let f = if true { fn(x: Int) -> Int { x } } else { fn(y: Int) -> Int { y } }; f(42) }",
     "E_STATIC_CALL"),
    ("fn identity(x: Int) -> Int { x } fn main() -> Int { let f: Fn<Bool, Int> = identity; 0 }",
     "E_TYPE"),
    ("fn main(callback: Fn<Int, Int>) -> Int { 0 }", "E_MAIN"),
    ("fn main() -> Int { let f = fn(x: Int) -> Int { x }; let f = 0; f }", "E_DUPLICATE")] do
    discard <| reject source code

@[test] def recursion_through_function_values_is_rejected : IO Unit := do
  discard <| reject "fn repeat(x: Int) -> Int { let callback = repeat; callback(x) }" "E_RECURSION"
  discard <| reject "fn run(callback: Fn<Int, Int>, x: Int) -> Int { callback(x) }
fn repeat(x: Int) -> Int { run(repeat, x) }" "E_RECURSION"

@[test] def lambda_cycle_diagnostics_use_source_locations_in_flat_and_package_modes : IO Unit := do
  let source :=
      "fn inc(x: Int) -> Int { x + 1 }\nfn f(h: Fn<Int, Int>) -> Int { let g = fn() -> Int { f(inc) }; g() }\nfn main() -> Int { 0 }"
  let scratch ← Scratch.empty "functions"
  let input ← scratch.write FILE source
  let manifest := scratch.path / "Vastitas.toml"
  write manifest
      "[package]\nedition = \"2026\"\nname='cycle'\nversion='0.1.0'\nroot='function input.vast'\n"
  for package in #[false, true] do
    let mut command ← cli
    command := command.arg "check"
    if package then
      command := command.arg "--manifest-path" |>.arg manifest
    else
      command := command.arg input
    let output ← command.output
    let message ← utf8 output.stderr
    expect! !output.success
    assertFirstCode message "E_RECURSION"
    expect! message.contains "lambda at 2:40", message
    expect! message.contains ":2:40: note: lambda defined here", message
    expect! !message.contains "__vastitas_", message

@[test] def functions_do_not_hide_invalid_applicable_methods : IO Unit := do
  discard <| reject "fn fallback(x) domain();
fn fallback(x: Any) -> Int { let callback = fn(y: Int) -> Int { y }; x + callback(1) }
fn main() -> Int { 0 }" "E_TYPE"

@[test] def forged_function_ir_cannot_capture_or_trust_span_identity : IO Unit := do
  let raw ← Place.of (← request
      "fn main() -> Int { let secret = 42; let f = fn(x: Int) -> Int { x }; f(0) }")
  (functions raw)[0]["body"]["statements"][1]["value"]["body"]["result"]["name"].set
      (json% "secret")
  assertRejected (← raw.get) "E_CAPTURE"
  let raw ← Place.of (← request
      "fn main() -> Int { let X = Affine(RationalBase, 1); let f = fn() -> Int { let Y = Affine(RationalBase, 1); let p: Point<Y, Base(RationalBase)> = origin(Y); 0 }; 0 }")
  (functions
          raw)[0]["body"]["statements"][1]["value"]["body"]["statements"][1]["annotation"]["target"]["name"].set
      (json% "X")
  assertRejected (← raw.get) "E_CAPTURE"
  let raw ← Place.of (← request "fn main() -> Int { let f = fn(x: Int) -> Int { x }; 0 }")
  (functions raw)[0]["body"]["statements"][0]["value"]["body"]["result"]["name"].set
      (json% "missing")
  assertRejected (← raw.get) "E_NAME"
  let raw ← Place.of (← request
      "fn use_it(callback: Fn<Int, Int>) -> Int { callback(1) } fn main() -> Int { 0 }")
  (functions raw)[0]["params"][0]["ty"]["params"][0].set (json% {"kind": "named", "name": "Bool"})
  assertRejected (← raw.get) "E_TYPE"
  let raw ← Place.of (← request "fn main() -> Int { let f = fn(x: Int) -> Int { x }; 0 }")
  (functions raw)[0]["body"]["statements"][0]["value"]["params"][0]["name"].set (json% "Fn")
  (functions raw)[0]["body"]["statements"][0]["value"]["body"]["result"]["name"].set (json% "Fn")
  assertRejected (← raw.get) "E_RESERVED"
  let raw ← Place.of (← request
      "fn main() -> Int { let f = if true { fn(x: Int) -> Int { x } } else { fn(y: Int) -> Int { y + 1 } }; f(0) }")
  let first ← (functions
      raw)[0]["body"]["statements"][0]["value"]["then_branch"]["result"]["span"].get
  (functions raw)[0]["body"]["statements"][0]["value"]["else_branch"]["result"]["span"].set first
  assertRejected (← raw.get) "E_STATIC_CALL"
  let raw ← Place.of (← request "fn main() -> Int { 0 }")
  (functions raw)[0]["body"]["result"]["kind"].set (json% "reference")
  assertRejected (← raw.get) "E_PROTOCOL"

@[test] def specialization_limit_checks_unused_functions_before_reachability : IO Unit := do
  let mut source := "fn main() -> Int { 42 }\n"
  for index in [0:2048] do
    source := source ++ s!"fn factory{index}() -> Fn<(), Int> \{ fn() -> Int \{ 1 } }\n"
  expect! (← kernel (← request source))["ok"] == true
  source := source ++ "fn overflow() -> Fn<(), Int> { fn() -> Int { 0 } }"
  assertRejected (← request source) "E_LIMIT"

@[test] def function_type_depth_is_bounded_on_both_sides : IO Unit := do
  -- Depth includes the scalar leaf; the function declaration's synthetic
  -- wrapper is not part of the declared type syntax budget.
  for depth in #[63, 64] do
    let ty := s!"{"Fn<Int, ".times (depth - 1)}Int{">".times (depth - 1)}"
    let source := s!"fn unused(callback: {ty}) -> {ty} \{ callback } fn main() -> Int \{ 0 }"
    let response ← kernel (← request source)
    expect! response["ok"] == true, s!"depth={depth}: {response.compress}"
  let ty := s!"{"Fn<Int, ".times 64}Int{">".times 64}"
  discard <| reject s!"fn invalid(f: {ty}) -> Int \{ 0 }" "E_LIMIT"
  let ty := s!"{"Fn<Int, ".times 70}Int{">".times 70}"
  discard <| reject s!"fn invalid(f: {ty}) -> Int \{ 0 }" "E_LIMIT"
  let raw ← Place.of (← request "fn main() -> Int { let f = fn(x: Int) -> Int { x }; 0 }")
  let ty ← Place.of (json% {"kind": "named", "name": "Int"})
  for _ in [0:70] do
    ty.set (json% {"kind": "function", "params": [], "return_type": $((← ty.get))})
  (functions raw)[0]["body"]["statements"][0]["value"]["return_type"].set (← ty.get)
  assertRejected (← raw.get) "E_PROTOCOL"

@[test] def lowered_type_reuse_preserves_contextual_literals_and_nominal_endpoints : IO Unit := do
  let declarations := "fn keep(x) domain((Nat), (Int));
fn keep(x: Nat) -> Nat { x }
fn keep(x: Int) -> Int { x }
fn point(X: Scheme) -> Point<X, Base(RationalBase)> { origin(X) }
fn natural(n: Nat) -> Nat { let zero: Nat = { let z: Nat = 0 + 0; z }; if true { 0 } else { keep(n) + zero } }
"
  let mut nested := "42"
  for _ in [0:35] do
    nested := s!"keep({nested})"
  for lambda in #["", "fn unused() -> Int { let f = fn(x: Int) -> Int { keep(x) }; f(0) }"] do
    let source := s!"{declarations}{lambda}
fn main() -> Int \{
 let X = Affine(RationalBase, 1);
 let Y = Affine(RationalBase, 1);
 let p: Point<X, Base(RationalBase)> = \{ let alias = X; point(alias) };
 let q: Point<X, Base(RationalBase)> = apply(id(X), p);
 {nested} + int(natural(1))
}"
    native source #[] (exits 42)
    discard <| reject (source.replace "let q: Point<X" "let q: Point<Y") "E_TYPE"
    discard <| reject (source.replace nested "int(keep(0))") "E_TYPE"

end Vastitas.Test.Functions
