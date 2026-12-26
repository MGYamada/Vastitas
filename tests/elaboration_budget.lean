import tests.common

/-! Aggregate work is rejected by the common kernel before expensive body copies. -/
namespace Vastitas.Test.ElaborationBudget

open Lean (Json toJson)
open System (FilePath)

def body (lets : Nat) : String := Id.run do
  let mut source := ""
  for i in [0:lets] do
    source := source ++ s!"let value{i}: Int = 0 + 1;\n"
  source := source ++ '0'.toString
  return source

def method (name : String) (lets : Nat) : String :=
  s!"fn {name}(a: Any, b: Any, c: Any, d: Any, e: Any, f: Any) -> Int \{ {body lets} }"

def family (name : String) (lets : Nat) : String :=
  s!"fn {name}(a, b, c, d, e, f) domain((Int, Int, Int, Int, Int, Int));\n{method name lets}\n"

def assertBudget (response : Json) : IO Unit := do
  assertWireRejected response "E_LIMIT"
  expect! (← response["diagnostics"][0]["message"].text).contains "program-wide elaboration",
    s!"{response.compress}"
  expect! (response.get? "lean_source").isNone, s!"{response.compress}"

@[test] def expanded_body_work_is_bounded_for_check_emit_and_native_build : IO Unit := do
  let source := family "wide" 300 ++ "fn main() -> Int { 0 }"
  let raw ← request source "large-dispatch.vast"
  for mode in #["check", "check-entry"] do
    assertBudget (← kernel raw mode)
  let scratch ← Scratch.empty "elaboration budget"
  let input ← scratch.write "large.vast" source
  let output ← scratch.write "program" "previous artifact"
  for mode in #["check", "build"] do
    let mut command ← cli
    command := command.arg mode |>.arg input
    if mode == "build" then
      command := command.arg "-o" |>.arg output
    let result ← command.output
    expect! !result.success
    let message := result.err
    assertFirstCode message "E_LIMIT"
    expect! message.contains "program-wide elaboration", message
  expect! (← read output) == "previous artifact"

@[test] def separate_families_cannot_reset_the_aggregate_budget : IO Unit := do
  -- Each family is below the limit; all three together exceed it. The unused
  -- broad method still covers every key, not just the single declared domain.
  let source :=
      String.join ((Array.range 3).map (fun i => family s!"wide{i}" 25)).toList ++
          "fn main() -> Int { 0 }"
  assertBudget (← kernel (← request source "many-families.vast") "check")
  let small := family "wide" 3 ++ "fn main() -> Int { wide(1, 2, 3, 4, 5, 6) }"
  success (← check small "small-dispatch.vast")

@[test] def unapplied_and_applied_bodies_share_the_preparation_budget : IO Unit := do
  for (ordinaryLets, unusedLets) in #[(0, 300), (25, 50)] do
    let scratch ← Scratch.empty "unapplied work"
    let manifest ← scratch.write "Vastitas.toml"
        "[package]\nedition = \"2026\"\nname='budget'\nversion='0.1.0'\nroot='main.vast'\n"
    discard <| scratch.write "main.vast"
        (family
                "wide" ordinaryLets ++
            s!"pub contribution unused : wide \{ {method "wide"
                unusedLets} }\nfn main() -> Int \{ 0 }")
    let result ← (← cli).args #["check", "--manifest-path"] |>.arg manifest |>.output
    let message := result.err
    expect! !result.success, s!"accepted {ordinaryLets}/{unusedLets}"
    assertFirstCode message "E_LIMIT"
    expect! message.contains "program-wide elaboration", message

@[test] def concrete_fn_specializations_charge_actual_body_work : IO Unit := do
  -- Source preflight is small and the instance count is below 4096. Distinct
  -- callbacks require enough copies of the same body to exhaust actual work.
  let mut source := ""
  for i in [0:1100] do
    source := source ++ s!"fn callback{i}(x: Int) -> Int \{ x }\n"
  source := source ++ s!"fn heavy(callback: Fn<Int, Int>) -> Int \{ {body 256} }\n"
  source := source ++ "fn main() -> Int {\n"
  for i in [0:1100] do
    source := source ++ s!"let result{i} = heavy(callback{i});\n"
  source := source ++ "0 }"
  assertBudget (← kernel (← request source "specialized-work.vast") "check")

end Vastitas.Test.ElaborationBudget
