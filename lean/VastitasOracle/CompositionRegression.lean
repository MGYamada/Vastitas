import VastitasOracle.Composition
import VastitasOracle.CompositionStraight
import VastitasKernel.MidIR.Lower
import VastitasKernel.IndexedTypeAudit
import VastitasKernel.RegressionSupport

set_option autoImplicit false

namespace VastitasOracle.Composition.Regression
open VastitasKernel VastitasKernel.Indexed VastitasKernel.Indexed.Core
open VastitasKernel.Indexed.Core.Semantics

private def owner (n : String) : DeclId := ⟨⟨⟨"/compose", "compose", "1"⟩, []⟩, n⟩
private def int : Result := ⟨.pure .int, none⟩
private def nat : Result := ⟨.pure .nat, none⟩

/-- `inc(x) = x + 1` over Int, or over Nat when `natural` holds. -/
private def inc (natural : Bool) : Core.Function :=
  let r := if natural then nat else int
  { id := 0, definition := owner "inc", parameters := [⟨1, r⟩],
    returnType := .pure (if natural then .nat else .int),
    body := .binary .add (.variable 1 r) (if natural then .natural 1 else .integer 1) r }

/-- `dbl(x) = x * 2` over Int. -/
private def dbl : Core.Function :=
  { id := 1, definition := owner "dbl", parameters := [⟨1, int⟩], returnType := .pure .int,
    body := .binary .mul (.variable 1 int) (.integer 2) int }

/-- `seven() = 7`. -/
private def seven : Core.Function :=
  { id := 2, definition := owner "seven", parameters := [], returnType := .pure .int, body := .integer 7 }

/-- `main() = inc(dbl(5))`. -/
private def mainFn : Core.Function :=
  { id := 3, definition := owner "main", parameters := [], returnType := .pure .int,
    body := .call 0 [.call 1 [.integer 5] [] int] [] int }

/-- The optimization module of `inc`, `dbl`, `seven` and `main`. -/
private def program : Option (MidIR.Module .optimization) := do
  let .ok checked := Typing.checkModule ⟨⟨[], [], []⟩, [inc false, dbl, seven, mainFn], some 3⟩ true | none
  let [f0, f1, f2, f3] := checked.module.functions | none
  let g0 ← MidIR.lowerFunction [] ⟨0, []⟩ f0
  let g1 ← MidIR.lowerFunction [] ⟨1, []⟩ f1
  let g2 ← MidIR.lowerFunction [] ⟨2, []⟩ f2
  let g3 ← MidIR.lowerFunction [] ⟨3, []⟩ f3 #[g0.target, g1.target, g2.target]
  return ⟨.null, [], #[g0, g1, g2, g3], some 3, [], []⟩

/-- `inc` over Nat, checked and lowered on its own. -/
private def natInc : Option (MidIR.Function .optimization) := do
  let .ok checked := Typing.checkModule ⟨⟨[], [], []⟩, [inc true], none⟩ false | none
  let [f] := checked.module.functions | none
  MidIR.lowerFunction [] ⟨0, []⟩ f

#eval VastitasKernel.RegressionSupport.check "composition regression"
    ("a module and its phase translation compose; another entry, swapped callees and a callee " ++
      "with another ABI pass each function check but fail the link") (Id.run do
  let some x := program | return false
  let some y := x.execute | return false
  let units := [(), (), (), ()]
  let local' (f : MidIR.Function .optimization) (g : MidIR.Function .execution) := optToExec.check [] f [] g ()
  unless validate optToExec x y units do return false
  -- Every call composes, not only the entry: main returns inc(dbl(5)) = 11 and inc(41) = 42.
  let some g0 := y.functions[0]? | return false
  let some f0 := x.functions[0]? | return false
  unless (StageValidation.mid .execution).run y 4 == some (.integer 11) do return false
  unless VastitasOracle.MidIR.invoke y 4 g0.target [.integer 41] == some (.integer 42) &&
      VastitasOracle.MidIR.invoke x 4 f0.target [.integer 41] == some (.integer 42) do
    return false
  -- Another entry: each function passes, the link fails, and the entry returns 7.
  let other := { y with entry := some 2 }
  if linked x other || validate optToExec x other units then return false
  unless (StageValidation.mid .execution).run other 4 == some (.integer 7) do return false
  -- Swapped callees of one ABI: each moved function is the translation of its source, but the
  -- identities at its index differ, the link fails and the call to `inc` fails.
  let some g1 := y.functions[1]? | return false
  let some f1 := x.functions[1]? | return false
  let swapped := { y with functions := (y.functions.set! 0 g1).set! 1 g0 }
  unless local' f0 g0 && local' f1 g1 do return false
  if linked x swapped || validate optToExec x swapped units then return false
  unless (StageValidation.mid .execution).run swapped 4 == none do return false
  -- A callee with another ABI: `inc` over Nat passes against its own source, the caller passes
  -- against its own, the link fails and the caller's Int call reaches no callee.
  let some n := natInc | return false
  let some ne := n.execute [] | return false
  unless local' n ne && n.target != f0.target do return false
  let changed := { y with functions := y.functions.set! 0 ne }
  let some g3 := y.functions[3]? | return false
  let some f3 := x.functions[3]? | return false
  unless local' f3 g3 do return false
  if linked x changed || validate optToExec x changed units then return false
  return (StageValidation.mid .execution).run changed 4 == none)

private def header : LLVM.TargetHeader :=
  ⟨⟨"x86_64-unknown-linux-gnu".toUTF8.data.toList, by decide⟩, ⟨"e-p:64:64".toUTF8.data.toList, by decide⟩⟩

#eval VastitasKernel.RegressionSupport.check "model composition regression"
    ("the model of the module answers each call with the linked value; swapped model callees, a model " ++
      "callee over Nat and a MidIR callee with another ABI fail their link checks") (Id.run do
  let some x := program | return false
  let some y := x.execute | return false
  let some c := LLVM.ExactFlow.translate y header #[] | return false
  let some g0 := y.functions[0]? | return false
  -- The entry returns inc(dbl(5)) = 11, and the model's inc(41) is the linked call's 42.
  unless c.entryValue == some 11 do return false
  unless FlowRefinement.invoke c 4 0 [.integer 41] == some (.integer 42) && VastitasOracle.MidIR.invoke y 4 g0.target [.integer 41] == some (.integer 42) do
    return false
  -- Swapped model callees of one kind: the model still type-checks, but it is not the translation
  -- of the execution module, and its entry returns dbl(inc(5)) = 12.
  let some m0 := c.functions[0]? | return false
  let some m1 := c.functions[1]? | return false
  let swapped := { c with functions := (c.functions.set! 0 m1).set! 1 m0 }
  unless swapped.valid && swapped.entryValue == some 12 do return false
  if LLVM.ExactFlow.translate y header #[] == some swapped then return false
  -- A model callee over Nat that the caller passes an Int fails the model's own check.
  let natInput := { m0 with blocks := m0.blocks.modify 0 fun b => { b with params := [.nat] } }
  let natCallee := { c with functions := c.functions.set! 0 natInput }
  if natCallee.valid then return false
  -- A MidIR callee with another ABI fails the link check of the translation.
  let some n := natInc | return false
  let some ne := n.execute [] | return false
  let changed := { y with functions := y.functions.set! 0 ne }
  if changed.linked then return false
  return (LLVM.ExactFlow.translate changed header #[]).isNone)

#eval VastitasKernel.RegressionSupport.check "ownership regression"
    ("each function of the published program lends its arguments and owns each call result; a callee " ++
      "that releases its parameter, a caller that keeps its call results, or both, fail the parser") (Id.run do
  let some x := program | return false
  let some y := x.execute | return false
  let some c := LLVM.ExactFlow.translate y header #[] | return false
  unless LLVM.ExactFlow.parse c.print == some c do return false
  -- `inc` borrows its parameter. It owns its literal, which it releases, and the sum, which it
  -- returns. `main` owns the literal 5, the result of dbl(5) that it lends to `inc`, and the
  -- result of `inc`.
  let slots (f : LLVM.ExactFlow.Func) : Option (List Nat × List Nat × List Nat) := do
    let b ← f.blocks[0]?
    let kinds ← b.slotKinds c.signatures
    let .ret result := b.exit | none
    return (LLVM.ExactFlow.ownedSlots 0 b.params.length kinds,
      LLVM.ExactFlow.exitSlots 0 b.params.length kinds [result])
  let some m0 := c.functions[0]? | return false
  let some m3 := c.functions[3]? | return false
  unless slots m0 == some ([2, 1], [], [1]) && slots m3 == some ([2, 1, 0], [], [1, 0]) do return false
  let some text := String.fromUTF8? ⟨c.print.toArray⟩ | return false
  let release (i : Nat) := s!"  call void @vastitas_release_v1(ptr %b0v{i})\n"
  let returned := "  ret ptr %b0v2\n}\n; flow -> Int\n@c1_0_1"
  let lent := release 1 ++ release 0
  unless (text.splitOn returned).length == 2 && (text.splitOn lent).length == 2 do return false
  -- A callee that consumes its argument, a caller that hands its argument over, and both together:
  -- the model's values do not depend on releases, and only the canonical convention parses.
  let consumes (t : String) := t.replace returned (release 0 ++ returned)
  let handsOver (t : String) := t.replace lent (release 0)
  return [consumes text, handsOver text, consumes (handsOver text)].all fun t =>
    t != text && (LLVM.ExactFlow.parse t.toUTF8.data.toList).isNone)

-- One loop block over two Ints and a sum: it passes the first on twice, and the sum.
#guard LLVM.ExactFlow.exitSlots 1 2 #[.int, .int, .int, .bool] [0, 0, 2] == ([0], [1])
-- A borrowed parameter of the entry needs a reference of its own.
#guard LLVM.ExactFlow.exitSlots 0 1 #[.int, .bool] [0, 1] == ([0], [])

/-- `main() = dbl(inc(5))`: the same callees in the other order. -/
private def swappedMain : Core.Function :=
  { mainFn with body := .call 1 [.call 0 [.integer 5] [] int] [] int }

/-- The checked Core module of `inc`, `dbl`, `seven` and a main. -/
private def coreModule (main : Core.Function) : Option Core.Module := do
  let .ok checked := Typing.checkModule ⟨⟨[], [], []⟩, [inc false, dbl, seven, main], some 3⟩ true | none
  return checked.module

#eval VastitasKernel.RegressionSupport.check "Core composition regression"
    ("each optimization function passes the straight-line validator across calls and answers with its " ++
      "Core call; swapped callees of one ABI and an argument from another slot fail the program check") (Id.run do
  let some x := program | return false
  let some m := coreModule mainFn | return false
  let originals := #[0, 1, 2, 3]
  let validated (m : Core.Module) (opt : MidIR.Module .optimization) : Bool :=
    (MidIR.StraightLine.Levels.compute m.functions.toArray none originals opt).isSome
  unless validated m x do return false
  -- A function has a level above those of its callees, so the theorem on straight functions covers each.
  unless MidIR.StraightLine.levels m.functions.toArray none originals == #[1, 1, 1, 2] do return false
  -- The Core calls and the optimization calls agree: main returns inc(dbl(5)) = 11 and inc(41) = 42.
  let some f0 := x.functions[0]? | return false
  let some f3 := x.functions[3]? | return false
  unless eval m 20 (fun _ => none) (.call 3 [] [] int) == some (.integer 11) &&
      eval m 20 (fun _ => none) (.call 0 [.integer 41] [] int) == some (.integer 42) &&
      VastitasOracle.MidIR.invoke x 4 f3.target [] == some (.integer 11) &&
      VastitasOracle.MidIR.invoke x 4 f0.target [.integer 41] == some (.integer 42) do
    return false
  -- A validator without call targets rejects main.
  let some mc := m.functions[3]? | return false
  if MidIR.StraightLine.validateWith (fun _ => none) mc f3 (MidIR.StraightLine.witnessWith (fun _ => none) mc f3) then
    return false
  -- Swapped callees of one ABI: the lowered main of dbl(inc(5)) is a valid function, the module
  -- passes the Opt-to-Exec composition, and it returns 12, but it fails the program check.
  let some ms := coreModule swappedMain | return false
  let some fs := ms.functions[3]? | return false
  let some g0 := x.functions[0]? | return false
  let some g1 := x.functions[1]? | return false
  let some g2 := x.functions[2]? | return false
  let some s3 := MidIR.lowerFunction [] ⟨3, []⟩ fs #[g0.target, g1.target, g2.target] | return false
  let swapped := { x with functions := x.functions.set! 3 s3 }
  let some y := swapped.execute | return false
  unless validate optToExec swapped y [(), (), (), ()] do return false
  unless VastitasOracle.MidIR.invoke swapped 4 s3.target [] == some (.integer 12) do return false
  if validated m swapped then return false
  -- An argument from another slot: the call of inc reads the literal 5 instead of dbl(5), so main
  -- returns inc(5) = 6, and the program check fails.
  let reread := { f3 with blocks := f3.blocks.modify 0 fun b =>
    { b with ops := b.ops.modify 2 fun op => { op with args := [⟨0, 0⟩] } } }
  let other := { x with functions := x.functions.set! 3 reread }
  unless VastitasOracle.MidIR.invoke other 4 reread.target [] == some (.integer 6) do return false
  return !validated m other)

end VastitasOracle.Composition.Regression
