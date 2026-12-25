import VastitasOracle.StageValidation
import VastitasOracle.StageValidationStorage
import VastitasOracle.StageValidationFunction
import VastitasKernel.MidIR.Lower
import VastitasKernel.MidIR.StraightLine
import VastitasKernel.IndexedTypeAudit
import VastitasKernel.RegressionSupport

set_option autoImplicit false

namespace VastitasOracle.StageValidation.Regression
open VastitasKernel VastitasKernel.Indexed VastitasKernel.Indexed.Core
open VastitasKernel.Indexed.Core.Semantics

private def owner (n : String) : DeclId := ⟨⟨⟨"/stage", "stage", "1"⟩, []⟩, n⟩
private def int : Result := ⟨.pure .int, none⟩

/-- A closed entry that returns 7 when `yes` holds and 9 otherwise. -/
private def entry (yes : Bool) : Core.Function :=
  { id := 0, definition := owner "main", parameters := [], returnType := .pure .int,
    body := .branch (.boolean yes) (.integer 7) (.integer 9) int }

/-- The checked Core module and its linked optimization and execution modules. -/
private def stages (yes : Bool) :
    Option (Core.Module × MidIR.Module .optimization × MidIR.Module .execution) := do
  let .ok checked := Typing.checkModule ⟨⟨[], [], []⟩, [entry yes], some 0⟩ true | none
  let [f] := checked.module.functions | none
  let opt ← MidIR.lowerFunction [] ⟨0, []⟩ f
  let exe ← opt.execute []
  return ({ checked.module with main := some 0 }, ⟨.null, [], #[opt], some 0, [], []⟩, ⟨.null, [], #[exe], some 0, [], []⟩)

private def witness (core after : Nat) (n : Int) : Witness Value := ⟨core, after, .integer n⟩

#eval VastitasKernel.RegressionSupport.check "stage validation regression"
    "each stage accepts the true witness; a false value, a wrong translation and short budgets fail" (Id.run do
  let some (m, opt, exe) := stages true | return false
  let some (_, other, _) := stages false | return false
  let coreToOpt := validate core (mid .optimization)
  let optToExec := validate (mid .optimization) (mid .execution)
  -- The true witness passes both stages.
  unless coreToOpt m opt (witness 16 1 7) && optToExec opt exe (witness 1 1 7) do return false
  -- A false claimed value fails, whatever the budgets.
  if coreToOpt m opt (witness 16 1 9) || coreToOpt m opt (witness 64 8 9) then return false
  if optToExec opt exe (witness 1 1 9) then return false
  -- A translation that returns 9 fails for either claimed value.
  if coreToOpt m other (witness 16 1 7) || coreToOpt m other (witness 16 1 9) then return false
  -- A budget too small for either side fails; it never accepts.
  if coreToOpt m opt (witness 0 1 7) || coreToOpt m opt (witness 16 0 7) then return false
  return true)

private def bool : Result := ⟨.pure .bool, none⟩

/-- A function of one Bool that returns 7 for `true` and `no` for `false`. -/
private def choose (no : Int) : Core.Function :=
  { id := 0, definition := owner "choose", parameters := [⟨1, bool⟩], returnType := .pure .int,
    body := .branch (.variable 1 bool) (.integer 7) (.integer no) int }

/-- The checked Core module, the checked function and its optimization module. -/
private def lowered (no : Int) : Option (Core.Module × Core.Function × MidIR.Module .optimization) := do
  let .ok checked := Typing.checkModule ⟨⟨[], [], []⟩, [choose no], none⟩ false | none
  let [f] := checked.module.functions | none
  let opt ← MidIR.lowerFunction [] ⟨0, []⟩ f
  return (checked.module, f, ⟨.null, [], #[opt], none, [], []⟩)

#eval VastitasKernel.RegressionSupport.check "stage validation regression"
    "a Bool function passes at both inputs; a wrong output, swapped values and a missing point fail" (Id.run do
  let some (m, f, opt) := lowered 9 | return false
  let some (_, _, other) := lowered 8 | return false
  let some g := opt.functions[0]? | return false
  let some h := other.functions[0]? | return false
  let points := [(true, true), (false, false)]
  let check (after : MidIR.Module .optimization) (target : MidIR.CallTarget) (w : List (Witness Value)) :=
    validateAt (fun b => coreFunction f [.boolean b]) (fun b => midCall .optimization target [.boolean b])
      points m after w
  unless check opt g.target [witness 16 1 7, witness 16 1 9] do return false
  -- Swapped values and a missing point fail.
  if check opt g.target [witness 16 1 9, witness 16 1 7] || check opt g.target [witness 16 1 7] then
    return false
  -- A translation that returns 8 for `false` fails for any claimed value.
  if check other h.target [witness 16 1 7, witness 16 1 9] || check other h.target [witness 16 1 7, witness 16 1 8] then
    return false
  return true)

/-- `(x, y) ↦ let z = x * y; z + x` over Int. -/
private def product : Core.Function :=
  { id := 0, definition := owner "product", parameters := [⟨1, int⟩, ⟨2, int⟩], returnType := .pure .int,
    body := .letE 3 (.binary .mul (.variable 1 int) (.variable 2 int) int)
      (.binary .add (.variable 3 int) (.variable 1 int) int) }

/-- The checked Core module, the checked function and its optimization function. -/
private def library : Option (Core.Module × Core.Function × MidIR.Function .optimization) := do
  let .ok checked := Typing.checkModule ⟨⟨[], [], []⟩, [product], none⟩ false | none
  let [f] := checked.module.functions | none
  return (checked.module, f, ← MidIR.lowerFunction [] ⟨0, []⟩ f)

#eval VastitasKernel.RegressionSupport.check "straight-line validation regression"
    "a let-bound product passes with the kernel's witness and has the Core value; a wrong let slot, swapped operands, a missing instruction and a wrong parameter type fail" (Id.run do
  let some (m, f, g) := library | return false
  let accepts := fun (g : MidIR.Function .optimization) w =>
    MidIR.StraightLine.validateWith (fun _ => none) f g w && MidIR.StraightLine.shaped (fun _ => false) g
  let w := MidIR.StraightLine.witnessWith (fun _ => none) f g
  unless w == [2] && accepts g w do return false
  if accepts g [3] || accepts g [] then return false
  let some b := g.blocks[0]? | return false
  let some add := b.ops[1]? | return false
  let edit (b' : MidIR.Block .optimization) : MidIR.Function .optimization := { g with blocks := #[b'] }
  -- The addition reads `x + z` instead of `z + x`.
  if accepts (edit { b with ops := b.ops.set! 1 ⟨add.code, add.args.reverse⟩ }) w then return false
  -- The addition is missing.
  if accepts (edit { b with ops := b.ops.pop }) w then return false
  -- The block reads its first argument as a Nat.
  if accepts (edit { b with params := #[.nat, .int] }) w then return false
  -- Both sides compute 3 * 4 + 3.
  let args := [Value.integer 3, .integer 4]
  unless VastitasOracle.MidIR.run [] g args == some (.integer 15) do return false
  let some values := bindArguments f.parameters args | return false
  return eval m 8 values f.body == some (.integer 15))

/-- Allocate, a branch whose literal condition selects the empty arm, then drop. -/
private def plan : List Storage.Statement :=
  [.action (.allocate 17 .f32 2),
   .branch false [.action (.allocate 18 .f64 1), .action (.drop 18)] [],
   .action (.drop 17)]

private def storageOpt : MidIR.Module .optimization :=
  ⟨.null, [], #[MidIR.StorageFunction.optimization ⟨⟨owner "main"⟩, 0, ⟨0, []⟩⟩ (plan.map ([·], [])) 42],
    some 0, [], []⟩

private def header : LLVM.TargetHeader :=
  ⟨⟨"x86_64-unknown-linux-gnu".toUTF8.data.toList, by decide⟩, ⟨"e-p:64:64".toUTF8.data.toList, by decide⟩⟩

/-- A runtime whose `k`-th call, counted from 0, fails. -/
private def failAt (k : Nat) (n : Nat) (_ : MidIR.StorageEffects.Call) : Nat × Bool := (n + 1, n != k)

#eval VastitasKernel.RegressionSupport.check "storage stage validation regression"
    "each stage accepts the checked call trace and returned Int; a witness that keeps the result and drops a call, or claims another result, fails; under each runtime the execution blocks, the model and the bytes stop at the same failed call" (Id.run do
  let some exe := MidIR.StorageFunction.Module.execute storageOpt | return false
  let some (steps, 42) := MidIR.StorageFunction.mainSteps exe | return false
  let model : LLVM.StorageModule.Code := ⟨header, steps, LLVM.exitStatus 42⟩
  let bytes := model.print
  let src : StorageSource := ⟨default, .integer 42, plan⟩
  let some trace := planTrace plan | return false
  let depth := steps.length + 1
  let status := LLVM.exitStatus 42
  -- The two selected calls allocate and drop handle 0; the branch skips its arm.
  unless trace.length == 2 do return false
  unless sourceToLogical src storageOpt ⟨2, 0, (trace, 42)⟩ &&
      logicalToPhysical storageOpt exe ⟨0, depth, (trace, 42)⟩ &&
      physicalToModel exe model ⟨depth, 0, (trace, status)⟩ &&
      modelToBytes model bytes ⟨0, 0, (trace, status)⟩ do
    return false
  -- The example of `compiler-ir.stage-validation`: the same result without the drop.
  let dropped := trace.eraseIdx 1
  if sourceToLogical src storageOpt ⟨2, 0, (dropped, 42)⟩ ||
      logicalToPhysical storageOpt exe ⟨0, depth, (dropped, 42)⟩ ||
      physicalToModel exe model ⟨depth, 0, (dropped, status)⟩ ||
      modelToBytes model bytes ⟨0, 0, (dropped, status)⟩ then
    return false
  -- The calls in another order, another result and a short budget.
  if logicalToPhysical storageOpt exe ⟨0, depth, (trace.reverse, 42)⟩ ||
      logicalToPhysical storageOpt exe ⟨0, depth, (trace, 43)⟩ ||
      logicalToPhysical storageOpt exe ⟨0, 1, (trace, 42)⟩ then
    return false
  -- Each runtime: success, a failed first call and a failed second call.
  for k in [0, 1, 2] do
    let expected := LLVM.StorageModule.runCalls (failAt k) status 0 trace
    unless (physicalRun 0 (failAt k)).run exe depth == some expected &&
        (modelRun 0 (failAt k)).run model 0 == some expected &&
        (parsed LLVM.StorageModule.parse (modelRun 0 (failAt k))).run bytes 0 == some expected do
      return false
    unless expected.1.length == min (k + 1) 2 do return false
  return true)

/-- `(x, y) ↦ product(y, x)`: a second function that calls the first. -/
private def twisted : Core.Function :=
  { id := 1, definition := owner "twisted", parameters := [⟨1, int⟩, ⟨2, int⟩], returnType := .pure .int,
    body := .call 0 [.variable 2 int, .variable 1 int] [] int }

/-- The optimization module of a library with `product` and `twisted`. -/
private def twoFunctions : Option (MidIR.Module .optimization) := do
  let .ok checked := Typing.checkModule ⟨⟨[], [], []⟩, [product, twisted], none⟩ false | none
  let [f, h] := checked.module.functions | none
  let g ← MidIR.lowerFunction [] ⟨0, []⟩ f
  return ⟨.null, [], #[g, ← MidIR.lowerFunction [] ⟨1, []⟩ h #[g.target]], none, [], []⟩

#eval VastitasKernel.RegressionSupport.check "library stage validation regression"
    "the execution functions, model and bytes of a library pass their stages and compute the Core values; a changed function, other exported names, another target and other bytes fail" (Id.run do
  let some x := twoFunctions | return false
  let some y := x.execute | return false
  let names := #[some "product", some "twisted"]
  let some model := LLVM.ExactFlow.translate y header #[] names | return false
  let bytes := model.print
  unless Composition.validate Composition.optToExec x y [(), ()] && execToCode y model names &&
      codeToBytes model bytes () do
    return false
  -- The execution module of another optimization module.
  let some g := x.functions[0]? | return false
  let some b := g.blocks[0]? | return false
  let some add := b.ops[1]? | return false
  let swapped : MidIR.Function .optimization :=
    { g with blocks := #[{ b with ops := b.ops.set! 1 ⟨add.code, add.args.reverse⟩ }] }
  let some other := ({ x with functions := x.functions.set! 0 swapped } : MidIR.Module .optimization).execute | return false
  if Composition.validate Composition.optToExec x other [(), ()] || execToCode other model names then return false
  -- Other exported names, another target header and the bytes of another model.
  if execToCode y model #[] || execToCode y model #[some "product", none] then return false
  let target : LLVM.TargetHeader := ⟨⟨"aarch64-unknown-linux-gnu".toUTF8.data.toList, by decide⟩, header.dataLayout⟩
  let some foreign := LLVM.ExactFlow.translate y target #[] names | return false
  if codeToBytes model foreign.print () || codeToBytes foreign bytes () then return false
  -- `product` computes 3 * 4 + 3, and `twisted` computes 4 * 3 + 4 through its call.
  let args := [Value.integer 3, .integer 4]
  return (modelCall 0 args).run model 1 == some (.integer 15) && (modelCall 1 args).run model 2 == some (.integer 16) &&
    (parsed LLVM.ExactFlow.parse (modelCall 1 args)).run bytes 2 == some (.integer 16))

end VastitasOracle.StageValidation.Regression
