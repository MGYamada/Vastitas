import VastitasOracle.StageValidation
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
  return ({ checked.module with main := some 0 }, ⟨.null, [], #[opt], some 0, []⟩, ⟨.null, [], #[exe], some 0, []⟩)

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
  return (checked.module, f, ⟨.null, [], #[opt], none, []⟩)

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
  let accepts := VastitasKernel.MidIR.StraightLine.validate f
  let w := VastitasKernel.MidIR.StraightLine.witness f g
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

end VastitasOracle.StageValidation.Regression
