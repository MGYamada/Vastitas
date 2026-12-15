import VastitasOracle.StageValidation
import VastitasKernel.MidIR.Lower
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

end VastitasOracle.StageValidation.Regression
