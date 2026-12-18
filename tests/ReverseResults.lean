import VastitasKernel.ResourceProtocol
import VastitasKernel.IndexedSemantics

/-! Test the integer result of the checked differential examples on both
sides of reverse compilation. This probe runs only in the fixture tests. -/
open VastitasKernel VastitasKernel.Indexed.Core

private def result (module : Module) : Option Int := do
  let id ← module.main
  let some (.integer n) := Semantics.eval module 1024 (fun _ => none) (.call id [] [] ⟨.pure .int, none⟩)
    | none
  return n

def main : IO Unit := do
  let text ← (← IO.getStdin).readToEnd
  let .ok json := Lean.Json.parse text | throw (IO.userError "invalid fixture")
  let .ok input := ResourceSource.Wire.check json true | throw (IO.userError "unchecked fixture")
  let checked := input.checked.pureProgram
  let some source := result checked.executable.core.module | throw (IO.userError "no executable result")
  let some compiled := result checked.compiled.core.module | throw (IO.userError "no compiled result")
  IO.println (Lean.Json.mkObj [("executable", Lean.toJson source), ("compiled", Lean.toJson compiled)]).compress
