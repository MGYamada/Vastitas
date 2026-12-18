import VastitasKernel.ResourceProtocol
import VastitasKernel.ResourceCodegen

/-!
Regression probe for the historical correspondence theorems. Only Rust
fixture tests run this file, after checking the same entry with the public
kernel. This is neither a kernel action nor an executable build. Its text is
compared to fixtures and never compiled or linked.
-/
open VastitasKernel

def main : IO Unit := do
  let text ← (← IO.getStdin).readToEnd
  let .ok json := Lean.Json.parse text | throw (IO.userError "invalid fixture")
  let .ok input := ResourceSource.Wire.check json true | throw (IO.userError "unchecked fixture")
  let .ok model := ResourceSource.Codegen.generateChecked input.checked
    | throw (IO.userError "cannot render reference model")
  IO.println (Lean.Json.mkObj [
    ("lean_source", .str model.source),
    ("storage_runtime", Lean.toJson model.storageRuntime),
    ("numerical_runtime", Lean.toJson model.numericalRuntime)]).compress
