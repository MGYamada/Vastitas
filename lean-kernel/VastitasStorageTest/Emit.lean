import VastitasStorageTest.NativeProgram
import VastitasKernel.StorageProtocol
import VastitasKernel.StorageFunctionProtocol

open VastitasKernel.Storage

/-! Test-only compiler harness, not an alternative public wire protocol. -/
def main (args : List String) : IO UInt32 := do
  let [input, output, triple, layout] := args
    | IO.eprintln "expected input.json output.ll triple data-layout"; return 1
  let source ← IO.FS.readFile input
  let .ok json := Lean.Json.parse source | IO.eprintln "invalid JSON"; return 1
  let statements := if (json.getObjVal? "functions").isOk then do
    let checked ← Functions.Wire.check json
    if Shapes.Flow.contains checked.checked.context.flow.toList then
      throw {code := "E_RUNTIME_CODEGEN", message := "the fixtures have no storage with run-time extents"}
    return checked.checked.statements
  else return (← Wire.check json).input
  NativeProgram.write statements output triple layout
