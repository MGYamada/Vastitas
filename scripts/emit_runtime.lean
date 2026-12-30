import cli.Runtime.Header

/-! Test harnesses use the very same checked definitions as the native driver,
including on machines without an LLVM SDK. -/
open Vastitas.Runtime

def main (args : List String) : IO Unit := do
  if args == ["--openblas-abi"] then
    IO.print OpenBLAS.assertions
    return
  if args == ["--header"] then
    IO.print (← IO.ofExcept Header.generate)
    return
  let triple :: layout :: path :: names := args
    | throw <| IO.userError "expected target, layout, output and runtime components"
  let parts : Parts := ⟨names.contains "exact", names.contains "storage",
    names.contains "output", names.contains "primitive", names.contains "gemm", names.contains "scalar", names.contains "stdio"⟩
  unless names == parts.names do throw <| IO.userError "inconsistent runtime components"
  let bytes ← IO.ofExcept (parts.compile triple layout)
  IO.FS.writeBinFile path bytes
