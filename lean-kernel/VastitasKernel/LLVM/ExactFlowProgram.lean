import VastitasKernel.LLVM.ExitFunction
import VastitasKernel.MidIR.PackageObservation
import VastitasKernel.LLVM.ExactFlowExecution
import VastitasKernel.LLVM.ExactFlowParse

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFlow
open MidIR

open ResourceSource in
structure Artifact {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main)
    (header : TargetHeader) extends ExitFunction.CheckedSites req where
  linked : PackageLink.Executable req
  model : Code
  lowered : translate linked.exe header linked.outputs = some model
  target : model.header = header
  fuel : Nat
  cost : FiniteCost.entryWith true (PackageLink.core req) = some fuel
  value : Int
  modeled : model.entryValue = some value
  core : FiniteCost.coreEntry (PackageLink.core req) fuel = some (.integer value)
  opt : PackageLink.runEntry linked.opt fuel = some (.integer value)
  exe : PackageLink.runEntry linked.exe fuel = some (.integer value)

/-- A program whose loop runs past the limits of one compilation. Structural
checks connect its stages: the lowering of the checked Core, the translation of
the exact MidIR module and the validity of each. No check compares a value of
the entry, and no theorem states that the stages agree on it. A loop-free
program and one that calls an indexed primitive keep the limits. -/
structure LoopArtifact {json : Lean.Json} {main : Bool} (req : ResourceSource.Wire.CheckedInput json main)
    (header : TargetHeader) extends ExitFunction.CheckedSites req where
  linked : PackageLink.Executable req
  model : Code
  lowered : translate linked.exe header linked.outputs = some model
  target : model.header = header
  looping : model.looping = true
  noPrimitives : model.primitives = #[]
  exhausted : model.exhausted = true

open ResourceSource UnaryFunction in
def compileLoop {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) (header : TargetHeader) :
    Option (LoopArtifact req header) := do
  let linked ← PackageLink.executable req true
  let ⟨model,lowered⟩ ← getChecked (translate linked.exe header linked.outputs)
  let ⟨target⟩ ← confirm (model.header = header)
  let ⟨looping⟩ ← confirm (model.looping = true)
  let ⟨noPrimitives⟩ ← confirm (model.primitives = #[])
  let ⟨exhausted⟩ ← confirm (model.exhausted = true)
  return {
    toCheckedSites := ← ExitFunction.checkSites req, linked, model, lowered, target, looping, noPrimitives, exhausted}

open ResourceSource UnaryFunction in
def compile {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) (header : TargetHeader) :
    Option (Artifact req header) := do
  let linked ← PackageLink.executable req true
  let ⟨model,lowered⟩ ← getChecked (translate linked.exe header linked.outputs)
  let ⟨target⟩ ← confirm (model.header = header)
  let ⟨fuel,cost⟩ ← getChecked (FiniteCost.entryWith true (PackageLink.core req))
  let ⟨value,modeled⟩ ← getChecked model.entryValue
  let ⟨core⟩ ← confirm (FiniteCost.coreEntry (PackageLink.core req) fuel = some (.integer value))
  let ⟨opt⟩ ← confirm (PackageLink.runEntry linked.opt fuel = some (.integer value))
  let ⟨exe⟩ ← confirm (PackageLink.runEntry linked.exe fuel = some (.integer value))
  return {
    toCheckedSites := ← ExitFunction.checkSites req, linked, model, lowered, target, fuel, cost,
    value, modeled, core, opt, exe}

end VastitasKernel.LLVM.ExactFlow
