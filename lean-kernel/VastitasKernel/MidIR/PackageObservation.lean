import VastitasKernel.MidIR.PackageLink
import VastitasKernel.MidIR.Evaluation

set_option autoImplicit false

namespace VastitasKernel.MidIR.PackageLink
open Indexed.Core.Semantics

/-- Invoke the exact entry with its checked symbol, finite key and ABI. -/
def runEntry {p : Phase} (m : Module p) (depth : Nat) : Option Value := do
  let i ← m.entry
  let f ← m.functions[i]?
  Evaluation.invoke m depth f.target []

end VastitasKernel.MidIR.PackageLink
