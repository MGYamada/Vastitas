import VastitasKernel.LLVM.ExactFlowProgram

set_option autoImplicit false

/-! The LLVM functions of a checked Core module, for the executable regressions
that build Core without a source program. The public route starts from a checked
request (`LLVM.ExactFlow.compile`). This one gives the same lowering
(`MidIR.lowerLinkedFunction`), the same pass to the execution phase
(`MidIR.Module.execute`) and the same translation (`LLVM.ExactFlow.translate`)
the functions of the module itself. Neither `Main` nor a compiler module
imports this module. -/
namespace VastitasKernel.LoweringSupport

open Indexed MidIR LLVM
open Indexed.Core.Semantics (PrimitiveCall)

/-- The functions that the functions `roots` call, and the roots, in module order. -/
def reachable (m : Core.Module) (roots : List Nat) : List Core.Function := Id.run do
  let mut found : Std.HashSet Nat := Std.HashSet.ofList roots
  for f in m.functions.reverse do
    if found.contains f.id then found := found.insertMany f.body.callIds
  return m.functions.filter fun f => found.contains f.id

/-- The optimization module of the functions that `roots` reach. -/
def lower (m : Core.Module) (roots : List Nat) : Option (MidIR.Module .optimization) := do
  guard (roots.all fun id => m.functions.any (·.id == id))
  let kept := reachable m roots
  let locals := Std.HashMap.ofList (kept.map (·.id)).zipIdx
  let links : Links := {
    call := fun id => do
      let f ← kept.find? (·.id == id)
      return { ← CallTarget.ofCore f ⟨id, []⟩ with symbol := ← locals[id]? }
    package := m.declarations.package? }
  let functions ← kept.toArray.mapM fun f => do
    lowerLinkedFunction m.declarations.indexed ⟨f.id, []⟩ { f with id := ← locals[f.id]? } links
  return .mk .null m.declarations.indexed functions (← m.main.mapM (locals[·]?)) m.declarations.primitives
    m.declarations.packages

private def header : TargetHeader := ⟨⟨[120], by decide⟩, ⟨[101], by decide⟩⟩

/-- The LLVM functions that `roots` reach in a checked module. -/
def library {main : Bool} (checked : Core.Typing.CheckedModule main) (roots : List Nat) : Option ExactFlow.Code := do
  ExactFlow.translate (← (← lower { checked.module with main := none } roots).execute) header

/-- The LLVM functions of the entry point of a checked module. -/
def program (checked : Core.Typing.CheckedModule true) (header : TargetHeader := header) : Option ExactFlow.Code := do
  ExactFlow.translate (← (← lower checked.module checked.module.main.toList).execute) header

/-- The same for a module that the Core audit accepts with its entry point. -/
def compile (m : Core.Module) : Option ExactFlow.Code :=
  (Core.Typing.checkModule m true).toOption.bind (program ·)

/-- The runtime calls that the functions make, in the order of their operations. -/
def calls (c : ExactFlow.Code) : List PrimitiveCall :=
  c.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b => b.ops.filterMap fun
    | .primitive index .. => c.primitives[index]?
    | _ => none

/-- The value of a function without parameters, for a library that has no entry. -/
def value (c : ExactFlow.Code) (function : Nat) : Option Int := { c with entry := some function }.entryValue

end VastitasKernel.LoweringSupport
