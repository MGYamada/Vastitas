import VastitasKernel.OperatorNames
import VastitasKernel.OperatorProfile

namespace VastitasKernel.Indexed.ExactOperators

structure Selection where
  family : Namespace.FunctionId
  key : List Core.DataType
  deriving Repr, Inhabited, DecidableEq

def Selection.scalarKey (s : Selection) : List String :=
  s.key.map fun t => match t with | .pure .nat => "Nat" | .pure .int => "Int" | _ => "invalid"

def selection? : Core.Term → Option Selection
  -- An operator on a represented scalar belongs to `monad::float`.
  | .unary .neg arg _ =>
    if arg.result.type.represented then none else some ⟨Namespace.operatorId "neg", [arg.result.type]⟩
  | .binary op a b _ => do
    let name ← match op with
      | .add => some "add" | .sub => some "sub" | .mul => some "mul" | .div => some "div" | _ => none
    if a.result.type.represented then none
    else some ⟨Namespace.operatorId name, [a.result.type, b.result.type]⟩
  | _ => none

/-- Ordered exact operator sites within a checked function body. -/
def collect (t : Core.Term) : List Selection :=
  (selection? t).toList ++ match t with
  | .call _ args _ _ | .primitive _ args _ => args.flatMap collect
  | .unary _ v _ | .project _ _ v | .ascribe _ v | .natToInt v | .scope v => collect v
  | .binary _ a b _ | .pair _ a b | .unpack _ _ a b | .letE _ a b => collect a ++ collect b
  | .branch c a b _ => collect c ++ collect a ++ collect b
  | .pack _ w fs => collect w ++ fs.flatMap collect
  | .region _ _ flow b => flow.terms.flatMap collect ++ collect b
  | .finiteLookup .. | .finiteTag .. | .natural _ | .integer _ | .boolean _ | .unit | .real .. | .variable .. => []
decreasing_by flow_decreasing

def selections (m : Core.Module) : List (Nat × Selection) :=
  m.functions.flatMap fun f => (collect f.body).map fun s => (f.id, s)

/-- Select against the protected package by defining owner and concrete
operands alone. The index is relative to this family's immutable method list. -/
def candidates (selection : Selection) : List (Nat × Core.DataType) := Id.run do
  let pkg := OperatorProfile.package [selection.family.owner.name]
  return pkg.modules.flatMap fun m =>
    if selection.family.owner.scope == ⟨pkg.id,m.module.path⟩ then
      m.methods.zipIdx.filterMap fun (method, i) =>
        if method.target.path == [selection.family.owner.name] &&
            method.params.map (·.ty) == selection.scalarKey.map (fun n => Surface.TypeExpr.data (.named n)) then
          some (i, .pure method.result)
        else none
    else []

end VastitasKernel.Indexed.ExactOperators
