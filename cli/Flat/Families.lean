import cli.Flat.Declarations
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-! Group declarations from the entire unit. Neither a file boundary nor
the order of an explicit header relative to its bodies selects a method. -/
namespace Vastitas.Flat

private def Decl.name : Decl → String
  | .header g => g.name
  | .body f _ => f.name
  | .contract c => c.name

private def Decl.finite : Decl → Bool
  | .body f _ => !f.binders.isEmpty
  | _ => false

private def Decl.dispatch : Decl → Bool
  | .body f _ => !f.requires.isEmpty || f.params.any fun p =>
    match p.ty with
    | .named name => !concreteType name
    | _ => false
  | _ => true

private def inferred (s : Signature) : Generic :=
  ⟨s.name, s.params.map fun p => (p.name, p.span), none, s.span⟩

def group (all : Declarations) : Except Diagnostic Module := do
  let mut main := false
  for item in all.functions do
    if let .body f _ := item then
      if f.name == "main" then
        if main then throw ⟨"E_DUPLICATE", "function `main` is defined more than once", f.span⟩
        main := true
  let mut counts : Std.HashMap String (Nat × Bool) := {}
  let mut headers : Std.HashSet String := {}
  for item in all.functions do
    let name := item.name
    let (n, finite) := counts.getD name (0, true)
    counts := counts.insert name (n+1, finite && item.finite)
    if let .header h := item then
      if headers.contains name then
        throw ⟨"E_DUPLICATE", "a function family may have only one explicit domain header", h.span⟩
      headers := headers.insert name
  let mut m : Module := { abstracts := all.abstracts, subtypes := all.subtypes }
  for item in all.functions do
    let name := item.name
    let (n, finite) := counts[name]!
    let dispatch := (n > 1 && !finite) || item.dispatch
    match item with
    | .header h => m := { m with generics := m.generics.push h }
    | .contract c =>
      unless headers.contains name do
        m := { m with generics := m.generics.push (inferred c.toSignature) }
        headers := headers.insert name
      m := { m with contracts := m.contracts.push c }
    | .body f resultSpan =>
      if dispatch then
        unless f.binders.isEmpty do
          throw ⟨"E_TYPE", "finite-indexed methods must belong to a local family of finite-indexed functions", f.span⟩
        checkSignature f.params f.result resultSpan
        unless f.observations.isEmpty do
          throw ⟨"E_MAIN", "an overloaded entrypoint cannot observe results", f.span⟩
        unless headers.contains name do
          m := { m with generics := m.generics.push (inferred f.toSignature) }
          headers := headers.insert name
        m := { m with methods := m.methods.push f }
      else m := { m with functions := m.functions.push f }
  return m

end Vastitas.Flat
