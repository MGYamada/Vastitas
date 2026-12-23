import VastitasKernel.ResourceProtocol

set_option autoImplicit false
namespace VastitasOracle.CertificateOperators
open VastitasKernel ResourceSource
open Indexed.FunctionSource Indexed.OperatorProfile

/-- A sufficient condition for an empty operator scan. It ignores bound
variables and declines expressions that need scope information. -/
def plainExpression : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match e with
    | .variable n _ => !Namespace.operatorName n
    | .unit .. | .integer .. | .boolean .. => true
    | .unary _ v _ => plainExpression fuel v
    | .binary _ a b _ => plainExpression fuel a && plainExpression fuel b
    | .call _ args _ => args.all (plainExpression fuel)
    | _ => false

private theorem plain_values {fuel : Nat} {e : Expr} (h : plainExpression fuel e = true)
    (bound : Bound) : values Namespace.operatorName bound e = [] := by
  induction fuel generalizing e with
  | zero => simp [plainExpression] at h
  | succ fuel ih =>
    cases e <;> simp [plainExpression] at h <;> simp [values]
    · simp [h]
    · exact fun a ha => ih (h _ ha)
    · exact ih h
    · exact ⟨ih h.1, ih h.2⟩

private def plainStatement : Stmt → Bool
  | .letE _ _ v _ | .mutE _ _ v _ | .assign _ v _ | .unpack v .. => plainExpression Limits.sourceNesting v
  | _ => false

def plainBlock : Block → Bool
  | .mk ss r _ => ss.all plainStatement && plainExpression Limits.sourceNesting r

private theorem plain_scan {b : Block} (h : plainBlock b = true) (bound : Bound) :
    blockValues Namespace.operatorName bound b = [] := by
  cases b with
  | mk ss r s =>
    simp only [plainBlock, Bool.and_eq_true] at h
    rw [blockValues]
    induction ss generalizing bound with
    | nil => rw [stmtValues]; exact plain_values h.2 _
    | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      cases head <;> simp only [plainStatement, Bool.false_eq_true, false_and] at h <;>
        rw [stmtValues, plain_values h.1.1, ih _ ⟨h.1.2, h.2⟩, List.nil_append]

/-- The one-module case can certify the absence of operator queries from
the expressions alone, without building the namespace or tracking binder
sets. Other modules use the general scan. -/
def plainProgram (raw : ResourceSource.Program) : Bool :=
  match raw.packages with
  | [pkg] =>
    match pkg.modules with
    | [m] =>
      pkg.geometryCompat.isNone && m.functions.isEmpty && m.pureModule.module.imports.isEmpty &&
      m.pureModule.methods.isEmpty && m.pureModule.contributions.isEmpty &&
      m.pureModule.functions.all (fun f => plainBlock f.body)
    | _ => false
  | _ => false

theorem plain_operators {raw : ResourceSource.Program} (h : plainProgram raw = true) :
    (Wire.operatorNames raw).isOk = true := by
  unfold plainProgram at h
  split at h
  · rename_i pkg pkgs
    split at h
    · rename_i m ms
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨⟨geometry, resource⟩, imports⟩, methods⟩, contributions⟩, functions⟩ := h
      have empty : m.pureModule.functions.flatMap (fun f =>
          blockValues Namespace.operatorName (.ofList (f.params.map (·.name))) f.body) = [] := by
        simp only [List.flatMap_eq_nil_iff]
        exact fun f hf => plain_scan (List.all_eq_true.mp functions f hf) _
      have scanned : raw.valueFamilies = .ok [] := by
        simp [ResourceSource.Program.valueFamilies, pkgs, ms, resource, methods,
          contributions, Namespace.Module.lookup, imports, Namespace.firstIndex, empty]
        rfl
      obtain ⟨id, deps, modules, compat⟩ := pkg
      change compat = none at geometry
      subst compat
      simp only [Wire.operatorNames, pkgs, scanned]
      cases raw.legacyGeometry <;> rfl
    · contradiction
  · contradiction

end VastitasOracle.CertificateOperators
