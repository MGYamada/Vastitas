import VastitasOracle.ResourceSource

/-! Category laws for the graph returned by the public checker, including
named chains of Opposite views. Each view reads the same stored table. -/
namespace VastitasOracle.FiniteCategoryView
open VastitasKernel VastitasKernel.Indexed Indexed.FiniteCategories

/-- Every checked direct category and every named opposite yields a graph
at its own nominal index. Its identities, endpoint equations, units and
associativity cover all composable arrows at any accepted nesting depth. -/
theorem public_laws {json : Lean.Json} (input : ResourceSource.Wire.CheckedInput json requireMain)
    (named : let env := input.checked.pureProgram.authority.headers.declarations.resolved.declarations.indexed
      (∃ raw, lookup env owner = some (.finiteCategory schema raw)) ∨
      (∃ parent, lookup env owner = some (.finiteOpposite schema parent))) :
    let env := input.checked.pureProgram.authority.headers.declarations.resolved.declarations.indexed
    ResourceSource.Wire.RevisionMatches json input.checked ∧
      ∃ fields g, FiniteSort.selected env owner = some (fields, g) ∧ Lawful g := by
  let checked := input.checked.pureProgram.authority.headers.declarations
  let env := checked.resolved.declarations.indexed
  refine ⟨input.revisionMatches, ?_⟩
  change ∃ fields g, FiniteSort.selected env owner = some (fields, g) ∧ Lawful g
  change (∃ raw, lookup env owner = some (.finiteCategory schema raw)) ∨
    (∃ parent, lookup env owner = some (.finiteOpposite schema parent)) at named
  rcases named with ⟨fields, declaration⟩ | ⟨parent, declaration⟩
  · obtain ⟨g, hg, laws⟩ := FiniteCategories.checked_category checked
      (FiniteCategoryExecution.lookup_member declaration)
    change graph (view env) schema fields = some g at hg
    exact ⟨fields, g, by simp [FiniteSort.selected, declaration, hg], laws⟩
  · have ok := ((Core.Typing.validDeclarations_iff _).mp checked.accepted).indexed.declarations _
      (FiniteCategoryExecution.lookup_member declaration)
    change oppositeValid (view env) schema parent = true at ok
    have declared : view env owner = some (.finiteOpposite schema parent) := by simp [view, declaration]
    cases step : describe (view env) Limits.namespaceResolution parent with
    | none => simp [oppositeValid, step] at ok
    | some data =>
      obtain ⟨chosen, raw, reverse⟩ := data
      obtain ⟨_, rfl⟩ : view env schema = some .categorySchema ∧ chosen = schema := by
        simpa [oppositeValid, step] using ok
      obtain ⟨base, hb⟩ := declared_base _ step
      obtain ⟨g, hg, laws⟩ := FiniteCategories.checked_category checked
        (FiniteCategoryExecution.lookup_member (FiniteCategoryExecution.lookup_of_view hb))
      change graph (view env) chosen raw = some g at hg
      have selected : FiniteSort.selected env owner =
          some (orientedFields raw (!reverse), if !reverse then g.opposite else g) := by
        simp [FiniteSort.selected, declaration, categoryView, describe, declared, step, guard, hg]
      refine ⟨_, _, selected, ?_⟩
      cases reverse
      · exact opposite_lawful laws
      · exact laws

end VastitasOracle.FiniteCategoryView
