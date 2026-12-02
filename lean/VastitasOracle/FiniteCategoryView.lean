import VastitasOracle.ResourceSource

/-! Category laws for the graph returned by the public checker, including
named chains of Opposite views. Each view reads the same stored table. -/
namespace VastitasOracle.FiniteCategoryView
open VastitasKernel VastitasKernel.Indexed Indexed.FiniteCategories

/-- The laws range over the objects and composable arrows of this graph. -/
def Lawful (g : Graph) : Prop :=
  (∀ x ∈ g.objects, g.identityAt x = true) ∧
  (∀ f ∈ g.arrows, g.units f = true) ∧
  (∀ m ∈ g.arrows, ∀ f ∈ g.arrows, g.composable m f = true → g.ends m f = true ∧
    ∀ h ∈ g.arrows, g.composable h m = true → g.assoc h m f = true)

private theorem opposite_identity (g : Graph) (x : String) :
    g.opposite.identityAt x = g.identityAt x := by
  cases found : g.identity[[x]]? <;> simp [Graph.identityAt, Graph.opposite, found, Bool.and_comm]

private theorem opposite_units (g : Graph) (f : String) :
    g.opposite.units f = g.units f := by
  simp only [Graph.units, FiniteOpposite.reversed_row]
  cases hs : g.src[[f]]? <;> cases hd : g.dst[[f]]? <;> simp [Graph.opposite, hs, hd]
  rename_i x y
  cases g.identity[[x]]? <;> cases g.identity[[y]]? <;> simp [Bool.and_comm]

private theorem opposite_ends (g : Graph) (m f : String) :
    g.opposite.ends m f = g.ends f m := by
  simp only [Graph.ends, FiniteOpposite.reversed_row]
  cases row : g.composition[[f,m]]? <;> cases hs : g.src[[m]]? <;> cases hd : g.dst[[f]]? <;>
    simp [Graph.opposite, hs, hd, Bool.and_comm]

private theorem opposite_assoc (g : Graph) (h m f : String) :
    g.opposite.assoc h m f = g.assoc f m h := by
  cases hm : g.composition[[m,h]]? <;> cases mf : g.composition[[f,m]]? <;>
    simp [Graph.assoc, FiniteOpposite.reversed_row, hm, mf]
  rename_i a b
  cases left : g.composition[[f,a]]? <;> cases right : g.composition[[b,h]]? <;>
    simp [Bool.beq_comm]

private theorem opposite_lawful {g : Graph} (law : Lawful g) : Lawful g.opposite := by
  refine ⟨fun x hx => (opposite_identity g x).trans (law.1 x hx),
    fun f hf => (opposite_units g f).trans (law.2.1 f hf), ?_⟩
  intro m hm f hf fm
  rw [FiniteOpposite.reversed_composable] at fm
  refine ⟨(opposite_ends g m f).trans (law.2.2 f hf m hm fm).1, ?_⟩
  intro h hh mh
  rw [FiniteOpposite.reversed_composable] at mh
  exact (opposite_assoc g h m f).trans ((law.2.2 m hm h hh mh).2 f hf fm)

/-- The resolver reaches a declared base with the same schema and fields,
including when several opposites cancel. -/
private theorem declared_base {read : Read} (fuel : Nat)
    (resolved : describe read fuel owner = some (schema, fields, reverse)) :
    ∃ base, read base = some (.finiteCategory schema fields) := by
  induction fuel generalizing owner reverse with
  | zero => simp [describe] at resolved
  | succ fuel ih =>
    cases found : read owner with
    | none => simp [describe, found] at resolved
    | some item =>
      cases item <;> simp [describe, found] at resolved
      · obtain ⟨rfl, rfl, rfl⟩ := resolved
        exact ⟨owner, found⟩
      · rename_i declared parent
        cases step : describe read fuel parent with
        | none => simp [step] at resolved
        | some data =>
          obtain ⟨chosen, raw, orientation⟩ := data
          by_cases same : declared = chosen
          · subst declared
            simp [step, guard] at resolved
            obtain ⟨rfl, rfl, _⟩ := resolved
            exact ih step
          · simp [step, guard, same, failure, Alternative.failure] at resolved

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
