import VastitasOracle.IndexedSource
import VastitasKernel.FiniteHom
import VastitasKernel.FiniteSort

/-! Relate the nominal Core view to its stored category and transport the
checked graph equations through the orientation selected by the resolver. -/
namespace VastitasOracle.FiniteCategoryExecution
open VastitasKernel VastitasKernel.Indexed Indexed.FiniteCategories

theorem lookup_member {env : Environment} (hd : lookup env owner = some d) :
    ⟨owner, d⟩ ∈ env := by
  unfold lookup at hd
  cases h : env.find? (fun e => e.id == owner) with
  | none => simp [h] at hd
  | some found =>
    simp only [h, Option.map_some, Option.some.injEq] at hd
    obtain ⟨i, decl⟩ := found
    have hi : i = owner := beq_iff_eq.mp (List.find?_some (p := fun e : Entry => e.id == owner) h)
    dsimp at hd
    subst i; subst d
    exact List.mem_of_find?_eq_some h

theorem lookup_of_view (hd : view env owner = some decl) : lookup env owner = some decl := by
  unfold view at hd
  cases h : lookup env owner with
  | none => simp [h] at hd
  | some d => cases d <;> simp [h] at hd <;> simp [hd]

end VastitasOracle.FiniteCategoryExecution

namespace VastitasOracle.FiniteOpposite
open VastitasKernel VastitasKernel.Indexed Indexed.FiniteCategories

theorem reversed_row (g : Graph) (after before : String) :
    g.opposite.composition[[after, before]]? = g.composition[[before, after]]? := by
  obtain ⟨e, i, c⟩ := g
  cases c <;> rfl

theorem reversed_composable (g : Graph) (after before : String) :
    g.opposite.composable before after = g.composable after before := by
  change ((g.dst[[before]]?).isSome && g.dst[[before]]? == g.src[[after]]?) = _
  cases hs : g.src[[after]]? <;> cases ht : g.dst[[before]]? <;>
    simp [Endpoints.composable, hs, ht, Bool.beq_comm]

end VastitasOracle.FiniteOpposite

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

theorem opposite_lawful {g : Graph} (law : Lawful g) : Lawful g.opposite := by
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
theorem declared_base {read : Read} (fuel : Nat)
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

/-- Both resolvers select the same fields and the same graph. -/
theorem selected_eq_view (env : Environment) (owner : DeclId) :
    FiniteSort.selected env owner = categoryView (view env) owner := by
  unfold FiniteSort.selected
  cases hd : lookup env owner with
  | none => simp [categoryView, describe, view, hd]
  | some d =>
    cases d <;> first | rfl | simp [categoryView, describe, view, hd, orientedFields]

/-- Recover the actual base declaration and orientation of a successful lookup. -/
theorem origin {read : Read} (selected : categoryView read owner = some (fields,g)) :
    ∃ base schema raw graphData reverse,
      read base = some (.finiteCategory schema raw) ∧ graph read schema raw = some graphData ∧
      fields = orientedFields raw reverse ∧ g = (if reverse then graphData.opposite else graphData) := by
  unfold categoryView at selected
  cases step : describe read (Limits.namespaceResolution + 1) owner with
  | none => simp [step] at selected
  | some description =>
    obtain ⟨schema,raw,reverse⟩ := description
    obtain ⟨base,declared⟩ := declared_base _ step
    cases hg : graph read schema raw with
    | none => simp [step,hg] at selected
    | some data =>
      obtain ⟨rfl,rfl⟩ : orientedFields raw reverse = fields ∧
        (if reverse then data.opposite else data) = g := by simpa [step,hg] using selected
      exact ⟨base,schema,raw,data,reverse,declared,hg,rfl,rfl⟩

theorem checked_view_laws {p : Source.Program} (checked : Source.CheckedDeclarations p)
    (selected : categoryView (view checked.resolved.declarations.indexed) owner = some (fields,g)) :
    Lawful g := by
  obtain ⟨base,schema,raw,data,reverse,declared,hg,_,rfl⟩ := origin selected
  obtain ⟨g,found,law⟩ := FiniteCategories.checked_category checked
    (FiniteCategoryExecution.lookup_member (FiniteCategoryExecution.lookup_of_view declared))
  rw [hg] at found
  cases found
  cases reverse
  · exact law
  · exact opposite_lawful law

end VastitasOracle.FiniteCategoryView
