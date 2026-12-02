import VastitasOracle.IndexedSource
import VastitasOracle.IndexedValueSafety
import VastitasOracle.Support

/-! Totality of the exact finite lookup operation in Core.Semantics.eval. -/
namespace VastitasOracle.FiniteLookup
open VastitasKernel VastitasKernel.Indexed VastitasKernel.Indexed.Core VastitasKernel.Indexed.Core.Semantics
open VastitasKernel.Indexed.Core.Typing

theorem atKey_total {site : Indexed.FiniteLookup} (plan : Indexed.FiniteLookup.Plan env site)
    {key : List String} (member : key ∈ plan.product) :
    ∃ tag ∈ plan.range, plan.atKey key = some tag := by
  obtain ⟨tag, row, inRange, unique⟩ := VastitasOracle.FiniteTables.rows_total plan.valid key member
  have existsRow : (plan.rows.find? (fun row => row.1 == key)).isSome :=
    List.find?_isSome.mpr ⟨(_, tag), row, by simp⟩
  generalize h : plan.rows.find? (fun row => row.1 == key) = result at existsRow
  cases result with
  | none => contradiction
  | some r =>
    have k : r.1 = key := beq_iff_eq.mp (List.find?_some (p := fun row : List String × String => row.1 == key) h)
    have equal := unique r.2 (by simpa only [← k] using List.mem_of_find?_eq_some h)
    exact ⟨tag, inRange, by simp [Indexed.FiniteLookup.Plan.atKey, h, equal]⟩

theorem restrict_row {range domain : List String} {arrows : Indexed.FiniteCategories.Table}
    (selected : FiniteSort.restrictMap arrows range domain = some rows) (member : (key, tag) ∈ rows) :
    ∃ f, key = [f] ∧ Indexed.FiniteFunctors.image arrows f = some tag := by
  obtain ⟨f, _, found⟩ := Support.mapM_some_mem selected (key,tag) member
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at found
  obtain ⟨v, image, _, _, rfl, rfl⟩ := found
  exact ⟨f, rfl, image⟩

/-- The unary site authorizes one arrow table and the returned row belongs to that table's plan. -/
theorem unary_row {env : Environment}
    (plan : Indexed.FiniteLookup.Plan env ⟨table,some owner,[input],out⟩)
    (row : plan.atKey [f] = some tag) :
    ∃ rows, FiniteSort.arrowMap? env owner input = some (table,out,rows) ∧ ([f],tag) ∈ rows := by
  have signature := plan.selectedRows
  simp [Indexed.FiniteLookup.signature, Option.bind_eq_some_iff] at signature
  obtain ⟨actual, output, _, chosen, authorized, rfl, rfl⟩ := signature
  have same : table = actual := by
    apply Classical.byContradiction
    intro ne
    simp [ne, guard, failure] at authorized
  subst actual
  have member : ([f],tag) ∈ plan.rows := by
    unfold Indexed.FiniteLookup.Plan.atKey at row
    cases h : plan.rows.find? (fun r => r.1 == [f]) with
    | none => simp [h] at row
    | some pair =>
      obtain ⟨k,t⟩ := pair
      have same : k = [f] := beq_iff_eq.mp (List.find?_some (p := fun r : List String × String => r.1 == [f]) h)
      simp [h] at row
      subst k; subst tag
      exact List.mem_of_find?_eq_some h
  exact ⟨_, chosen, member⟩

/-- The named functor supplies both mapped endpoints and the tag at the selected arrow. -/
theorem functor_row {env : Environment} {fields : FunctorFields DeclId} {m : Indexed.FiniteFunctors.Model}
    (ownerDecl : Indexed.lookup env owner = some (.finiteFunctor schema fields))
    (model : Indexed.FiniteFunctors.model (Indexed.FiniteCategories.view env) schema fields = some m)
    (plan : Indexed.FiniteLookup.Plan env ⟨table,some owner,[.hom fields.source x y],out⟩)
    (row : plan.atKey [f] = some tag) :
    table = fields.arrows ∧ Indexed.FiniteFunctors.image m.arrows f = some tag ∧
      ∃ tx ty, Indexed.FiniteFunctors.image m.objects x = some tx ∧
        Indexed.FiniteFunctors.image m.objects y = some ty ∧ out = .hom fields.target tx ty := by
  obtain ⟨rows, chosen, member⟩ := unary_row plan row
  simp [FiniteSort.arrowMap?, ownerDecl, FiniteSort.functorMap?, FiniteSort.mapHom?, model, guard, Option.bind_eq_some_iff] at chosen
  obtain ⟨tx, hx, ty, hy, domain, _, _, range, _, _, found, sameTable, sameOutput, rfl⟩ := chosen
  obtain ⟨a, eq, image⟩ := restrict_row found member
  cases eq
  exact ⟨sameTable.symm, image, tx, ty, hx, hy, sameOutput.symm⟩

/-- Evaluating a projected Core lookup returns the named functor's arrow at its mapped Hom fiber. -/
theorem eval_functor {module : Core.Module} {fields : FunctorFields DeclId} {m : Indexed.FiniteFunctors.Model}
    (ownerDecl : Indexed.lookup module.declarations.indexed owner = some (.finiteFunctor schema fields))
    (model : Indexed.FiniteFunctors.model (Indexed.FiniteCategories.view module.declarations.indexed) schema fields = some m)
    (values : Values) (input : values symbol = some (.finiteTag (.hom fields.source x y) f))
    (evaluated : eval module (fuel + 1) values
      (.finiteLookup ⟨table,some owner,[.hom fields.source x y],out⟩ [symbol]) = some value) :
    ∃ tag tx ty, value = .finiteTag (.hom fields.target tx ty) tag ∧ table = fields.arrows ∧
      Indexed.FiniteFunctors.image m.arrows f = some tag ∧
      Indexed.FiniteFunctors.image m.objects x = some tx ∧ Indexed.FiniteFunctors.image m.objects y = some ty := by
  let site : Indexed.FiniteLookup := ⟨table,some owner,[.hom fields.source x y],out⟩
  change evalFiniteLookup module.declarations.indexed values site [symbol] = some value at evaluated
  have read : readFiniteTags values [symbol] site.inputs = some [f] := by
    simp [site, readFiniteTags, input, guard]
  cases hp : site.plan? module.declarations.indexed with
  | none => simp [evalFiniteLookup, hp] at evaluated
  | some plan =>
    cases hr : plan.atKey [f] with
    | none => simp [evalFiniteLookup, hp, read, hr] at evaluated
    | some tag =>
      obtain ⟨tableEq, arrow, tx, ty, hx, hy, output⟩ := functor_row ownerDecl model plan hr
      have result : Value.finiteTag out tag = value := by
        simpa [evalFiniteLookup, hp, read, hr, site] using evaluated
      exact ⟨tag,tx,ty,by rw [← result, output],tableEq,arrow,hx,hy⟩

private theorem read_keys {env : Declarations} {world : World} {values : Values} {ctx : Context}
    (context : ContextHasType env world values ctx) :
    ∀ (symbols : List Nat) (sorts : List FiniteSort) (domains : List (List String)),
      symbols.mapM (lookup ctx) = some (sorts.map fun sort => ⟨.finite sort, none⟩) →
      sorts.mapM (FiniteSort.tags env.indexed) = some domains →
      ∃ key, readFiniteTags values symbols sorts = some key ∧
        key ∈ Indexed.FiniteTables.tuples domains ∧ domains.any List.isEmpty = false := by
  intro symbols
  induction symbols with
  | nil =>
    intro sorts domains hs hd
    cases sorts <;> simp_all [readFiniteTags, Indexed.FiniteTables.tuples]
  | cons symbol rest ih =>
    intro sorts domains hs hd
    cases e : lookup ctx symbol with
    | none => simp [List.mapM_cons, e] at hs
    | some result =>
      cases er : rest.mapM (lookup ctx) with
      | none => simp [List.mapM_cons, e, er] at hs
      | some results =>
        cases sorts with
        | nil => simp [List.mapM_cons, e, er] at hs
        | cons sort tail =>
          simp [List.mapM_cons, e, er] at hs
          obtain ⟨rfl, rfl⟩ := hs
          cases ds : FiniteSort.tags env.indexed sort with
          | none => simp [List.mapM_cons, ds] at hd
          | some tags =>
            cases dt : tail.mapM (FiniteSort.tags env.indexed) with
            | none => simp [List.mapM_cons, ds, dt] at hd
            | some others =>
              have same : tags :: others = domains := by simpa [List.mapM_cons, ds, dt] using hd
              subst domains
              obtain ⟨v, present, typed⟩ := IndexedValueSafety.lookup_value context e
              have tag : ∃ t, v = .finiteTag sort t ∧ t ∈ tags := by
                have vt := typed.1
                cases v <;> try contradiction
                case finiteTag actual tag =>
                  obtain ⟨rfl, member⟩ := vt
                  exact ⟨tag, rfl, by simpa [ds] using member⟩
              obtain ⟨t, rfl, inside⟩ := tag
              obtain ⟨key, ok, member, nonempty⟩ := ih tail others er dt
              refine ⟨t :: key, by simp [readFiniteTags, present, ok, guard], ?_, ?_⟩
              · exact List.mem_flatMap.mpr ⟨t, inside, List.mem_map.mpr ⟨key, member, rfl⟩⟩
              · cases tags <;> simp_all

theorem eval_total {env : Declarations} {world : World} {values : Values} {ctx : Context}
    {site : Indexed.FiniteLookup} {symbols : List Nat}
    (context : ContextHasType env world values ctx)
    (checked : (site.plan? env.indexed).isSome = true)
    (typed : symbols.mapM (lookup ctx) = some (site.inputs.map fun sort => ⟨.finite sort, none⟩)) :
    ∃ tag, evalFiniteLookup env.indexed values site symbols = some (.finiteTag site.output tag) ∧
      ValueHasResult env world (.finiteTag site.output tag) ⟨.finite site.output, none⟩ := by
  cases hp : site.plan? env.indexed with
  | none => simp [hp] at checked
  | some plan =>
    obtain ⟨key, read, member, nonempty⟩ := read_keys context symbols site.inputs plan.domains typed plan.fromInputs
    have product := plan.bounded
    have eq : Indexed.FiniteTables.tuples plan.domains = plan.product := by
      by_cases arity : plan.domains.length ≤ Indexed.FiniteTables.maxInputs <;>
        by_cases size : (plan.domains.map List.length).prod ≤ Indexed.FiniteTables.limit <;>
        simp [Indexed.FiniteTables.keys, guard, arity, nonempty, size, failure] at product
      exact product
    obtain ⟨tag, inRange, found⟩ := atKey_total plan (eq ▸ member)
    exact ⟨tag, by simp [evalFiniteLookup, hp, read, found],
      ⟨⟨rfl, by simp [plan.toOutput, inRange]⟩, trivial⟩⟩

end VastitasOracle.FiniteLookup
