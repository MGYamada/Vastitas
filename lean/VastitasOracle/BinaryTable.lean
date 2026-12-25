import VastitasOracle.TableFunction

set_option autoImplicit false

/-! A function of two finite parameters that reads one binary table, such as
the composite of a finite category. Both Hom arguments may belong to different
endpoint fibers. The checked table fixes the order of each axis, including for
an empty fiber. -/
namespace VastitasOracle.BinaryTable
open VastitasKernel VastitasKernel.Indexed
open VastitasKernel.Indexed.Core.Semantics
open VastitasKernel.Indexed.FiniteLookup (Plan decodeKey)
open VastitasOracle.Composition (Straight)

/-- The two argument symbols and their hygienic frozen temporaries. The first
table operand is the row. A swapped function has the column as its first
parameter. -/
structure Site where
  table : DeclId
  category : Option DeclId
  after : FiniteSort
  before : FiniteSort
  output : FiniteSort
  row : Nat
  col : Nat
  rowTemp : Nat
  colTemp : Nat
  swapped : Bool
  fresh : [row, col, rowTemp, colTemp].Nodup

def Site.lookup (s : Site) : FiniteLookup := ⟨s.table, s.category, [s.after, s.before], s.output⟩
def annotation (sort : FiniteSort) : Core.Result := ⟨.finite sort, none⟩

/-- The two arguments in the order of the parameters. -/
def Site.order {α : Type} (s : Site) (row col : α) : List α :=
  if s.swapped then [col, row] else [row, col]

def Site.params (s : Site) : List Core.Parameter :=
  s.order ⟨s.row, annotation s.after⟩ ⟨s.col, annotation s.before⟩

def Site.body (s : Site) : Core.Term :=
  .scope (.letE s.rowTemp (.variable s.row (annotation s.after))
    (.letE s.colTemp (.variable s.col (annotation s.before))
      (.finiteLookup s.lookup [s.rowTemp, s.colTemp])))

private def Site.operands (s : Site) : List (Nat × Nat × Core.Result) :=
  [(s.rowTemp, s.row, annotation s.after), (s.colTemp, s.col, annotation s.before)]

private theorem core_body (s : Site) (m : Core.Module) (x y : String) (fuel : Nat) :
    eval m (fuel + 4)
      (bindValue (bindValue (fun _ => none) s.col (.finiteTag s.before y)) s.row (.finiteTag s.after x))
      s.body = MidIR.lookupValue m.declarations.indexed s.lookup [.finiteTag s.after x, .finiteTag s.before y] := by
  have fresh := s.fresh
  simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at fresh
  have cr : s.col ≠ s.row := Ne.symm fresh.1.1
  have ct : s.col ≠ s.rowTemp := fresh.2.1.1
  have tt : s.rowTemp ≠ s.colTemp := fresh.2.2.1.1
  simp [Site.body, eval, bindValue, cr, ct, tt, evalFiniteLookup, MidIR.lookupValue, Site.lookup,
    readFiniteTags, MidIR.lookupKey, guard]

private theorem activation (s : Site) (row col : Value) :
    bindArguments s.params (s.order row col) =
      some (bindValue (bindValue (fun _ => none) s.col col) s.row row) := by
  have different : s.row ≠ s.col := fun eq => ((List.nodup_cons.mp s.fresh).1) (by simp [eq])
  cases h : s.swapped
  · simp [Site.params, Site.order, h, bindArguments]
  · simp [Site.params, Site.order, h, bindArguments]
    funext k
    by_cases x : k = s.row <;> by_cases y : k = s.col <;> simp_all [bindValue]

/-- The returned Core function and the model give the same selected tag for
every pair of named ordinals. -/
theorem correspondence {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : LLVM.TargetHeader} (a : LLVM.ExactFlow.Artifact req header) {i id : Nat} {fn : Core.Function}
    (site : Site) (atId : a.linked.originals[i]? = some id)
    (found : (VastitasKernel.MidIR.PackageLink.functions req)[id]? = some fn)
    (plain : LLVM.ExactFlow.observedEntry req ≠ some id) (params : fn.parameters = site.params)
    (body : fn.body = site.body) (row col : Nat) (x y : String)
    (hx : (FiniteSort.tags a.exe.env site.after).bind (·[row]?) = some x)
    (hy : (FiniteSort.tags a.exe.env site.before).bind (·[col]?) = some y) :
    ∃ (plan : Plan a.exe.env site.lookup) (tag : String) (n : Nat), plan.atKey [x, y] = some tag ∧
      (FiniteSort.tags a.exe.env site.output).bind (·.idxOf? tag) = some n ∧
      (∀ fuel, ((bindArguments fn.parameters (site.order (.finiteTag site.after x) (.finiteTag site.before y))).bind
        fun values => eval (VastitasKernel.MidIR.PackageLink.core req) (fuel + 4) values fn.body) =
          some (.finiteTag site.output tag)) ∧
      ∀ d, FlowRefinement.invoke a.model (d + 1) i (site.order (.natural row) (.natural col)) = some (.natural n) := by
  have fresh := site.fresh
  simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at fresh
  have rc : (site.row == site.col) = false := by simpa using fresh.1.1
  have cr : (site.col == site.row) = false := by simpa using Ne.symm fresh.1.1
  have apart : TableFunction.Fresh site.operands := by
    refine ⟨by simpa [Site.operands] using fresh.2.2.1.1, fun o ho p hp => ?_⟩
    simp only [Site.operands, List.mem_cons, List.not_mem_nil, or_false] at ho hp
    rcases ho with rfl | rfl <;> rcases hp with rfl | rfl
    · exact Ne.symm fresh.1.2.1
    · exact Ne.symm fresh.2.1.1
    · exact Ne.symm fresh.1.2.2.1
    · exact Ne.symm fresh.2.1.2.1
  obtain ⟨plan, slots, planned, places, words⟩ := TableFunction.lookup_words a atId found plain apart
    (site := site.lookup) (body.trans rfl)
  have domains : plan.domains[0]?.bind (·[row]?) = some x ∧ plan.domains[1]?.bind (·[col]?) = some y ∧
      plan.domains.length = 2 := by
    have from_ := plan.fromInputs
    simp only [Site.lookup, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at from_
    obtain ⟨afters, ha, _, ⟨befores, hb, _, rfl, rfl⟩, eq⟩ := from_
    rw [ha] at hx
    rw [hb] at hy
    simp only [← eq]
    exact ⟨hx, hy, rfl⟩
  have key : decodeKey plan.domains [row, col] = some [x, y] := by
    obtain ⟨hr, hc, two⟩ := domains
    match h : plan.domains with
    | [] | [_] | _ :: _ :: _ :: _ => simp [h] at two
    | [xs, ys] =>
      simp only [h, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at hr hc
      simp [decodeKey, hr, hc]
  obtain ⟨tag, member, hit⟩ := FiniteLookup.decoded_total plan key
  obtain ⟨n, position⟩ : ∃ n, plan.range.idxOf? tag = some n :=
    Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr member)
  refine ⟨plan, tag, n, hit, by simpa [show FiniteSort.tags a.exe.env site.output = some plan.range from plan.toOutput]
    using position, fun fuel => ?_, fun d => ?_⟩
  · rw [params, activation, Option.bind_some, body, core_body, ← (show a.exe.env = _ from (ExactFlow.assembled_identity a.assembled).2.2.1.trans a.linked.environment), MidIR.lookupValue, planned]
    simp [MidIR.lookupKey, Site.lookup, guard]
    change (plan.atKey [x, y]).bind _ = _
    rw [hit]
    rfl
  · have swap : slots.mapM ((site.order row col)[·]?) = some [row, col] := by
      cases h : site.swapped <;>
        simp [params, Site.params, Site.operands, Site.order, h, TableFunction.position, List.lookup, rc, cr,
          List.mapM_cons] at places <;> subst places <;> simp [Site.order, h, List.mapM_cons]
    obtain ⟨digits, read, answer⟩ := words (site.order row col)
      (by rw [params]; cases h : site.swapped <;> simp [Site.params, Site.order, h])
    cases Option.some.inj (swap.symm.trans read)
    have args : (site.order row col).map Value.natural = site.order (.natural row) (.natural col) := by
      cases h : site.swapped <;> simp [Site.order, h]
    rw [← args, answer d]
    simp [key, hit, position]

end VastitasOracle.BinaryTable
