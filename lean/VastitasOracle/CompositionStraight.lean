import VastitasOracle.Composition
import VastitasOracle.StageValidationStraight
import VastitasKernel.LLVM.ExactFlowProgram

set_option autoImplicit false

/-! Core to LLVM for the straight functions of a module (#752).

A Core function is straight when its body lies in the fragment that the
straight-line validator follows and each callee is straight (`Straight`). The
kernel gives each straight function of a module a level above the levels of
its callees, and the validator accepts it (`StraightLine.leveled`). Induction
on call depth shows that each answer of the optimization module at a straight
function is a value of the Core call. Induction on the level shows that such a
call returns a value for every argument list of the parameter types. With the
phase translation and `FlowRefinement.translate_computes`, the LLVM model
returns that value at every large call depth, and no other value at any. -/
namespace VastitasOracle.Composition
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.StageValidation (CoreCall CallsSound Declared Extends HasTy Shared Typed readSlot straightWith
  run_block declared_of_valid validateWith_sound reads_typed total_progress typed_represented)
open StraightLine (levelOf levelAt leveled shaped callsFrom simple)

/-- A Core symbol whose function lies in the straight fragment with every
callee. `fs` holds each function at its symbol. `skip` is an entry with
observed bindings. -/
inductive Straight (fs : Array Core.Function) (skip : Option Nat) : Nat → Prop
  | intro {id : Nat} {f : Core.Function} (found : fs[id]? = some f) (plain : skip ≠ some id)
      (body : simple f.body = true) (calls : ∀ c ∈ f.body.callIds, Straight fs skip c) : Straight fs skip id

/-- The resolver of the validator. -/
abbrev programResolver (originals : Array Nat) (opt : MidIR.Module .optimization) : Nat → Option CallTarget :=
  StraightLine.resolver (Std.HashMap.ofList originals.toList.zipIdx) originals opt

/-- A selected target is the target of the optimization function at an index
whose original is the symbol. -/
theorem resolver_some {locals : Std.HashMap Nat Nat} {originals : Array Nat} {opt : MidIR.Module .optimization}
    {id : Nat} {t : CallTarget} (h : StraightLine.resolver locals originals opt id = some t) :
    ∃ (i : Nat) (g : MidIR.Function .optimization), originals[i]? = some id ∧ opt.functions[i]? = some g ∧
      g.target = t := by
  simp only [StraightLine.resolver, bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨i, -, u, checks, g, hg, out⟩ := h
  split at checks
  next same => exact ⟨i, g, by simpa using same, hg, Option.some.inj out⟩
  next => cases checks

/-! ## Blocks with calls -/

/-- What a shaped function is. -/
theorem shaped_spec {callee : CallTarget → Bool} {g : MidIR.Function .optimization} (h : shaped callee g = true) :
    ∃ b tok r, g.blocks = #[b] ∧ b.term = .ret tok ⟨0, r⟩ ∧ b.params = g.params ∧
      callsFrom callee g.params.toList b.ops.toList = true ∧
      (g.params.toList ++ b.ops.toList.map (·.code.result))[r]? = some g.result := by
  unfold shaped at h
  split at h
  next b blocks =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨params, calls⟩, out⟩ := h
    split at out
    next tok r term =>
      exact ⟨b, tok, r, Array.toList_inj.mp (by simpa using blocks), term, params, params ▸ calls,
        params ▸ (by simpa using out)⟩
    next => cases out
  next => cases h

/-- Instructions whose calls `callee` accepts run alike with two resolvers
that agree on the accepted targets. -/
theorem straight_congr (env : Environment) {r s : Evaluation.Resolver} {callee : CallTarget → Bool}
    (same : ∀ t, callee t = true → ∀ xs, r.call t xs = s.call t xs) :
    ∀ (ops : List (Op .optimization)) (types : List VastitasKernel.MidIR.Ty) (vals : List Value),
      callsFrom callee types ops = true → straightWith env r ops vals = straightWith env s ops vals
  | [], _, _, _ => rfl
  | op :: rest, types, vals, h => by
    simp only [callsFrom, Bool.and_eq_true] at h
    simp only [straightWith]
    refine Option.bind_congr fun xs _ => ?_
    have one : Evaluation.denote env op.code xs r = Evaluation.denote env op.code xs s := by
      have total := h.1.1.1
      generalize op.code = code at total
      cases code
      case call t => exact same t total xs
      all_goals first | rfl | simp [StraightLine.total] at total
    rw [one]
    exact Option.bind_congr fun v _ => straight_congr env same rest _ _ h.2

/-- Instructions whose accepted calls return values of their results run on
every list of values of the types. -/
theorem straight_progress (env : Environment) {r : Evaluation.Resolver} {callee : CallTarget → Bool}
    (answers : ∀ t, callee t = true → ∀ xs, Typed env t.params xs → ∃ v, r.call t xs = some v ∧ HasTy env t.result v) :
    ∀ (ops : List (Op .optimization)) (types : List VastitasKernel.MidIR.Ty) (vals : List Value),
      (∀ op ∈ ops, Declared env op.code) → callsFrom callee types ops = true → Typed env types vals →
        ∃ vals', straightWith env r ops vals = some vals' ∧ Typed env (types ++ ops.map (·.code.result)) vals'
  | [], types, vals, _, _, typed => ⟨vals, rfl, by simpa using typed⟩
  | op :: rest, types, vals, declared, h, typed => by
    simp only [callsFrom, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨total, blocks⟩, kinds⟩, restTyped⟩ := h
    obtain ⟨xs, reads, hxs⟩ := reads_typed types vals typed op.args op.code.operands blocks kinds
    have one : ∃ v, Evaluation.denote env op.code xs r = some v ∧ HasTy env op.code.result v := by
      have here := declared op List.mem_cons_self
      generalize op.code = code at total hxs here
      cases code
      case call t => exact answers t total xs hxs
      all_goals first
        | (obtain ⟨v, value, hv⟩ := total_progress total here hxs; exact ⟨v, value, hv⟩)
        | simp [StraightLine.total] at total
    obtain ⟨v, value, hv⟩ := one
    obtain ⟨vals', run, out⟩ := straight_progress env answers rest _ _
      (fun op mem => declared op (List.mem_cons_of_mem _ mem)) restTyped (typed.snoc hv)
    exact ⟨vals', by simp [straightWith, reads, value, run], by simpa using out⟩

/-- An environment shares its own tables. -/
theorem shared_of_eq {env : Environment} {m : Core.Module} (same : env = m.declarations.indexed)
    (code : Opcode .optimization) : Shared env m code := by
  cases code <;> first | trivial | exact congrArg (VastitasOracle.MidIR.lookupValue · _) same

/-! ## Levels -/

section Levels
variable {m : Core.Module} {fs : Array Core.Function} {skip : Option Nat} {originals : Array Nat}
  {opt : MidIR.Module .optimization} {levels : Array Nat}

/-- What the check of the levels gives at one function. -/
theorem leveled_at (h : leveled fs skip originals opt levels = true) {i : Nat} {g : MidIR.Function .optimization}
    (hg : opt.functions[i]? = some g) :
    ∃ id f, originals[i]? = some id ∧ fs[id]? = some f ∧
      levelAt skip originals (programResolver originals opt) levels id f g = true := by
  simp only [leveled, List.all_eq_true] at h
  have mem : (g, i) ∈ opt.functions.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact hg)
  have hi := h _ mem
  dsimp only at hi
  split at hi
  next => cases hi
  next id found =>
    obtain ⟨f, hf, at_⟩ := (Option.any_eq_true ..).mp hi
    exact ⟨id, f, found, hf, at_⟩

/-- A straight function has a level when the module holds it with its callees. -/
theorem straight_level (h : leveled fs skip originals opt levels = true)
    (held : ∀ id ∈ originals, ∃ (i : Nat) (g : MidIR.Function .optimization),
      originals[i]? = some id ∧ opt.functions[i]? = some g)
    (closed : ∀ id ∈ originals, ∀ f, fs[id]? = some f → ∀ c ∈ f.body.callIds, c ∈ originals)
    {id : Nat} (s : Straight fs skip id) : id ∈ originals → levelOf levels id ≠ 0 := by
  induction s with
  | @intro id f found plain body _ ih =>
    intro mem zero
    obtain ⟨i, g, atId, hg⟩ := held id mem
    obtain ⟨id', f', atId', found', at_⟩ := leveled_at h hg
    cases Option.some.inj (atId.symm.trans atId')
    cases Option.some.inj (found.symm.trans found')
    simp only [levelAt, zero, Bool.or_eq_true, beq_iff_eq, plain, false_or, Bool.not_eq_true',
      Bool.and_eq_false_iff, body, Bool.true_eq_false, List.all_eq_false, bne_iff_ne, ne_eq, Classical.not_not] at at_
    obtain ⟨c, called, none⟩ := at_
    exact ih c called (closed id mem f found c called) none

/-- What a level gives: one shaped block whose callees have smaller levels,
and an accepted validation. -/
theorem level_spec (h : leveled fs skip originals opt levels = true) {i id : Nat}
    {g : MidIR.Function .optimization} (hg : opt.functions[i]? = some g) (atId : originals[i]? = some id)
    (positive : levelOf levels id ≠ 0) :
    ∃ f w, fs[id]? = some f ∧ StraightLine.validateWith (programResolver originals opt) f g w = true ∧
      shaped (fun t => (originals[t.symbol]?).any fun c =>
        levelOf levels c != 0 && levelOf levels c ≤ levelOf levels id - 1) g = true := by
  obtain ⟨id', f, atId', found, at_⟩ := leveled_at h hg
  cases Option.some.inj (atId.symm.trans atId')
  obtain ⟨n, level⟩ := Nat.exists_eq_succ_of_ne_zero positive
  simp only [levelAt, level, Nat.succ_eq_add_one, Bool.and_eq_true] at at_
  exact ⟨f, _, found, at_.2, by simpa [level] using at_.1⟩

/-- Each answer of the optimization module at a function with a level is a
value of the Core call of its original symbol. -/
theorem level_calls (h : leveled fs skip originals opt levels = true)
    (tables : opt.env = m.declarations.indexed)
    (find : ∀ (id : Nat) (f : Core.Function), fs[id]? = some f → m.functions.find? (fun f => f.id == id) = some f)
    (symbols : ∀ (i : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g → g.target.symbol = i) :
    ∀ (d i id : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g → originals[i]? = some id →
      levelOf levels id ≠ 0 → ∀ (xs : List Value) (v : Value), MidIR.invoke opt d g.target xs = some v →
        CoreCall m id xs v
  | 0, _, _, _, _, _, _, _, _, run => by simp [MidIR.invoke] at run
  | d + 1, i, id, g, hg, atId, positive, xs, v, run => by
    simp only [MidIR.invoke, bind, Option.bind_eq_some_iff] at run
    obtain ⟨g', hg', -, -, run⟩ := run
    rw [symbols i g hg, hg] at hg'
    cases hg'
    obtain ⟨f, w, found, valid, shape⟩ := level_spec h hg atId positive
    obtain ⟨b, tok, r, blocks, term, params, calls, -⟩ := shaped_spec shape
    -- Answer only the calls of functions with a level.
    let leveledCall (t : CallTarget) : Bool := (originals[t.symbol]?).any fun c => levelOf levels c != 0
    let s : Evaluation.Resolver :=
      ⟨fun t xs => if leveledCall t then MidIR.invoke opt d t xs else none, MidIR.primitiveValue opt⟩
    have same : MidIR.runWith opt.env g s xs = some v := by
      rw [run_block opt.env _ g b tok r blocks term] at run ⊢
      rw [← run]
      congr 2
      refine straight_congr opt.env (fun t ok ys => ?_) b.ops.toList _ xs calls
      obtain ⟨c, hc, low⟩ := (Option.any_eq_true ..).mp ok
      simp only [Bool.and_eq_true] at low
      simp [s, leveledCall, hc, low.1]
    have sound : CallsSound m (programResolver originals opt) s := by
      intro id' t ht ys u hu
      obtain ⟨j, g', hid, hg', rfl⟩ := resolver_some ht
      have ok : leveledCall g'.target = true := by
        by_cases ok : leveledCall g'.target = true
        · exact ok
        · simp [s, ok] at hu
      simp only [s, ok, ↓reduceIte] at hu
      simp only [leveledCall, symbols j g' hg', hid, Option.any_some, bne_iff_ne, ne_eq] at ok
      exact level_calls h tables find symbols d j id' g' hg' hid ok ys u hu
    obtain ⟨values, bound, e⟩ := validateWith_sound opt.env m sound valid
      (fun _ _ op _ => shared_of_eq tables op.code) xs same
    exact ⟨f, values, find id f found, bound, e⟩

/-- A function with a level returns a value of its result type on every
argument list of its parameter types, at each call depth from its level on. -/
theorem level_progress (h : leveled fs skip originals opt levels = true) (linked : opt.linked = true)
    (declared : ∀ g ∈ opt.functions, ∀ b ∈ g.blocks, ∀ op ∈ b.ops, Declared opt.env op.code)
    (symbols : ∀ (i : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g → g.target.symbol = i) :
    ∀ (d i id : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g → originals[i]? = some id →
      levelOf levels id ≠ 0 → levelOf levels id ≤ d → ∀ (xs : List Value), Typed opt.env g.params.toList xs →
        ∃ v, MidIR.invoke opt d g.target xs = some v ∧ HasTy opt.env g.result v
  | 0, _, _, _, _, _, positive, low, _, _ => absurd (Nat.le_zero.mp low) positive
  | d + 1, i, id, g, hg, atId, positive, low, xs, typed => by
    obtain ⟨f, w, found, valid, shape⟩ := level_spec h hg atId positive
    obtain ⟨b, tok, r, blocks, term, params, calls, result⟩ := shaped_spec shape
    -- The callees that the block names, with their targets.
    let callee (t : CallTarget) : Bool := (originals[t.symbol]?).any fun c =>
      levelOf levels c != 0 && levelOf levels c ≤ levelOf levels id - 1
    have present : ∀ op ∈ b.ops.toList, ∀ t, op.code = .call t →
        ∃ g', opt.functions[t.symbol]? = some g' ∧ g'.target = t := by
      intro op mem t called
      simp only [MidIR.Module.linked, Array.all_eq_true_iff_forall_mem] at linked
      have link := linked g (Array.mem_of_getElem? hg) b (by simp [blocks]) op (by simpa using mem)
      simpa [called, MidIR.Opcode.callee?, Option.any_eq_true] using link
    have ran : ∃ vals', straightWith opt.env (MidIR.resolver opt d) b.ops.toList xs = some vals' ∧
        Typed opt.env (g.params.toList ++ b.ops.toList.map (·.code.result)) vals' := by
      -- Accept a target only when the module holds it.
      let held (t : CallTarget) : Bool := callee t && (opt.functions[t.symbol]?).any fun g' => decide (g'.target = t)
      have narrow : ∀ (ops : List (Op .optimization)) (types : List VastitasKernel.MidIR.Ty),
          (∀ op ∈ ops, ∀ t, op.code = .call t → ∃ g', opt.functions[t.symbol]? = some g' ∧ g'.target = t) →
          callsFrom callee types ops = true → callsFrom held types ops = true := by
        intro ops
        induction ops with
        | nil => intro _ _ _; rfl
        | cons op ops ih =>
          intro types all ok
          simp only [callsFrom, Bool.and_eq_true] at ok ⊢
          refine ⟨⟨⟨?_, ok.1.1.2⟩, ok.1.2⟩, ih _ (fun op mem => all op (List.mem_cons_of_mem _ mem)) ok.2⟩
          have here := ok.1.1.1
          have known := all op List.mem_cons_self
          generalize op.code = code at here known
          cases code
          case call t =>
            obtain ⟨g', at_, same⟩ := known t rfl
            simp only [held, Bool.and_eq_true]
            exact ⟨here, by simp [at_, same]⟩
          all_goals exact here
      refine straight_progress opt.env (callee := held) (fun t ok ys ht => ?_) b.ops.toList _ xs
        (fun op mem => declared g (Array.mem_of_getElem? hg) b (by simp [blocks]) op (by simpa using mem))
        (narrow _ _ present calls) typed
      simp only [held, callee, Bool.and_eq_true] at ok
      obtain ⟨g', hg', same⟩ := (Option.any_eq_true ..).mp ok.2
      obtain ⟨c, hc, below⟩ := (Option.any_eq_true ..).mp ok.1
      have same := of_decide_eq_true same
      subst same
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at below
      exact level_progress h linked declared symbols d _ c g' hg' hc below.1 (by omega) ys ht
    obtain ⟨vals', ran, out⟩ := ran
    obtain ⟨v, read, hv⟩ := out.get result
    refine ⟨v, ?_, hv⟩
    have arity : xs.length = b.params.size := by rw [params]; simpa using typed.length.symm
    simp only [MidIR.invoke, symbols i g hg, hg, Option.bind_eq_bind, Option.bind_some, guard, decide_true,
      ↓reduceIte, Option.pure_def]
    rw [run_block opt.env _ g b tok r blocks term]
    simp [arity, ran, read]

end Levels

/-! ## The functions of a linked module -/

section Linked
variable {json : Lean.Json} {main : Bool} {req : PackageLink.Request json main}

private theorem map_some {α : Type} {x : Option (List α)} {ds : Array α} (h : List.toArray <$> x = some ds) :
    ∃ l, x = some l := by
  cases x with
  | none => cases h
  | some l => exact ⟨l, rfl⟩

/-- The Core functions of a linked module sit at their symbols. -/
theorem ledger_dense {originals : Array Nat} {ds : Array PackageLink.Disposition}
    (h : PackageLink.ledger req originals = some ds) :
    ∀ (j : Nat) (fn : Core.Function), (PackageLink.functions req)[j]? = some fn → fn.id = j := by
  intro j fn hj
  simp only [PackageLink.ledger, bind, Option.bind_eq_some_iff, guard] at h
  obtain ⟨u, -, h⟩ := h
  rw [Array.mapM_eq_mapM_toList] at h
  obtain ⟨ds', mapped⟩ := map_some h
  have mem : (fn, j) ∈ ((PackageLink.functions req).zipIdx).toList := by
    rw [Array.toList_zipIdx]
    exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨len, each⟩ := mapM_at mapped
  have hk' : k < ds'.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp hk).1
  have step := each k (fn, j) ds'[k] hk (List.getElem?_eq_getElem hk')
  simp only [Option.bind_eq_some_iff, Bool.and_eq_true, beq_iff_eq] at step
  obtain ⟨_, _, _, _, _, checks, _⟩ := step
  split at checks
  next ok => exact ok.1
  next => cases checks

/-- The functions in the order of their symbols are the functions of the Core. -/
theorem functions_perm : (PackageLink.functions req).toList.Perm (PackageLink.core req).functions := by
  unfold PackageLink.functions
  split
  · simp
  · simpa using List.mergeSort_perm ..

/-- The lookup of a symbol finds the function at that index. -/
theorem functions_find {originals : Array Nat} {ds : Array PackageLink.Disposition}
    (h : PackageLink.ledger req originals = some ds) {id : Nat} {f : Core.Function}
    (found : (PackageLink.functions req)[id]? = some f) :
    (PackageLink.core req).functions.find? (fun f => f.id == id) = some f := by
  have dense := ledger_dense h
  have mem : f ∈ (PackageLink.core req).functions :=
    functions_perm.mem_iff.mp (by simpa using Array.mem_of_getElem? found)
  cases hit : (PackageLink.core req).functions.find? (fun f => f.id == id) with
  | none => exact absurd (by simp [dense id f found]) (List.find?_eq_none.mp hit f mem)
  | some g =>
    have same : g.id = id := by simpa using List.find?_some hit
    have inside : g ∈ PackageLink.functions req := by
      simpa using functions_perm.mem_iff.mpr (List.mem_of_find?_eq_some hit)
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp inside
    have : j = id := by rw [← dense j g hj, same]
    subst this
    exact hj.symm.trans found

/-- Each straight function of a linked module has a level. -/
theorem linked_level (linked : PackageLink.Linked req) {skip : Option Nat}
    (levels : StraightLine.Levels (PackageLink.functions req) skip linked.originals linked.opt) {i id : Nat}
    (atId : linked.originals[i]? = some id) (straight : Straight (PackageLink.functions req) skip id) :
    levelOf levels.of id ≠ 0 := by
  refine straight_level levels.checked (fun id mem => ?_) (fun id mem f found c called => ?_) straight
    (Array.mem_of_getElem? atId)
  · obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp mem
    have size := linked.lowering
    simp only [PackageLink.aligned, Bool.and_eq_true, beq_iff_eq] at size
    have bound : j < linked.opt.functions.size := size.1 ▸ (Array.getElem?_eq_some_iff.mp hj).1
    exact ⟨j, _, hj, Array.getElem?_eq_getElem bound⟩
  · have closed := linked.allCalls
    simp only [PackageLink.closed, PackageLink.selected, List.all_eq_true, List.mem_filter] at closed
    have here : f ∈ (PackageLink.core req).functions :=
      functions_perm.mem_iff.mp (by simpa using Array.mem_of_getElem? found)
    have same := ledger_dense linked.accounted id f found
    simpa using closed f ⟨here, by simpa [same] using mem⟩ c called

end Linked

/-! ## The model at every depth -/

section Depth
open LLVM.ExactFlow (Code Func Op evalOp branchEdge)
open FlowRefinement (runOps runBlocks)

private theorem evalOp_mono {call call' : Nat → List Value → Option Value}
    (more : ∀ i args, Extends (call i args) (call' i args)) (vs : Array Value) (op : Op)
    (table : Array PrimitiveCall) (tables : Array LLVM.ExactFlow.FiniteTable) :
    Extends (evalOp call vs op table tables) (evalOp call' vs op table tables) := by
  cases op with
  | exact o => cases o <;> exact Extends.refl _
  | invoke i args => exact Extends.bind (Extends.refl _) fun _ => more i _
  | _ => exact Extends.refl _

private theorem runOps_mono {call call' : Nat → List Value → Option Value}
    (more : ∀ i args, Extends (call i args) (call' i args)) (c : Code) :
    ∀ (ops : List Op) (vs : Array Value), Extends (runOps call c ops vs) (runOps call' c ops vs)
  | [], _ => Extends.refl _
  | op :: ops, vs => Extends.bind (evalOp_mono more vs op _ _) fun _ => runOps_mono more c ops _

private theorem runBlocks_mono {call call' : Nat → List Value → Option Value}
    (more : ∀ i args, Extends (call i args) (call' i args)) (c : Code) (f : Func) :
    ∀ (fuel i : Nat) (args : List Value), Extends (runBlocks call c f fuel i args) (runBlocks call' c f fuel i args)
  | 0, _, _ => Extends.none _
  | fuel + 1, i, args => by
    rw [runBlocks, runBlocks]
    refine Extends.bind (Extends.refl _) fun b => Extends.bind (Extends.refl _) fun _ =>
      Extends.bind (runOps_mono more c b.ops _) fun vs => ?_
    have go (e : LLVM.ExactFlow.Edge) : Extends ((e.args.mapM (vs[·]?)).bind (runBlocks call c f fuel e.dest))
        ((e.args.mapM (vs[·]?)).bind (runBlocks call' c f fuel e.dest)) :=
      Extends.bind (Extends.refl _) fun _ => runBlocks_mono more c f fuel _ _
    cases b.exit with
    | ret r => exact Extends.refl _
    | jump e => exact go e
    | branch r yes no => exact Extends.bind (Extends.refl _) fun e => go e

/-- A value of the model stays at every larger call depth. -/
theorem model_stable (c : Code) : ∀ (depth i : Nat) (args : List Value),
    Extends (FlowRefinement.invoke c depth i args) (FlowRefinement.invoke c (depth + 1) i args)
  | 0, _, _ => Extends.none _
  | depth + 1, _, _ => Extends.bind (Extends.refl _) fun f =>
    runBlocks_mono (model_stable c depth) c f _ _ _

theorem model_mono (c : Code) {d : Nat} {i : Nat} {args : List Value} {v : Value}
    (run : FlowRefinement.invoke c d i args = some v) (e : Nat) (enough : d ≤ e) :
    FlowRefinement.invoke c e i args = some v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le enough
  clear enough
  induction k with
  | zero => exact run
  | succ k ih => exact model_stable c (d + k) i args v ih

end Depth

/-! ## Core to the model -/

/-- A type whose model value is the value itself. -/
def Scalar : VastitasKernel.MidIR.Ty → Bool
  | .nat | .int | .bool | .pair _ => true
  | _ => false

/-- A value of a scalar type represents itself alone. -/
theorem represents_scalar {env : Environment} : ∀ {t : VastitasKernel.MidIR.Ty} {v w : Value},
    Scalar t = true → HasTy env t v → (FlowRefinement.Represents env t v w ↔ w = v) := by
  intro t v w scalar typed
  cases t
  case nat | int | bool =>
    cases v <;> first | exact typed.elim | simp [FlowRefinement.Represents, FlowRefinement.Opaque, eq_comm]
  case pair e =>
    cases e <;> cases v <;>
      first | exact typed.elim | simp [FlowRefinement.Represents, FlowRefinement.Opaque, eq_comm]
  all_goals cases scalar

/-- A value of an admitted type has one representation. -/
theorem represents_unique {env : Environment} {t : VastitasKernel.MidIR.Ty} {v w u : Value} (typed : HasTy env t v)
    (hw : FlowRefinement.Represents env t v w) (hu : FlowRefinement.Represents env t v u) : w = u := by
  by_cases scalar : Scalar t = true
  · exact ((represents_scalar scalar typed).mp hw).trans ((represents_scalar scalar typed).mp hu).symm
  · cases t
    case finite sort =>
      obtain ⟨tags, tag, n, known, rfl, position, rfl⟩ := hw
      obtain ⟨tags', tag', n', known', same, position', rfl⟩ := hu
      cases same
      cases Option.some.inj (known.symm.trans known')
      cases Option.some.inj (position.symm.trans position')
      rfl
    all_goals first | exact absurd rfl scalar | exact typed.elim

/-- What a straight function of a module computes across calls. `id` is its
Core symbol, `i` its index and `f` its execution function.

For all argument lists that represent each other, each answer of a model
without runtime calls, at any call depth, represents a value of the Core call.

For each argument list of the parameter types, which hold unbounded integers,
pairs of them, Booleans and declared tags of finite sorts, the Core call has a
value. Both MidIR phases return that value at every large call depth. The model
returns its representation at every large call depth, and no other value at
any depth. -/
def Computed {json : Lean.Json} {main : Bool} {header : LLVM.TargetHeader} {req : PackageLink.Request json main}
    (a : LLVM.ExactFlow.Artifact req header) (i id : Nat) (f : MidIR.Function .execution) : Prop :=
  let env := a.linked.exe.env
  (a.model.primitives = #[] → ∀ xs ws, FlowRefinement.Values env f.params.toList xs ws →
    ∀ d w, FlowRefinement.invoke a.model d i ws = some w →
      ∃ v, CoreCall (PackageLink.core req) id xs v ∧ FlowRefinement.Represents env f.result v w) ∧
  ∀ xs, Typed env f.params.toList xs →
    (∃ ws, FlowRefinement.Values env f.params.toList xs ws) ∧
    ∃ v, CoreCall (PackageLink.core req) id xs v ∧ HasTy env f.result v ∧
      (∃ bound, ∀ d ≥ bound, MidIR.invoke a.linked.opt d f.target xs = some v ∧
        MidIR.invoke a.linked.exe d f.target xs = some v) ∧
      ∀ ws, FlowRefinement.Values env f.params.toList xs ws →
        ∃ w, FlowRefinement.Represents env f.result v w ∧
          (∃ bound, ∀ d ≥ bound, FlowRefinement.invoke a.model d i ws = some w) ∧
          ∀ d u, FlowRefinement.invoke a.model d i ws = some u → u = w

/-- The optimization function behind an execution function of a linked module. -/
theorem linked_function {json : Lean.Json} {main : Bool} {req : PackageLink.Request json main}
    (linked : PackageLink.Linked req) {i : Nat} {f : MidIR.Function .execution}
    (atSlot : linked.exe.functions[i]? = some f) :
    ∃ g, linked.opt.functions[i]? = some g ∧ g.execute linked.opt.env = some f ∧ g.target = f.target ∧
      g.params = f.params ∧ g.target.symbol = i := by
  have executed := linked.executed
  simp only [MidIR.Module.execute, bind, Option.bind_eq_some_iff] at executed
  obtain ⟨_, _, fs, mapped, out⟩ := executed
  have step := (Support.mapM_some_index (Support.array_list_mapM mapped)).2 i
  rw [← Option.some.inj out] at atSlot
  simp only [Array.getElem?_toList, atSlot] at step
  obtain ⟨g, hg, step⟩ := Option.bind_eq_some_iff.mp step
  have whole := step
  simp only [MidIR.Function.execute, bind, Option.bind_eq_some_iff] at step
  obtain ⟨_, _, _, _, _, _, final⟩ := step
  cases Option.some.inj final
  exact ⟨g, hg, whole, rfl, rfl, (PackageLink.aligned_symbol linked.lowering hg).1⟩

/-- The checks of the optimization module that its phase translation repeats. -/
theorem linked_opt {json : Lean.Json} {main : Bool} {req : PackageLink.Request json main}
    (linked : PackageLink.Linked req) : linked.opt.linked = true ∧
      ∀ g ∈ linked.opt.functions, ∀ b ∈ g.blocks, ∀ op ∈ b.ops, Declared linked.opt.env op.code := by
  have executed := linked.executed
  simp only [MidIR.Module.execute, bind, Option.bind_eq_some_iff, guard] at executed
  obtain ⟨_, checks, fs, mapped, -⟩ := executed
  constructor
  · split at checks
    next ok => simp only [validSymbols, Bool.and_eq_true] at ok; exact ok.1
    next => cases checks
  · intro g mem b hb op hop
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨f, -, step⟩ := Support.mapM_some_getElem? (Support.array_list_mapM mapped)
      (index := i) (by simpa using hi)
    simp only [MidIR.Function.execute, bind, Option.bind_eq_some_iff, guard] at step
    obtain ⟨_, valid, -⟩ := step
    split at valid
    next ok =>
      simp only [validFunction, Bool.and_eq_true] at ok
      have typed := ok.1
      simp only [MidIR.Function.typed, Bool.and_eq_true, List.all_eq_true] at typed
      obtain ⟨pc, hpc⟩ := Array.mem_iff_getElem?.mp hb
      obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hop
      have block := typed.2 (b, pc) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hpc))
      have one := block.1.2 (op, j) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hj))
      exact declared_of_valid one.1.1
    next => cases valid

/-- The straight functions of a module compute their Core functions. -/
theorem straight_computes {json : Lean.Json} {main : Bool} {header : LLVM.TargetHeader}
    {req : PackageLink.Request json main} (a : LLVM.ExactFlow.Artifact req header) {i id : Nat}
    {f : MidIR.Function .execution} (atId : a.linked.originals[i]? = some id)
    (atSlot : a.linked.exe.functions[i]? = some f)
    (straight : Straight (PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id) :
    Computed a i id f := by
  have positive := linked_level a.linked a.straight atId straight
  obtain ⟨g, atOpt, -, same, params, symbol'⟩ := linked_function a.linked atSlot
  have symbols (j : Nat) (g : MidIR.Function .optimization) (hg : a.linked.opt.functions[j]? = some g) :
      g.target.symbol = j := (PackageLink.aligned_symbol a.linked.lowering hg).1
  have symbol : f.target.symbol = i := same ▸ symbol'
  have env : a.linked.exe.env = a.linked.opt.env :=
    (VastitasOracle.MidIR.execute_module a.linked.opt a.linked.exe a.linked.executed).2.1
  have tables : a.linked.opt.env = (PackageLink.core req).declarations.indexed :=
    env.symm.trans a.linked.executedEnvironment
  have phases (d : Nat) (xs : List Value) : MidIR.invoke a.linked.opt d g.target xs =
      Evaluation.invoke a.linked.exe d f.target xs := by
    rw [MidIR.checked_invoke, MidIR.execute_invoke _ _ a.linked.executed, same]
  have computes := FlowRefinement.translate_computes a.lowered f.target f (by rw [symbol]; exact atSlot) rfl
  have sound (d : Nat) (xs : List Value) (v : Value)
      (run : Evaluation.invoke a.linked.exe d f.target xs = some v) : CoreCall (PackageLink.core req) id xs v :=
    level_calls a.straight.checked tables (fun _ _ found => functions_find a.linked.accounted found) symbols d i id g
      atOpt atId positive xs v ((phases d xs).trans run)
  refine ⟨fun plain xs ws rel d w run => ?_, fun xs typed => ⟨typed_represented typed, ?_⟩⟩
  · obtain ⟨v, exe, rep⟩ := (computes xs ws rel d).2.1 plain w (by rw [symbol]; exact run)
    exact ⟨v, sound d xs v exe, rep⟩
  · obtain ⟨linked, declared⟩ := linked_opt a.linked
    let bound := levelOf a.straight.of id
    obtain ⟨v, run, hv⟩ := level_progress a.straight.checked linked declared symbols bound i id g atOpt atId positive
      (Nat.le_refl _) xs (env ▸ params ▸ typed)
    have exe := (phases bound xs).symm.trans run
    have hv : HasTy a.linked.exe.env f.target.result v := by rw [← same, env]; exact hv
    obtain ⟨depth, stays⟩ := StageValidation.Observer.persists (StageValidation.midCall .optimization g.target xs) run
    refine ⟨v, sound bound xs v exe, hv, ⟨depth, fun d enough => ?_⟩, fun ws rel => ?_⟩
    · have opt : MidIR.invoke a.linked.opt d g.target xs = some v := stays d enough
      rw [MidIR.execute_invoke _ _ a.linked.executed, ← same]
      exact ⟨opt, opt⟩
    obtain ⟨w, model, rep⟩ := (computes xs ws rel bound).1 v exe
    rw [symbol] at model
    refine ⟨w, rep, ⟨bound, model_mono a.model model⟩, fun d u other => ?_⟩
    have left := model_mono a.model other (max d bound) (Nat.le_max_left ..)
    have right := model_mono a.model model (max d bound) (Nat.le_max_right ..)
    exact Option.some.inj (left.symm.trans right)

end VastitasOracle.Composition
