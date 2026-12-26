import VastitasOracle.FlowWires

set_option autoImplicit false
namespace VastitasOracle.FlowWires
open VastitasKernel LLVM ExactFlow ExactLibrary

/-! Extract edge shape and local operand bounds directly from validFn. -/
private abbrev Check := Option Bool × Array Bool × List Nat × Nat
private abbrev OpCheck := Option Bool × Unit

private def opStep (fs : Array Signature) (slots : Array Kind)
    (t : Op × Nat) (_ : OpCheck) : Id (ForInStep OpCheck) :=
  match t with
  | (op,dst) =>
    match op.inputs fs with
    | some (args,ps) =>
      if args.all (· < dst) && args.mapM (slots[·]?) == some ps
      then .yield (none,()) else .done (some false,())
    | _ => .done (some false,())

private def edgeStep (f : Func) (i : Nat) (b : Block) (slots : Array Kind) (e : Edge)
    (s : Check) : Id (ForInStep Check) :=
  let (_,reached,headers,work) := s
  let fail := ForInStep.done (some false,reached,headers,work)
  let pass (hs : List Nat) : ForInStep Check :=
    .yield (none,reached.set! e.dest true,hs,work + e.args.length)
  match f.blocks[e.dest]? with
  | some target =>
    if e.args.mapM (slots[·]?) == some target.params then
      if e.dest ≤ i then
        if b.back? i == some e.dest && 0 < e.dest && !headers.contains e.dest
        then pass (e.dest :: headers) else fail
      else pass headers
    else fail
  | _ => fail

private def blockCheck (fs : Array Signature) (f : Func) (v : Block × Nat)
    (s : Check) : Id (ForInStep Check) :=
  match v with
  | (b,i) =>
    let (_,reached,headers,work) := s
    let bad := ForInStep.done (some false,reached,headers,work)
    if reached[i]? == some true && b.params.length + b.ops.length ≤ maxSlots then
      match b.slotKinds fs with
      | some slots =>
        let result := (forIn (b.ops.zipIdx b.params.length) (none,()) (opStep fs slots)).run
        match result.1 with
        | some r => .done (some r,reached,headers,work)
        | none =>
          let next :=
            (forIn b.exit.edges (none,reached,headers,work + slots.size) (edgeStep f i b slots)).run
          let finish : ForInStep Check :=
            match next.1 with
            | some r => .done (some r,next.2)
            | none => if next.2.2.2 ≤ Limits.elaborationWork then .yield (none,next.2)
              else .done (some false,next.2)
          match b.exit with
          | .ret r => if slots[r]? == some f.result then finish else bad
          | .branch cond yes no =>
            if slots[cond]? == some .bool && yes.dest != no.dest then finish else bad
          | .invoke call normal failed =>
            if normal.dest != failed.dest && call.reads.all (slots[·]? == some .int)
            then finish else bad
          | .jump _ | .fail _ => finish
      | _ => bad
    else bad

private def initial (f : Func) : Check :=
  (none,#[true] ++ Array.replicate (f.blocks.size - 1) false,[],0)

private def checked (f : Func) (step : Block × Nat → Check → Id (ForInStep Check)) : Bool :=
  match (forIn f.blocks.toList.zipIdx (initial f) step).run.1 with
  | some r => r
  | none => true

private theorem valid_eq (fs : Array Signature) (f : Func) :
    validFn fs f = if 0 < f.blocks.size && f.blocks.size ≤ maxBlocks then
        checked f (blockCheck fs f)
      else false := by
  unfold validFn
  split
  · dsimp only [checked,initial,Id.run,bind,pure]
    unfold Break.runK.match_1 blockCheck.match_1
    congr 4
    funext v s
    unfold blockCheck opStep edgeStep blockCheck.match_1
    dsimp only [Id.run]
    congr 1
  · rfl

private def Good {σ : Type} (check : σ → Option Bool) (p : Prop) (step : Id (ForInStep σ)) :=
  match step.run with
  | .done d => check d = some false
  | .yield y => check y = none ∧ p

private theorem visited {α σ : Type} (check : σ → Option Bool)
    (step : α → σ → Id (ForInStep σ)) (p : α → Prop)
    (ok : ∀ x s, Good check (p x) (step x s)) (xs : List α) (s : σ) (init : check s = none) :
    let out := (forIn xs s step).run
    check out = some false ∨ (check out = none ∧ ∀ x ∈ xs, p x) := by
  induction xs generalizing s with
  | nil => exact Or.inr ⟨init,by simp⟩
  | cons x xs ih =>
    have h := ok x s
    simp only [Good,Id.run,List.forIn_cons,bind,pure] at h ⊢
    cases he : step x s with
    | done d => exact Or.inl (by simpa [he] using h)
    | yield y =>
      rw [he] at h
      rcases ih y h.1 with bad|⟨pass,hxs⟩
      · exact .inl bad
      · exact .inr ⟨pass, by simp [h.2]; exact hxs⟩


def OpTyped (fs : Array Signature) (slots : Array Kind) (t : Op × Nat) :=
  ∃ args ps, t.1.inputs fs = some (args,ps) ∧ (∀ x ∈ args, x < t.2) ∧
    args.mapM (slots[·]?) = some ps

def EdgeTyped (f : Func) (slots : Array Kind) (e : Edge) :=
  e.dest ≠ 0 ∧ ∃ target, f.blocks[e.dest]? = some target ∧
    e.args.mapM (slots[·]?) = some target.params

private theorem op_ok (fs : Array Signature) (slots : Array Kind) (t : Op × Nat) (s : OpCheck) :
    Good Prod.fst (OpTyped fs slots t) (opStep fs slots t s) := by
  rcases t with ⟨op,d⟩
  simp only [opStep]
  split
  · rename_i args ps hi
    split
    · rename_i hc
      exact ⟨rfl, args, ps, hi, by simpa using (Bool.and_eq_true_iff.mp hc).1,
        eq_of_beq (Bool.and_eq_true_iff.mp hc).2⟩
    · rfl
  · rfl

private theorem edge_ok (f : Func) (slots : Array Kind) (i : Nat) (b : Block) (e : Edge) (s : Check) :
    Good Prod.fst (EdgeTyped f slots e) (edgeStep f i b slots e s) := by
  simp only [edgeStep]
  split
  · rename_i t ht
    split
    · rename_i hc
      have m := eq_of_beq hc
      split
      · split
        · rename_i hb
          simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
          exact ⟨rfl, Nat.ne_of_gt hb.1.2, t, ht, m⟩
        · rfl
      · exact ⟨rfl, by omega, t, ht, m⟩
    · rfl
  · rfl

def ExitTyped (f : Func) (slots : Array Kind) (x : Exit) : Prop :=
  match x with
  | .ret r => slots[r]? = some f.result
  | .branch cond yes no => slots[cond]? = some .bool ∧ yes.dest ≠ no.dest
  | .invoke call normal failed =>
    normal.dest ≠ failed.dest ∧ ∀ r ∈ call.reads, slots[r]? = some .int
  | .jump _ | .fail _ => True

def BlockTyped (fs : Array Signature) (f : Func) (b : Block) : Prop :=
  b.params.length + b.ops.length ≤ maxSlots ∧
    ∃ slots, b.slotKinds fs = some slots ∧
      (∀ op ∈ b.ops.zipIdx b.params.length, OpTyped fs slots op) ∧
      ExitTyped f slots b.exit ∧ (∀ e ∈ b.exit.edges, EdgeTyped f slots e)

private theorem block_ok (fs : Array Signature) (f : Func) (t : Block × Nat) (s : Check) :
    Good Prod.fst (BlockTyped fs f t.1) (blockCheck fs f t s) := by
  rcases t with ⟨b,i⟩
  simp only [blockCheck]
  split
  case isFalse => rfl
  rename_i size
  simp only [Bool.and_eq_true,decide_eq_true_eq] at size
  split
  case h_2 => rfl
  rename_i slots has
  rcases visited Prod.fst _ _ (op_ok fs slots) (b.ops.zipIdx b.params.length)
      (none,()) rfl with fail | ⟨pass,ops⟩
  · rw [fail]; rfl
  rw [pass]
  rcases visited Prod.fst _ _ (edge_ok f slots i b) b.exit.edges
      (none,s.2.1,s.2.2.1,s.2.2.2 + slots.size) rfl with fail | ⟨pass,edges⟩
  · rw [fail]
    cases b.exit <;> simp only <;> first | rfl | split <;> rfl
  rw [pass]
  have enough : ExitTyped f slots b.exit → BlockTyped fs f b :=
    fun x => ⟨size.2, slots, has, ops, x, edges⟩
  cases he : b.exit <;> rw [he] at enough
  all_goals
    simp only
    repeat' first | rfl | split
    refine ⟨rfl, enough ?_⟩
    simp only [ExitTyped,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true] at *
    all_goals trivial

theorem typed {fs : Array Signature} {f : Func} (ok : validFn fs f = true) :
    0 < f.blocks.size ∧ f.blocks.size ≤ maxBlocks ∧
    ∀ (i : Nat) (b : Block), f.blocks[i]? = some b → BlockTyped fs f b := by
  rw [valid_eq] at ok
  split at ok
  case isFalse => contradiction
  rename_i size
  simp only [Bool.and_eq_true,decide_eq_true_eq] at size
  rcases visited Prod.fst _ (fun t => BlockTyped fs f t.1) (block_ok fs f)
      f.blocks.toList.zipIdx (initial f) rfl with fail | ⟨_,all⟩
  · simp [checked,fail] at ok
  refine ⟨size.1,size.2,fun i b h => all (b,i) ?_⟩
  simpa [List.mk_mem_zipIdx_iff_getElem?] using h

theorem wired {fs : Array Signature} {f : Func} (ok : validFn fs f = true) : WellWired f := by
  intro i b h
  obtain ⟨_,slots,_,_,ex,edges⟩ := (typed ok).2.2 _ _ h
  constructor
  · unfold Distinct
    cases he : b.exit <;> rw [he] at ex <;> simp only [ExitTyped] at ex
    all_goals first | trivial | exact ex.1 | exact ex.2
  · intro e he
    obtain ⟨nz,t,ht,hargs⟩ := edges _ he
    exact ⟨nz,t,ht,(Support.mapM_some_index hargs).1⟩

/-- Data propagated by a successful validation loop. -/
private theorem invariant {α : Type}
    (step : α → Check → Id (ForInStep Check))
    (inv : Array Bool → Prop) (p : α → Prop)
    (xs : List α) (s : Check) (start : inv s.2.1)
    (ok : ∀ x ∈ xs, ∀ t, inv t.2.1 →
      match (step x t).run with
      | .done d => d.1 = some false
      | .yield y => inv y.2.1 ∧ p x) :
    let out := (forIn xs s step).run
    out.1 = some false ∨ (inv out.2.1 ∧ ∀ x ∈ xs, p x) := by
  induction xs generalizing s with
  | nil => exact .inr ⟨start,by simp⟩
  | cons x xs ih =>
    have h := ok x (.head _) s start
    simp only [Id.run,List.forIn_cons,bind,pure] at h ⊢
    cases he : step x s with
    | done d => exact .inl (by simpa [he] using h)
    | yield y =>
      rw [he] at h
      rcases ih y h.1 (fun _ m => ok _ (.tail _ m)) with bad|⟨pass,hxs⟩
      · exact .inl bad
      · exact .inr ⟨pass, by simp [h.2]; exact hxs⟩

private def reached (f : Func) (a : Array Bool) : Prop :=
  ∀ d, d ≠ 0 → a[d]? = some true → (predecessors f)[d]?.getD [] ≠ []

private theorem mark {f : Func} (ok : WellWired f)
    {i : Nat} {b : Block} (at_ : f.blocks[i]? = some b)
    {e : Edge} (he : e ∈ b.exit.edges) {a : Array Bool} (h : reached f a) :
    reached f (a.set! e.dest true) := by
  intro d nz hd
  by_cases eq : e.dest = d
  · subst d
    obtain ⟨distinct,typed⟩ := ok i b at_
    obtain ⟨_,t,found,_⟩ := typed e he
    have rows := incoming at_ distinct he (Array.getElem?_eq_some_iff.mp found).choose
    intro empty
    rw [empty] at rows
    contradiction
  · apply h _ nz
    simpa [Array.set!,Array.getElem?_setIfInBounds,eq] using hd

private theorem marked {f : Func} (ok : WellWired f) (slots : Array Kind)
    {i : Nat} {b : Block} (at_ : f.blocks[i]? = some b)
    (e : Edge) (he : e ∈ b.exit.edges) (s : Check) (h : reached f s.2.1) :
    match (edgeStep f i b slots e s).run with
    | .done d => d.1 = some false
    | .yield y => reached f y.2.1 ∧ True := by
  have hit := mark ok at_ he h
  generalize result : (edgeStep f i b slots e s).run = v
  simp only [edgeStep,Id.run] at result
  split at result <;> repeat' split at result
  all_goals subst v; first | rfl | exact ⟨hit,trivial⟩

private theorem reached_block {fs : Array Signature} {f : Func} (ok : validFn fs f = true)
    (v : Block × Nat) (hv : v ∈ f.blocks.toList.zipIdx) (s : Check) (inv : reached f s.2.1) :
    match (blockCheck fs f v s).run with
    | .done d => d.1 = some false
    | .yield y => reached f y.2.1 ∧
        (v.2 ≠ 0 → (predecessors f)[v.2]?.getD [] ≠ []) := by
  rcases v with ⟨b,i⟩
  have at_ : f.blocks[i]? = some b := by simpa [List.mk_mem_zipIdx_iff_getElem?] using hv
  generalize result : (blockCheck fs f (b,i) s).run = v
  simp only [blockCheck] at result
  split at result
  case isFalse => subst v; rfl
  rename_i h
  have direct := eq_of_beq (Bool.and_eq_true_iff.mp h).1
  split at result
  case h_2 => subst v; rfl
  rename_i slots hs
  rcases visited Prod.fst _ _ (op_ok fs slots) (b.ops.zipIdx b.params.length)
      (none,()) rfl with fail | ⟨pass,_⟩
  · rw [fail] at result; subst v; rfl
  rw [pass] at result
  have kept := invariant _ (reached f) (fun _ => True) b.exit.edges
    (none,s.2.1,s.2.2.1,s.2.2.2 + slots.size) inv (marked (wired ok) slots at_)
  rcases visited Prod.fst _ _ (edge_ok f slots i b) b.exit.edges
      (none,s.2.1,s.2.2.1,s.2.2.2 + slots.size) rfl with fail | ⟨pass,_⟩
  · rw [fail] at result
    cases he : b.exit <;> rw [he] at result <;> simp only at result <;> try split at result
    all_goals subst v; rfl
  have steady := (kept.resolve_left (by rw [pass]; simp)).1
  rw [pass] at result
  cases he : b.exit <;> rw [he] at result steady <;> simp only at result
  all_goals repeat' split at result
  all_goals subst v; first | rfl | exact ⟨steady,fun nz => inv i nz direct⟩

theorem nonempty {fs : Array Signature} {f : Func} (ok : validFn fs f = true)
    {i : Nat} {b : Block} (at_ : f.blocks[i]? = some b) (nz : i ≠ 0) :
    (predecessors f)[i]?.getD [] ≠ [] := by
  have start : reached f (initial f).2.1 := by
    intro j pos hit
    simp only [initial,Array.getElem?_append,show (#[true]).size = 1 from rfl,
      Array.getElem?_replicate] at hit
    split at hit
    · omega
    split at hit <;> contradiction
  have loop := invariant _ (reached f) (fun v => v.2 ≠ 0 → (predecessors f)[v.2]?.getD [] ≠ [])
    f.blocks.toList.zipIdx (initial f) start (reached_block ok)
  rcases loop with fail|⟨_,all⟩
  · rw [valid_eq] at ok
    simp [checked,fail] at ok
  exact all (b,i) (by simpa [List.mk_mem_zipIdx_iff_getElem?] using at_) nz
end VastitasOracle.FlowWires
