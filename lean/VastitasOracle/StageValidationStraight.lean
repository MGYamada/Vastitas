import VastitasOracle.StageValidation
import VastitasOracle.ExactFold
import VastitasOracle.FlowRefinement
import VastitasOracle.IndexedEvaluation
import VastitasKernel.MidIR.StraightLine

set_option autoImplicit false

/-! Core-to-Opt validation of straight-line functions (#752).

The kernel's validator `VastitasKernel.MidIR.StraightLine.validateWith` walks a
Core body in evaluation order and matches each instruction of a one-block
optimization function. Its witness lists the SSA slot of each let binding. The
walk matches a call as the call of the target that a resolver selects for the
callee's Core symbol. For every witness, acceptance implies that each value of
the block for an argument list is a Core value of the function, when the
resolver answers only with values of the Core call. The block and the Core
module read the same finite tables. `VastitasOracle.CompositionStraight`
discharges these premises for every module that is published. -/
namespace VastitasOracle.StageValidation
open VastitasKernel VastitasKernel.MidIR VastitasKernel.Indexed
open VastitasKernel.Indexed.Core.Semantics

/-- Read a slot of the first block from the values defined so far. -/
def readSlot (vals : List Value) (r : Ref) : Option Value := if r.block = 0 then vals[r.slot]? else none

/-- Run the instructions of one block in order with a call resolver, each
appending its value as the next slot. -/
def straightWith {p : Phase} (env : Environment) (call : Evaluation.Resolver) :
    List (Op p) → List Value → Option (List Value)
  | [], vals => some vals
  | op :: rest, vals => do
    let xs ← op.args.mapM (readSlot vals)
    let v ← Evaluation.denote env op.code xs call
    straightWith env call rest (vals ++ [v])

private def Rep (F : Std.HashMap Ref Value) (vals : List Value) : Prop := ∀ r, F[r]? = readSlot vals r

private theorem rep_empty : Rep ∅ [] := by
  intro r; simp [readSlot]

private theorem rep_insert {F : Std.HashMap Ref Value} {vals : List Value} (h : Rep F vals) (v : Value) :
    Rep (F.insert ⟨0, vals.length⟩ v) (vals ++ [v]) := by
  intro ⟨blk, k⟩
  rw [Std.HashMap.getElem?_insert, h]
  by_cases e : (⟨0, vals.length⟩ : Ref) = ⟨blk, k⟩
  · cases e; simp [readSlot]
  · have ne : ((⟨0, vals.length⟩ : Ref) == ⟨blk, k⟩) = false := by simpa using e
    rw [ne]
    simp only [readSlot, Bool.false_eq_true, ite_false]
    split
    · rename_i b0
      subst b0
      have : k ≠ vals.length := fun h => e (by subst h; rfl)
      rw [List.getElem?_append]
      split
      · rfl
      · rename_i ge
        rw [List.getElem?_eq_none (by simp; omega : [v].length ≤ k - vals.length),
          List.getElem?_eq_none (by omega : vals.length ≤ k)]
    · rfl

private theorem args_loop (xs : List Value) : ∀ (vals : List Value) (F : Std.HashMap Ref Value),
    Rep F vals → ∃ F', (forIn (xs.zipIdx vals.length) F fun x s =>
      some (ForInStep.yield (s.insert ⟨0, x.2⟩ x.1))) = some F' ∧ Rep F' (vals ++ xs) := by
  induction xs with
  | nil => intro vals F h; exact ⟨F, rfl, by rw [List.append_nil]; exact h⟩
  | cons x xs ih =>
    intro vals F h
    simp only [List.zipIdx_cons, List.forIn_cons]
    obtain ⟨F', e, r⟩ := ih (vals ++ [x]) _ (rep_insert h x)
    refine ⟨F', ?_, by simpa using r⟩
    simpa using e

private theorem ops_loop {p : Phase} (env : Environment) (call : Evaluation.Resolver) (P : Nat) {β : Type}
    (body : Op p × Nat → Std.HashMap Ref Value → Option (ForInStep (Std.HashMap Ref Value)))
    (hb : ∀ op i F, body (op, i) F = (op.args.mapM (F[·]?)).bind fun vs =>
      (Evaluation.denote env op.code vs call).bind fun v => some (.yield (F.insert ⟨0, P + i⟩ v)))
    (k : Std.HashMap Ref Value → Option β) (k' : List Value → Option β)
    (hk : ∀ F vals, Rep F vals → k F = k' vals) (ops : List (Op p)) :
    ∀ (n : Nat) (F : Std.HashMap Ref Value) (vals : List Value), Rep F vals → vals.length = P + n →
      (forIn (ops.zipIdx n) F body).bind k = (straightWith env call ops vals).bind k' := by
  induction ops with
  | nil => intro n F vals h _; exact hk F vals h
  | cons op ops ih =>
    intro n F vals h len
    have reads : (fun r => F[r]?) = readSlot vals := funext h
    simp only [List.zipIdx_cons, List.forIn_cons, hb, straightWith, reads, Option.bind_eq_bind]
    cases op.args.mapM (readSlot vals) with
    | none => rfl
    | some xs =>
      simp only [Option.bind_some]
      cases Evaluation.denote env op.code xs call with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        rw [← len]
        exact ih (n + 1) _ _ (rep_insert h v) (by simp; omega)

/-- A one-block function that returns a slot of its block runs its
instructions in order on the arguments, with calls answered by the resolver. -/
theorem run_block {p : Phase} (env : Environment) (call : Evaluation.Resolver) (g : MidIR.Function p)
    (b : Block p) (tok : Token) (r : Nat) (hb : g.blocks = #[b]) (ht : b.term = .ret tok ⟨0, r⟩)
    (args : List Value) :
    MidIR.runWith env g call args =
      if args.length = b.params.size then (straightWith env call b.ops.toList args).bind (·[r]?) else none := by
  rw [← MidIR.checked_runWith]
  simp only [Evaluation.runWith, hb, Array.map_singleton, HostRun.runGraph_accept]
  rw [show Evaluation.graphSteps #[Evaluation.observeBlock call env b] = 0 + 1 by
    simp [Evaluation.graphSteps, Evaluation.observeBlock, ht, Terminator.back?], HostRun.go]
  simp only [HostRun.blockValues, Option.bind_assoc, Evaluation.observeBlock, ht, Array.getElem?_singleton, ite_true, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Array.toList_map, List.zipIdx_map, List.forIn_map]
  by_cases len : args.length = b.params.size
  · simp only [len, beq_self_eq_true, guard, Option.pure_def, Option.bind_some, ↓reduceIte]
    obtain ⟨F, loop, rep⟩ := args_loop args [] ∅ rep_empty
    simp only [List.length_nil] at loop
    rw [loop, Option.bind_some, List.nil_append] at *
    exact ops_loop env call b.params.size _ (fun _ _ _ => rfl) _ _ (fun F vals h => by rw [h, Option.bind_map]; exact Option.bind_fun_some _)
      b.ops.toList 0 F args rep (by simp [len])
  · simp [len, guard]

/-! ## Runs of consecutive instructions -/

theorem straight_append (env : Environment) (call : Evaluation.Resolver) (p q : List (Op .optimization))
    (vals : List Value) :
    straightWith env call (p ++ q) vals = (straightWith env call p vals).bind (straightWith env call q) := by
  induction p generalizing vals with
  | nil => rfl
  | cons op p ih =>
    simp only [List.cons_append, straightWith, Option.bind_eq_bind]
    cases op.args.mapM (readSlot vals) with
    | none => rfl
    | some xs =>
      simp only [Option.bind_some]
      cases Evaluation.denote env op.code xs call with
      | none => rfl
      | some v => simpa using ih (vals ++ [v])

theorem straight_extends (env : Environment) (call : Evaluation.Resolver) (p : List (Op .optimization))
    (vals vals' : List Value) (h : straightWith env call p vals = some vals') :
    ∃ ext, vals' = vals ++ ext ∧ ext.length = p.length := by
  induction p generalizing vals with
  | nil => cases h; exact ⟨[], by simp, rfl⟩
  | cons op p ih =>
    simp only [straightWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xs, _, v, _, rest⟩ := h
    obtain ⟨ext, rfl, len⟩ := ih _ rest
    exact ⟨v :: ext, by simp, by simp [len]⟩

/-- Read a slot defined before a later run of instructions. -/
theorem straight_keeps (env : Environment) (call : Evaluation.Resolver) {p : List (Op .optimization)}
    {vals vals' : List Value} (h : straightWith env call p vals = some vals') {k : Nat} {v : Value}
    (read : vals[k]? = some v) : vals'[k]? = some v := by
  obtain ⟨ext, rfl, _⟩ := straight_extends env call p vals vals' h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1, read]

/-- One instruction whose operands are slots of the first block. -/
theorem straight_one (env : Environment) (call : Evaluation.Resolver) (code : Opcode .optimization)
    (refs : List Nat) (vals vals' : List Value)
    (h : straightWith env call [⟨code, refs.map (⟨0, ·⟩)⟩] vals = some vals') :
    ∃ xs v, refs.mapM (vals[·]?) = some xs ∧ Evaluation.denote env code xs call = some v ∧
      vals'[vals.length]? = some v := by
  simp only [straightWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨xs, reads, v, value, done⟩ := h
  cases Option.some.inj done
  refine ⟨xs, v, ?_, value, by simp⟩
  rw [← reads, List.mapM_map]
  rfl

/-- The context binds symbols to defined slots that hold their values. -/
def Agree (ctx : List (Nat × Nat)) (values : Values) (vals : List Value) : Prop :=
  ∀ x k, ctx.lookup x = some k → ∃ v, vals[k]? = some v ∧ values x = some v

theorem Agree.extend {ctx : List (Nat × Nat)} {values : Values} {vals vals' : List Value}
    (h : Agree ctx values vals) (env : Environment) (call : Evaluation.Resolver) {p : List (Op .optimization)}
    (run : straightWith env call p vals = some vals') : Agree ctx values vals' := by
  intro x k found
  obtain ⟨v, read, value⟩ := h x k found
  exact ⟨v, straight_keeps env call run read, value⟩

/-- The slots of symbols hold the values of the symbols. -/
theorem Agree.reads {ctx : List (Nat × Nat)} {values : Values} {vals : List Value} (h : Agree ctx values vals) :
    ∀ {symbols refs : List Nat} {xs : List Value}, symbols.mapM (fun x => ctx.lookup x) = some refs →
      refs.mapM (vals[·]?) = some xs → symbols.mapM values = some xs
  | [], refs, xs, places, reads => by
    cases places; exact reads
  | x :: symbols, refs, xs, places, reads => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at places
    obtain ⟨k, found, rest, others, rfl⟩ := places
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at reads
    obtain ⟨v, read, vs, more, rfl⟩ := reads
    obtain ⟨v', read', value⟩ := h x k found
    cases Option.some.inj (read.symm.trans read')
    simp [List.mapM_cons, value, h.reads others more]

/-! ## Instructions and Core operators -/

private theorem compare_sound (op : BinaryOp) (k : Comparison)
    (hk : (op, k) ∈ [(.eq, .eq), (.ne, .ne), (.lt, .lt), (.le, .le), (.gt, .gt), (.ge, .ge)])
    (t : VastitasKernel.MidIR.Ty) (a b v : Value) (h : Evaluation.compareValues k t a b = some v) :
    evalBinary op a b = some v := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  cases t <;> cases a <;> cases b <;> simp [Evaluation.compareValues] at h
  all_goals
    first
    | (rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;>
        simp_all [evalBinary, evalNatBinary, evalIntBinary, evalRealBinary, Comparison.numbers, Comparison.reals,
          Comparison.equality])
  all_goals
    first
    | (rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all)
    | (simp only [guard] at h
       split at h
       next c => obtain ⟨rfl, rfl⟩ := c; simp_all [bne]
       next => simp [failure] at h)

/-- An instruction the binary builder selects has the Core operator's value
wherever it has one. -/
theorem binary_sound (env : Environment) {op : BinaryOp} {lt rt : Core.DataType}
    {code : Opcode .optimization} (hc : binaryCode op lt rt = some code) {call : Evaluation.Resolver}
    {a b v : Value} (h : Evaluation.denote env code [a, b] call = some v) : evalBinary op a b = some v := by
  cases op <;> simp only [binaryCode, Option.map_eq_some_iff] at hc
  case complex f =>
    cases hc
    simp only [Evaluation.denote, Evaluation.realResult] at h
    cases a <;> (try simp only [reduceCtorEq] at h) <;> cases b <;> simp only [reduceCtorEq, guard] at h
    split at h
    next equal =>
      simp only [Bool.and_eq_true, beq_iff_eq] at equal
      obtain ⟨rfl, rfl⟩ := equal
      simp only [evalBinary, beq_self_eq_true, ↓reduceIte, evalRealBinary]
      exact h
    next => cases h
  case push =>
    cases hc
    cases a <;> (try simp [Evaluation.denote, Evaluation.vecValue] at h) <;> cases b <;> simp at h
    simp [evalBinary, ← h]
  case item =>
    cases hc
    cases a <;> (try simp [Evaluation.denote, Evaluation.vecValue] at h) <;> cases b <;> simp at h
    rename_i items index
    subst h
    simp only [evalBinary]
    by_cases negative : index < 0
    · simp [negative]
    · simp only [negative, ↓reduceIte]
      cases items[index.toNat]? <;> rfl
  case boundary =>
    cases hc
    cases a <;> (try simp [Evaluation.denote, Evaluation.textValue] at h) <;> cases b <;> simp at h
    simp [evalBinary, ← h]
  case and =>
    cases hc
    cases a <;> (try simp [Evaluation.denote] at h) <;> cases b <;> simp at h
    simp [evalBinary, ← h]
  case or =>
    cases hc
    cases a <;> (try simp [Evaluation.denote] at h) <;> cases b <;> simp at h
    simp [evalBinary, ← h]
  all_goals
    first
    | (obtain ⟨t, _, rfl⟩ := hc
       exact compare_sound _ _ (by simp) t a b v h)
    | (split at hc
       next f g =>
         by_cases same : f = g <;> simp [guard, failure, same, Arithmetic.ofCore] at hc
         subst same hc
         simp only [Evaluation.denote, Evaluation.realResult] at h
         cases a <;> (try simp only [reduceCtorEq] at h) <;> cases b <;> simp only [reduceCtorEq, guard] at h
         split at h
         next equal =>
           simp only [Bool.and_eq_true, beq_iff_eq] at equal
           obtain ⟨rfl, rfl⟩ := equal
           simp only [evalBinary, beq_self_eq_true, ↓reduceIte, evalRealBinary]
           exact h
         next => cases h
       rw [Option.map_eq_some_iff] at hc
       obtain ⟨x, hx, rfl⟩ := hc
       simp only [ExactOp.binary, Arithmetic.ofCore, Option.bind_eq_bind, Option.bind_some] at hx
       split at hx <;> simp [guard, failure] at hx <;> subst hx <;>
         cases a <;> (try simp [Evaluation.denote, Evaluation.exactValue] at h) <;> cases b <;> simp at h <;>
         simp [evalBinary, evalNatBinary, evalIntBinary, ← h] <;> rfl)

/-! ## Soundness of the walk -/

/-- The Core module has the table that an instruction reads. -/
def Shared (env : Environment) (m : Core.Module) : Opcode .optimization → Prop
  | .lookupTag site => MidIR.lookupValue env site = MidIR.lookupValue m.declarations.indexed site
  | _ => True

open IndexedEvaluation (Evaluates)

/-- A successful walk consumed the instructions `pre`. Whenever they run on
values that agree with the context, the returned slot holds a Core value of
the term. -/
def WalkSound (env : Environment) (call : Evaluation.Resolver) (m : Core.Module) (ctx : List (Nat × Nat))
    (t : Core.Term) (s : StraightLine.State) (slot : Nat) (s' : StraightLine.State) : Prop :=
  ∃ pre, s.ops = pre ++ s'.ops ∧ s'.next = s.next + pre.length ∧
    ∀ (values : Values) (vals vals' : List Value), vals.length = s.next → Agree ctx values vals →
      straightWith env call pre vals = some vals' → ∃ v, vals'[slot]? = some v ∧ Evaluates m values t v

/-- A successful walk of arguments consumed the instructions `pre`. Whenever
they run on values that agree with the context, the returned slots hold Core
values of the arguments. -/
def ArgsSound (env : Environment) (call : Evaluation.Resolver) (m : Core.Module) (ctx : List (Nat × Nat))
    (ts : List Core.Term) (s : StraightLine.State) (slots : List Nat) (s' : StraightLine.State) : Prop :=
  ∃ pre, s.ops = pre ++ s'.ops ∧ s'.next = s.next + pre.length ∧
    ∀ (values : Values) (vals vals' : List Value), vals.length = s.next → Agree ctx values vals →
      straightWith env call pre vals = some vals' →
        ∃ xs, slots.mapM (vals'[·]?) = some xs ∧ IndexedEvaluation.ArgumentsEvaluate m values ts xs

/-- A Core call of a symbol on an argument list returns a value. -/
def CoreCall (m : Core.Module) (id : Nat) (xs : List Value) (v : Value) : Prop :=
  ∃ fn act, m.functions.find? (fun f => f.id == id) = some fn ∧ bindArguments fn.parameters xs = some act ∧
    Evaluates m act fn.body v

/-- The callee contracts of the walk: the resolver answers the call of the
target that `resolve` selects for a Core symbol only with values of the Core
call of that symbol. -/
def CallsSound (m : Core.Module) (resolve : Nat → Option CallTarget) (call : Evaluation.Resolver) : Prop :=
  ∀ id t, resolve id = some t → ∀ xs v, call t xs = some v → CoreCall m id xs v

theorem calls_none (m : Core.Module) (call : Evaluation.Resolver) : CallsSound m (fun _ => none) call :=
  fun _ _ h => by cases h

private theorem WalkSound.rest {env : Environment} {call : Evaluation.Resolver} {m : Core.Module}
    {ctx : List (Nat × Nat)} {t : Core.Term} {s s' : StraightLine.State} {slot : Nat}
    (h : WalkSound env call m ctx t s slot s') (shared : ∀ op ∈ s.ops, Shared env m op.code) :
    ∀ op ∈ s'.ops, Shared env m op.code := by
  obtain ⟨pre, ops, -⟩ := h
  exact fun op mem => shared op (ops ▸ List.mem_append_right pre mem)

theorem expect_some {code : Opcode .optimization} {refs : List Nat} {s s' : StraightLine.State}
    {slot : Nat} (h : StraightLine.expect code refs s = some (slot, s')) :
    s.ops = ⟨code, refs.map (⟨0, ·⟩)⟩ :: s'.ops ∧ slot = s.next ∧ s'.next = s.next + 1 ∧
      s'.lets = s.lets := by
  unfold StraightLine.expect at h
  split at h
  · rename_i op rest ops
    split at h
    · rename_i same
      cases h
      exact ⟨by rw [ops, same], rfl, rfl, rfl⟩
    · cases h
  · cases h

private theorem sound_nullary (env : Environment) (call : Evaluation.Resolver) (m : Core.Module)
    {ctx : List (Nat × Nat)} {t : Core.Term}
    {code : Opcode .optimization} {s s' : StraightLine.State} {slot : Nat}
    (h : StraightLine.expect code [] s = some (slot, s'))
    (meaning : ∀ values v, Evaluation.denote env code [] call = some v → Evaluates m values t v) :
    WalkSound env call m ctx t s slot s' := by
  obtain ⟨ops, rfl, next, _⟩ := expect_some h
  refine ⟨[⟨code, ([] : List Nat).map (⟨0, ·⟩)⟩], ops, by rw [next]; rfl,
    fun values vals vals' len _ run => ?_⟩
  obtain ⟨xs, v, reads, value, read⟩ := straight_one env call code [] vals vals' run
  cases reads
  exact ⟨v, len ▸ read, meaning values v value⟩

private theorem sound_unary (env : Environment) (call : Evaluation.Resolver) (m : Core.Module)
    {ctx : List (Nat × Nat)} {t arg : Core.Term}
    {code : Opcode .optimization} {s s₁ s' : StraightLine.State} {a slot : Nat}
    (first : WalkSound env call m ctx arg s a s₁) (h : StraightLine.expect code [a] s₁ = some (slot, s'))
    (meaning : ∀ values x v, Evaluates m values arg x →
      Evaluation.denote env code [x] call = some v → Evaluates m values t v) :
    WalkSound env call m ctx t s slot s' := by
  obtain ⟨pre, ops₁, next₁, sem⟩ := first
  obtain ⟨ops, rfl, next, _⟩ := expect_some h
  refine ⟨pre ++ [⟨code, [a].map (⟨0, ·⟩)⟩], by rw [ops₁, ops]; simp, by rw [next, next₁]; simp; omega,
    fun values vals vals' len agree run => ?_⟩
  rw [straight_append env call, Option.bind_eq_some_iff] at run
  obtain ⟨vals₁, run₁, run₂⟩ := run
  obtain ⟨x, read₁, eval₁⟩ := sem values vals vals₁ len agree run₁
  obtain ⟨xs, v, reads, value, read⟩ := straight_one env call code [a] vals₁ vals' run₂
  simp only [List.mapM_cons, List.mapM_nil, read₁, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq] at reads
  subst reads
  obtain ⟨ext, rfl, ext_len⟩ := straight_extends env call pre vals vals₁ run₁
  exact ⟨v, by rw [← read]; congr 1; simp; omega, meaning values x v eval₁ value⟩

private theorem sound_binary (env : Environment) (call : Evaluation.Resolver) (m : Core.Module) {ctx : List (Nat × Nat)}
    {t l r : Core.Term} {code : Opcode .optimization} {s s₁ s₂ s' : StraightLine.State} {a b slot : Nat}
    (left : WalkSound env call m ctx l s a s₁) (right : WalkSound env call m ctx r s₁ b s₂)
    (h : StraightLine.expect code [a, b] s₂ = some (slot, s'))
    (meaning : ∀ values x y v, Evaluates m values l x → Evaluates m values r y →
      Evaluation.denote env code [x, y] call = some v → Evaluates m values t v) :
    WalkSound env call m ctx t s slot s' := by
  obtain ⟨pre₁, ops₁, next₁, sem₁⟩ := left
  obtain ⟨pre₂, ops₂, next₂, sem₂⟩ := right
  obtain ⟨ops, rfl, next, _⟩ := expect_some h
  refine ⟨pre₁ ++ pre₂ ++ [⟨code, [a, b].map (⟨0, ·⟩)⟩], by rw [ops₁, ops₂, ops]; simp,
    by rw [next, next₂, next₁]; simp; omega, fun values vals vals' len agree run => ?_⟩
  rw [straight_append env call, straight_append env call, Option.bind_eq_some_iff] at run
  obtain ⟨vals₂, run₁₂, run₃⟩ := run
  rw [Option.bind_eq_some_iff] at run₁₂
  obtain ⟨vals₁, run₁, run₂⟩ := run₁₂
  obtain ⟨ext₁, rfl, len₁⟩ := straight_extends env call pre₁ vals vals₁ run₁
  obtain ⟨x, read₁, eval₁⟩ := sem₁ values vals _ len agree run₁
  obtain ⟨y, read₂, eval₂⟩ := sem₂ values _ vals₂ (by simp; omega) (agree.extend env call run₁) run₂
  obtain ⟨xs, v, reads, value, read⟩ := straight_one env call code [a, b] vals₂ vals' run₃
  simp only [List.mapM_cons, List.mapM_nil, straight_keeps env call run₂ read₁, read₂, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Option.some.injEq] at reads
  subst reads
  obtain ⟨ext₂, rfl, len₂⟩ := straight_extends env call pre₂ _ vals₂ run₂
  exact ⟨v, by rw [← read]; congr 1; simp; omega, meaning values x y v eval₁ eval₂ value⟩

mutual
/-- Every successful walk is sound relative to the callee contracts. -/
theorem walk_sound (env : Environment) (call : Evaluation.Resolver) (m : Core.Module)
    (resolve : Nat → Option CallTarget) (calls : CallsSound m resolve call) :
    ∀ (t : Core.Term) (ctx : List (Nat × Nat)) (s : StraightLine.State) (slot : Nat) (s' : StraightLine.State),
    StraightLine.walk resolve ctx t s = some (slot, s') → (∀ op ∈ s.ops, Shared env m op.code) →
      WalkSound env call m ctx t s slot s'
  | .natural n, _, _, _, _, h, _ => sound_nullary env call m h fun _ v hv => by
      simp [Evaluation.denote] at hv; subst hv; exact IndexedEvaluation.natural ..
  | .integer n, _, _, _, _, h, _ => sound_nullary env call m h fun _ v hv => by
      simp [Evaluation.denote] at hv; subst hv; exact IndexedEvaluation.integer ..
  | .boolean b, _, _, _, _, h, _ => sound_nullary env call m h fun _ v hv => by
      simp [Evaluation.denote] at hv; subst hv; exact IndexedEvaluation.boolean ..
  | .variable x _, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨k, found, rfl, rfl⟩ := h
      refine ⟨[], by simp, by simp, fun values vals vals' _ agree run => ?_⟩
      cases run
      obtain ⟨v, read, value⟩ := agree x k found
      exact ⟨v, read, IndexedEvaluation.variable_value value⟩
  | .scope body, ctx, s, slot, s', h, shared => by
      obtain ⟨pre, ops, next, sem⟩ := walk_sound env call m resolve calls body ctx s slot s' h shared
      refine ⟨pre, ops, next, fun values vals vals' len agree run => ?_⟩
      obtain ⟨v, read, e⟩ := sem values vals vals' len agree run
      exact ⟨v, read, IndexedEvaluation.scope e⟩
  | .ascribe ty body, ctx, s, slot, s', h, shared => by
      obtain ⟨pre, ops, next, sem⟩ := walk_sound env call m resolve calls body ctx s slot s' h shared
      refine ⟨pre, ops, next, fun values vals vals' len agree run => ?_⟩
      obtain ⟨v, read, e⟩ := sem values vals vals' len agree run
      exact ⟨v, read, IndexedEvaluation.ascribe ty e⟩
  | .letE x rhs body, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨r, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h₂
      have first := walk_sound env call m resolve calls rhs ctx s r s₁ h₁ shared
      obtain ⟨pre₂, ops₂, next₂, sem₂⟩ :=
        walk_sound env call m resolve calls body ((x, r) :: ctx) _ slot s' h₂ (first.rest shared)
      obtain ⟨pre₁, ops₁, next₁, sem₁⟩ := first
      refine ⟨pre₁ ++ pre₂, by rw [ops₁, ops₂]; simp, by rw [next₂, next₁]; simp; omega,
        fun values vals vals' len agree run => ?_⟩
      rw [straight_append env call, Option.bind_eq_some_iff] at run
      obtain ⟨vals₁, run₁, run₂⟩ := run
      obtain ⟨vr, read, er⟩ := sem₁ values vals vals₁ len agree run₁
      obtain ⟨ext, rfl, elen⟩ := straight_extends env call pre₁ vals vals₁ run₁
      have agree₁ : Agree ((x, r) :: ctx) (bindValue values x vr) (vals ++ ext) := by
        intro y k found
        by_cases e : y = x
        · subst e
          simp [List.lookup] at found
          subst found
          exact ⟨vr, read, by simp [bindValue]⟩
        · have ne : (y == x) = false := by simpa using e
          simp only [List.lookup, ne] at found
          obtain ⟨v, rv, vv⟩ := (agree.extend env call run₁) y k found
          exact ⟨v, rv, by simp [bindValue, e, vv]⟩
      obtain ⟨v, read', eb⟩ := sem₂ _ _ vals' (by simp; omega) agree₁ run₂
      exact ⟨v, read', IndexedEvaluation.letE er eb⟩
  | .unary .not arg _, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h₂
      exact sound_unary env call m (walk_sound env call m resolve calls arg ctx s a s₁ h₁ shared) h₂ fun values x v ex hv => by
        cases x <;> simp [Evaluation.denote] at hv
        subst hv; exact IndexedEvaluation.unary ex rfl
  | .unary .neg arg ann, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk] at h
      split at h
      · rename_i l _
        exact sound_nullary env call m h fun values v hv => by
          simp [Evaluation.denote] at hv
          subst hv
          obtain ⟨l, eq⟩ := l
          change Evaluates m values (.unary .neg arg ann) (.integer l.value)
          rw [eq]
          cases l with
          | integer n => exact IndexedEvaluation.integer ..
          | negated n => exact IndexedEvaluation.unary (IndexedEvaluation.integer ..) rfl
      · simp only [Option.bind_eq_bind] at h
        obtain ⟨⟨a, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h₂
        exact sound_unary env call m (walk_sound env call m resolve calls arg ctx s a s₁ h₁ shared) h₂
          fun values x v ex hv => by
          cases x <;> simp [Evaluation.denote, Evaluation.exactValue] at hv
          subst hv; exact IndexedEvaluation.unary ex rfl
  | .pair e l r, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h'⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h'
      obtain ⟨⟨b, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp h'
      dsimp only at h₃
      have first := walk_sound env call m resolve calls l ctx s a s₁ h₁ shared
      exact sound_binary env call m first
        (walk_sound env call m resolve calls r ctx s₁ b s₂ h₂ (first.rest shared)) h₃
        fun values x y v ex ey hv => IndexedEvaluation.pair ex ey hv
  | .project e first arg, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h₂
      exact sound_unary env call m (walk_sound env call m resolve calls arg ctx s a s₁ h₁ shared) h₂
        fun values x v ex hv => IndexedEvaluation.project ex hv
  | .natToInt arg, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h₂
      exact sound_unary env call m (walk_sound env call m resolve calls arg ctx s a s₁ h₁ shared) h₂ fun values x v ex hv => by
        cases x <;> simp [Evaluation.denote, Evaluation.exactValue] at hv
        subst hv; exact IndexedEvaluation.natToInt ex
  | .binary op l r ann, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk] at h
      split at h
      · rename_i b folded
        exact sound_nullary env call m h fun values v hv => by
          simp [Evaluation.denote] at hv
          subst hv
          exact ExactFold.literal_comparison_evaluates m values ann folded
      · simp only [Option.bind_eq_bind] at h
        obtain ⟨code, hc, h'⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨a, s₁⟩, h₁, h''⟩ := Option.bind_eq_some_iff.mp h'
        dsimp only at h''
        obtain ⟨⟨b, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp h''
        dsimp only at h₃
        have first := walk_sound env call m resolve calls l ctx s a s₁ h₁ shared
        exact sound_binary env call m first
          (walk_sound env call m resolve calls r ctx s₁ b s₂ h₂ (first.rest shared)) h₃
          fun values x y v ex ey hv => IndexedEvaluation.binary ex ey (binary_sound env hc hv)
  | .call id arguments [] _, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨t, ht, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨refs, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h'
      dsimp only at h₂
      obtain ⟨pre, ops₁, next₁, sem⟩ := args_sound env call m resolve calls arguments ctx s refs s₁ h₁ shared
      obtain ⟨ops, rfl, next, _⟩ := expect_some h₂
      refine ⟨pre ++ [⟨.call t, refs.map (⟨0, ·⟩)⟩], by rw [ops₁, ops]; simp, by rw [next, next₁]; simp; omega,
        fun values vals vals' len agree run => ?_⟩
      rw [straight_append env call, Option.bind_eq_some_iff] at run
      obtain ⟨vals₁, run₁, run₂⟩ := run
      obtain ⟨xs, reads, args⟩ := sem values vals vals₁ len agree run₁
      obtain ⟨xs', v, reads', value, read⟩ := straight_one env call (.call t) refs vals₁ vals' run₂
      rw [reads] at reads'
      cases reads'
      obtain ⟨fn, act, found, bound, body⟩ := calls id t ht xs v value
      obtain ⟨ext, rfl, ext_len⟩ := straight_extends env call pre vals vals₁ run₁
      exact ⟨v, by rw [← read]; congr 1; simp; omega, IndexedEvaluation.call found args bound body⟩
  | .finiteTag .., _, _, _, _, h, _ => sound_nullary env call m h fun _ v hv => by
      simp [Evaluation.denote] at hv; subst hv; exact IndexedEvaluation.finiteTag ..
  | .finiteLookup site symbols, ctx, s, slot, s', h, shared => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨refs, places, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ops, rfl, next, _⟩ := expect_some h
      refine ⟨[⟨.lookupTag site, refs.map (⟨0, ·⟩)⟩], ops, by rw [next]; rfl, fun values vals vals' len agree run => ?_⟩
      obtain ⟨xs, v, reads, value, read⟩ := straight_one env call (.lookupTag site) refs vals vals' run
      have tables : MidIR.lookupValue env site = MidIR.lookupValue m.declarations.indexed site :=
        shared ⟨.lookupTag site, refs.map (⟨0, ·⟩)⟩ (by simp [ops])
      refine ⟨v, len ▸ read, IndexedEvaluation.finiteLookup ?_⟩
      rw [← MidIR.lookup_from_core _ site values symbols xs (agree.reads places reads), ← tables, ← value]
      change MidIR.lookupValue env site xs = Evaluation.lookupValue env site xs
      rw [MidIR.lookupValue, Evaluation.lookupValue, MidIR.checked_lookupKey]
  | .unary (.scalar ..) .., _, _, _, _, h, _ | .real .., _, _, _, _, h, _ | .region .., _, _, _, _, h, _
  | .unary (.literal ..) .., _, _, _, _, h, _ | .unary (.widen _) .., _, _, _, _, h, _
  | .unary (.absent _) .., _, _, _, _, h, _ | .unary .present .., _, _, _, _, h, _
  | .unary .isPresent .., _, _, _, _, h, _ | .unary (.payload _) .., _, _, _, _, h, _
  | .unary (.emptyVec _) .., _, _, _, _, h, _ | .unary .length .., _, _, _, _, h, _
  | .unary (.encode _) .., _, _, _, _, h, _ | .unary (.decode _) .., _, _, _, _, h, _
  | .unary (.success _) .., _, _, _, _, h, _ | .unary (.failure _) .., _, _, _, _, h, _
  | .unary .isSuccess .., _, _, _, _, h, _ | .unary (.successValue ..) .., _, _, _, _, h, _
  | .unary (.failureValue ..) .., _, _, _, _, h, _ | .unary (.fault _) .., _, _, _, _, h, _
  | .unary .faultTag .., _, _, _, _, h, _ | .unary (.faultPart _) .., _, _, _, _, h, _
  | .unary (.text _) .., _, _, _, _, h, _ | .unary .byteLength .., _, _, _, _, h, _
  | .unary .scalarLength .., _, _, _, _, h, _
  | .unit, _, _, _, _, h, _ | .primitive .., _, _, _, _, h, _ | .call _ _ (_ :: _) _, _, _, _, _, h, _
  | .branch .., _, _, _, _, h, _ | .pack .., _, _, _, _, h, _ | .unpack .., _, _, _, _, h, _ => by
      simp [StraightLine.walk] at h

/-- Every successful walk of arguments is sound relative to the callee contracts. -/
theorem args_sound (env : Environment) (call : Evaluation.Resolver) (m : Core.Module)
    (resolve : Nat → Option CallTarget) (calls : CallsSound m resolve call) :
    ∀ (ts : List Core.Term) (ctx : List (Nat × Nat)) (s : StraightLine.State) (slots : List Nat)
      (s' : StraightLine.State),
    StraightLine.walkArgs resolve ctx ts s = some (slots, s') → (∀ op ∈ s.ops, Shared env m op.code) →
      ArgsSound env call m ctx ts s slots s'
  | [], ctx, s, slots, s', h, _ => by
      simp only [StraightLine.walkArgs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, by simp, fun values vals vals' _ _ run => by
        cases run; exact ⟨[], rfl, IndexedEvaluation.arguments_nil ..⟩⟩
  | t :: ts, ctx, s, slots, s', h, shared => by
      simp only [StraightLine.walkArgs, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨as, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp h'
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h₃
      obtain ⟨rfl, rfl⟩ := h₃
      have first := walk_sound env call m resolve calls t ctx s a s₁ h₁ shared
      obtain ⟨pre₂, ops₂, next₂, sem₂⟩ := args_sound env call m resolve calls ts ctx s₁ as s₂ h₂ (first.rest shared)
      obtain ⟨pre₁, ops₁, next₁, sem₁⟩ := first
      refine ⟨pre₁ ++ pre₂, by rw [ops₁, ops₂]; simp, by rw [next₂, next₁]; simp; omega,
        fun values vals vals' len agree run => ?_⟩
      rw [straight_append env call, Option.bind_eq_some_iff] at run
      obtain ⟨vals₁, run₁, run₂⟩ := run
      obtain ⟨x, read₁, e₁⟩ := sem₁ values vals vals₁ len agree run₁
      obtain ⟨ext, rfl, elen⟩ := straight_extends env call pre₁ vals vals₁ run₁
      obtain ⟨xs, reads, es⟩ := sem₂ values _ vals' (by simp; omega) (agree.extend env call run₁) run₂
      refine ⟨x :: xs, ?_, IndexedEvaluation.arguments_cons e₁ es⟩
      simp [List.mapM_cons, straight_keeps env call run₂ read₁, reads]
end

/-! ## Soundness of the validator -/

private theorem params_agree : ∀ (ps : List Core.Parameter) (args : List Value) (values : Values) (n : Nat),
    bindArguments ps args = some values → ∀ x k,
      ((ps.zipIdx n).map fun (p, i) => (p.symbol, i)).lookup x = some k →
      n ≤ k ∧ ∃ v, args[k - n]? = some v ∧ values x = some v
  | [], [], values, n, _, x, k, found => by simp at found
  | [], _ :: _, _, _, h, _, _, _ => by simp [bindArguments] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [bindArguments] at h
  | p :: ps, a :: args, values, n, h, x, k, found => by
    simp only [bindArguments, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨rest, bound, rfl⟩ := h
    simp only [List.zipIdx_cons, List.map_cons, List.lookup] at found
    by_cases e : x = p.symbol
    · subst e
      simp at found
      subst found
      exact ⟨Nat.le_refl _, a, by simp, by simp [bindValue]⟩
    · have ne : (x == p.symbol) = false := by simpa using e
      simp only [ne] at found
      obtain ⟨le, v, read, value⟩ := params_agree ps args rest (n + 1) bound x k found
      refine ⟨by omega, v, ?_, by simp [bindValue, e, value]⟩
      rw [show k - n = (k - (n + 1)) + 1 by omega]
      simpa using read

private theorem bind_exists : ∀ (ps : List Core.Parameter) (args : List Value),
    ps.length = args.length → ∃ values, bindArguments ps args = some values
  | [], [], _ => ⟨_, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | p :: ps, a :: args, h => by
    obtain ⟨rest, bound⟩ := bind_exists ps args (by simpa using h)
    exact ⟨bindValue rest p.symbol a, by simp [bindArguments, bound]⟩

/-- Removing the static reference on return preserves the entire Core
object, including its nominal implementation. -/
theorem walkResult_sound (env : Environment) (call : Evaluation.Resolver) (m : Core.Module)
    (resolve : Nat → Option CallTarget) (calls : CallsSound m resolve call)
    (t : Core.Term) (ctx : List (Nat × Nat)) (result : Core.DataType)
    (s : StraightLine.State) (slot : Nat) (s' : StraightLine.State)
    (h : StraightLine.walkResult resolve ctx t result s = some (slot, s'))
    (shared : ∀ op ∈ s.ops, Shared env m op.code) : WalkSound env call m ctx t s slot s' := by
  unfold StraightLine.walkResult at h
  split at h
  · obtain ⟨⟨a, before⟩, walked, view⟩ := Option.bind_eq_some_iff.mp h
    apply sound_unary env call m (walk_sound env call m resolve calls t ctx s a before walked shared) view
    intro values x v eval meaning
    cases x <;> simp [Evaluation.denote] at meaning
    subst v
    exact eval
  · exact walk_sound env call m resolve calls t ctx s slot s' h shared

/-- What a matched function is: one block over the function's parameters
that returns the slot of the walk of the body, which consumes every
instruction. -/
theorem matchedWith_spec {resolve : Nat → Option CallTarget} {f : Core.Function}
    {g : MidIR.Function .optimization} {w : List Nat} (h : StraightLine.matchedWith resolve f g = some w) :
    ∃ b tok result s, g.blocks = #[b] ∧ b.term = .ret tok ⟨0, result⟩ ∧ b.params = g.params ∧
      b.params.size = f.parameters.length ∧
      StraightLine.walkResult resolve (f.parameters.zipIdx.map fun (p, i) => (p.symbol, i)) f.body f.returnType
        ⟨b.ops.toList, b.params.size, []⟩ = some (result, s) ∧ s.ops = [] ∧ w = s.lets.reverse := by
  unfold StraightLine.matchedWith at h
  split at h
  next b blocks =>
    split at h
    next tok result term =>
      simp only [Option.bind_eq_bind, guard, Bool.and_eq_true, beq_iff_eq] at h
      split at h
      next checks =>
        simp only [Option.pure_def, Option.bind_some] at h
        obtain ⟨⟨slot, s⟩, walked, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        next done =>
          obtain ⟨same, empty⟩ := done
          simp only [List.isEmpty_iff] at empty
          cases h
          exact ⟨b, tok, result, s, Array.toList_inj.mp (by simpa using blocks), term, checks.1, checks.2,
            by rw [← same]; exact walked, empty, rfl⟩
        next => cases h
      next => cases h
    next => cases h
  next => cases h

/-- Every value of the matched block, with calls answered by the resolver, is
a Core value of the function, relative to the callee contracts. -/
theorem matchedWith_sound (env : Environment) (m : Core.Module) {resolve : Nat → Option CallTarget}
    {call : Evaluation.Resolver} (calls : CallsSound m resolve call) {f : Core.Function}
    {g : MidIR.Function .optimization} {w : List Nat} (h : StraightLine.matchedWith resolve f g = some w)
    (shared : ∀ b ∈ g.blocks.toList, ∀ op ∈ b.ops.toList, Shared env m op.code)
    (args : List Value) {v : Value} (run : MidIR.runWith env g call args = some v) :
    ∃ values, bindArguments f.parameters args = some values ∧ Evaluates m values f.body v := by
  obtain ⟨b, tok, result, s, blocks, term, _, size, walked, empty, _⟩ := matchedWith_spec h
  rw [run_block env call g b tok result blocks term] at run
  split at run
  next len =>
    obtain ⟨vals', ran, read⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨values, bound⟩ := bind_exists f.parameters args (by rw [len, size])
    refine ⟨values, bound, ?_⟩
    obtain ⟨pre, ops, _, sem⟩ := walkResult_sound env call m resolve calls f.body _ _ _ result s walked
      (shared b (by simp [blocks]))
    rw [empty, List.append_nil] at ops
    have agree : Agree _ values args := fun x k found => by
      obtain ⟨_, v, read, value⟩ := params_agree f.parameters args values 0 bound x k found
      exact ⟨v, by simpa using read, value⟩
    obtain ⟨v', read', e⟩ := sem values args vals' len agree (by rw [← ops]; exact ran)
    rw [read'] at read
    cases read
    exact e
  next => cases run

/-- A function without parameters whose Int body folds to the literal block. -/
theorem folded_sound (env : Environment) (m : Core.Module) {f : Core.Function}
    {g : MidIR.Function .optimization} (h : StraightLine.folded f g = true) (call : Evaluation.Resolver)
    (args : List Value) {v : Value} (run : MidIR.runWith env g call args = some v) :
    ∃ values, bindArguments f.parameters args = some values ∧ Evaluates m values f.body v := by
  unfold StraightLine.folded at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff] at h
  obtain ⟨⟨params, _⟩, h⟩ := h
  split at h
  next n folded =>
    have blocks := of_decide_eq_true h
    rw [run_block env call g _ ⟨0⟩ 0 blocks rfl] at run
    split at run
    next len =>
      have : args = [] := List.eq_nil_of_length_eq_zero (by simpa [IntLiteral.block] using len)
      subst this
      simp [IntLiteral.block, straightWith, Evaluation.denote] at run
      subst run
      refine ⟨fun _ => none, by rw [params]; rfl, ?_⟩
      have e := ExactFold.evaluates m n.property
      have b : ExactFold.bindings [] = fun _ => none := by funext k; rfl
      rw [b] at e
      exact e
    next => cases run
  next => cases h

/-- Soundness of the Core-to-Opt validator with calls for every witness,
relative to the callee contracts and the tables of the module: each value of
the block, with calls answered by the resolver, is a value of the Core
function. -/
theorem validateWith_sound (env : Environment) (m : Core.Module) {resolve : Nat → Option CallTarget}
    {call : Evaluation.Resolver} (calls : CallsSound m resolve call) {f : Core.Function}
    {g : MidIR.Function .optimization} {w : List Nat} (h : StraightLine.validateWith resolve f g w = true)
    (shared : ∀ b ∈ g.blocks.toList, ∀ op ∈ b.ops.toList, Shared env m op.code)
    (args : List Value) {v : Value} (run : MidIR.runWith env g call args = some v) :
    ∃ values, bindArguments f.parameters args = some values ∧ Evaluates m values f.body v := by
  unfold StraightLine.validateWith at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with matched | ⟨folded, _⟩
  · exact matchedWith_sound env m calls matched shared args run
  · exact folded_sound env m folded call args run

/-! ## A value for every argument list of the parameter types -/

/-- Values of the types the straight-line validator admits. A finite value is
a declared tag of its sort. At the word boundary an object is the canonical
representation of its descriptor. The Core walk above preserves even the
implementation that the runtime erases. -/
def HasTy (env : Environment) : VastitasKernel.MidIR.Ty → Value → Prop
  | .nat, .natural _ | .int, .integer _ | .bool, .boolean _ => True
  | .object .., .object o => o.implementation = default
  | .pair .nat, .pairNat _ _ | .pair .int, .pairInt _ _ => True
  | .finite sort, .finiteTag owner tag => owner = sort ∧ (FiniteSort.tags env sort).any (·.contains tag) = true
  | _, _ => False

/-- The environment declares the tag that an instruction makes and the table
that it reads. -/
def Declared (env : Environment) : Opcode .optimization → Prop
  | .finiteTag sort tag => (FiniteSort.tags env sort).any (·.contains tag) = true
  | .lookupTag site => (site.plan? env).isSome = true
  | _ => True

theorem declared_of_valid {env : Environment} {code : Opcode .optimization} (h : code.valid env = true) :
    Declared env code := by
  cases code <;> first | trivial | exact h

section Typed
variable {env : Environment}

def Typed (env : Environment) : List VastitasKernel.MidIR.Ty → List Value → Prop
  | [], [] => True
  | t :: ts, v :: vs => HasTy env t v ∧ Typed env ts vs
  | _, _ => False

theorem Typed.length : ∀ {ts : List VastitasKernel.MidIR.Ty} {vs : List Value}, Typed env ts vs → ts.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.length]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Typed.get : ∀ {ts : List VastitasKernel.MidIR.Ty} {vs : List Value} {i : Nat}
    {t : VastitasKernel.MidIR.Ty}, Typed env ts vs → ts[i]? = some t → ∃ v, vs[i]? = some v ∧ HasTy env t v
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, v :: _, 0, _, h, e => by simp at e; subst e; exact ⟨v, rfl, h.1⟩
  | _ :: _, _ :: _, i + 1, _, h, e => by simpa using Typed.get h.2 (by simpa using e)

theorem Typed.snoc : ∀ {ts : List VastitasKernel.MidIR.Ty} {vs : List Value}
    {t : VastitasKernel.MidIR.Ty} {v : Value}, Typed env ts vs → HasTy env t v → Typed env (ts ++ [t]) (vs ++ [v])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, _, _, h, ht => ⟨h.1, Typed.snoc h.2 ht⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

theorem reads_typed (tys : List VastitasKernel.MidIR.Ty) (vals : List Value) (typed : Typed env tys vals) :
    ∀ (refs : List Ref) (ts : List VastitasKernel.MidIR.Ty), refs.all (·.block == 0) = true →
      refs.map (fun r => tys[r.slot]?) = ts.map some → ∃ xs, refs.mapM (readSlot vals) = some xs ∧ Typed env ts xs
  | [], [], _, _ => ⟨[], rfl, trivial⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h
  | r :: refs, t :: ts, blocks, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at blocks
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨x, read, hx⟩ := typed.get h.1
    obtain ⟨xs, reads, rest⟩ := reads_typed tys vals typed refs ts blocks.2 h.2
    refine ⟨x :: xs, ?_, hx, rest⟩
    simp [List.mapM_cons, readSlot, blocks.1, read, reads]

theorem typed_nil {xs : List Value} (h : Typed env [] xs) : xs = [] := by
  cases xs with | nil => rfl | cons => exact h.elim

private theorem typed_one {t : VastitasKernel.MidIR.Ty} {xs : List Value} (h : Typed env [t] xs) :
    ∃ x, xs = [x] ∧ HasTy env t x := by
  match xs, h with
  | [x], h => exact ⟨x, rfl, h.1⟩

private theorem typed_two {t u : VastitasKernel.MidIR.Ty} {xs : List Value} (h : Typed env [t, u] xs) :
    ∃ x y, xs = [x, y] ∧ HasTy env t x ∧ HasTy env u y := by
  match xs, h with
  | [x, y], h => exact ⟨x, y, rfl, h.1, h.2.1⟩

private theorem nat_of {x : Value} (h : HasTy env .nat x) : ∃ n, x = .natural n := by
  cases x <;> first | exact ⟨_, rfl⟩ | exact h.elim

private theorem int_of {x : Value} (h : HasTy env .int x) : ∃ n, x = .integer n := by
  cases x <;> first | exact ⟨_, rfl⟩ | exact h.elim

private theorem bool_of {x : Value} (h : HasTy env .bool x) : ∃ b, x = .boolean b := by
  cases x <;> first | exact ⟨_, rfl⟩ | exact h.elim

private theorem finite_of {sort : FiniteSort} {x : Value} (h : HasTy env (.finite sort) x) :
    ∃ tag, x = .finiteTag sort tag ∧ (FiniteSort.tags env sort).any (·.contains tag) = true := by
  cases x <;> first | (obtain ⟨rfl, inside⟩ := h; exact ⟨_, rfl, inside⟩) | exact h.elim

/-- The model has a value for each value of an admitted type. -/
theorem typed_represents : ∀ {t : VastitasKernel.MidIR.Ty} {v : Value}, HasTy env t v →
    ∃ w, FlowRefinement.Represents env t v w := by
  intro t v typed
  cases t
  case finite sort =>
    obtain ⟨tag, rfl, inside⟩ := finite_of typed
    obtain ⟨tags, known, mem⟩ := (Option.any_eq_true ..).mp inside
    obtain ⟨n, position⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr (by simpa using mem))
    exact ⟨.natural n, tags, tag, n, known, rfl, position, rfl⟩
  case nat | int | bool | pair => exact ⟨v, .inl rfl⟩
  case object =>
    cases v <;> try exact typed.elim
    exact ⟨_, _, rfl, rfl⟩
  all_goals exact typed.elim

theorem typed_represented : ∀ {ts : List VastitasKernel.MidIR.Ty} {vs : List Value}, Typed env ts vs →
    ∃ ws, FlowRefinement.Values env ts vs ws
  | [], [], _ => ⟨[], .nil⟩
  | _ :: _, _ :: _, h =>
    let ⟨w, head⟩ := typed_represents h.1
    let ⟨ws, tail⟩ := typed_represented h.2
    ⟨w :: ws, .cons head tail⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

private theorem exact_progress (op : ExactOp) (total : StraightLine.total (.exactOp op) = true) {xs : List Value}
    (typed : Typed env op.operands xs) : ∃ v, Evaluation.exactValue op xs = some v ∧ HasTy env op.result v := by
  cases op with
  | nat a | int a =>
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_two typed
    first
    | (obtain ⟨m, rfl⟩ := nat_of hx; obtain ⟨n, rfl⟩ := nat_of hy; exact ⟨_, rfl, trivial⟩)
    | (obtain ⟨m, rfl⟩ := int_of hx; obtain ⟨n, rfl⟩ := int_of hy; exact ⟨_, rfl, trivial⟩)
  | natIntDiv =>
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_two typed
    obtain ⟨m, rfl⟩ := nat_of hx; obtain ⟨n, rfl⟩ := int_of hy; exact ⟨_, rfl, trivial⟩
  | intNatDiv =>
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_two typed
    obtain ⟨m, rfl⟩ := int_of hx; obtain ⟨n, rfl⟩ := nat_of hy; exact ⟨_, rfl, trivial⟩
  | neg =>
    obtain ⟨x, rfl, hx⟩ := typed_one typed
    obtain ⟨m, rfl⟩ := int_of hx; exact ⟨_, rfl, trivial⟩
  | natToInt =>
    obtain ⟨x, rfl, hx⟩ := typed_one typed
    obtain ⟨m, rfl⟩ := nat_of hx; exact ⟨_, rfl, trivial⟩
  | pair e =>
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_two typed
    cases e
    · obtain ⟨m, rfl⟩ := nat_of hx; obtain ⟨n, rfl⟩ := nat_of hy; exact ⟨_, rfl, trivial⟩
    · obtain ⟨m, rfl⟩ := int_of hx; obtain ⟨n, rfl⟩ := int_of hy; exact ⟨_, rfl, trivial⟩
  | project e first =>
    obtain ⟨x, rfl, hx⟩ := typed_one typed
    cases e <;> cases x <;> first | exact hx.elim | exact ⟨_, rfl, trivial⟩
  -- A step on an `IOError` is no total opcode.
  | fault _ | faultTag | faultPart _ => cases total

/-- A total opcode has a value of its result type on operands of its types. -/
theorem total_progress {code : Opcode .optimization}
    (total : StraightLine.total code = true) {xs : List Value} (declared : Declared env code) (typed : Typed env code.operands xs) :
    ∃ v, Evaluation.denote env code xs ⟨fun _ _ => none, fun _ _ => none⟩ = some v ∧ HasTy env code.result v := by
  cases code
  case exactOp op => exact exact_progress op total typed
  case view =>
    obtain ⟨x, rfl, hx⟩ := typed_one typed
    cases x <;> first | exact hx.elim | exact ⟨_, rfl, hx⟩
  case compare k t =>
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_two typed
    cases t <;> simp only [StraightLine.total, Bool.false_eq_true, Bool.or_eq_true, beq_iff_eq] at total
    case bool =>
      obtain ⟨a, rfl⟩ := bool_of hx; obtain ⟨b, rfl⟩ := bool_of hy
      rcases total with rfl | rfl <;> exact ⟨_, rfl, trivial⟩
    case nat => obtain ⟨m, rfl⟩ := nat_of hx; obtain ⟨n, rfl⟩ := nat_of hy; exact ⟨_, rfl, trivial⟩
    case int => obtain ⟨m, rfl⟩ := int_of hx; obtain ⟨n, rfl⟩ := int_of hy; exact ⟨_, rfl, trivial⟩
    case finite sort =>
      obtain ⟨a, rfl, _⟩ := finite_of hx; obtain ⟨b, rfl, _⟩ := finite_of hy
      have read (k : Comparison) (r : Bool) (value : k.equality (a == b) = some r) :
          Evaluation.denote env (Opcode.compare k (.finite sort) : Opcode .optimization) [.finiteTag sort a, .finiteTag sort b]
            ⟨fun _ _ => none, fun _ _ => none⟩ = some (.boolean r) := by
        simp [Evaluation.denote, Evaluation.compareValues, guard, value]
      rcases total with rfl | rfl <;> exact ⟨_, read _ _ rfl, trivial⟩
  case natural n => cases typed_nil typed; exact ⟨_, rfl, trivial⟩
  case integer n => cases typed_nil typed; exact ⟨_, rfl, trivial⟩
  case boolean b => cases typed_nil typed; exact ⟨_, rfl, trivial⟩
  case finiteTag sort tag => cases typed_nil typed; exact ⟨_, rfl, rfl, declared⟩
  case lookupTag site =>
    obtain ⟨plan, found⟩ := Option.isSome_iff_exists.mp (show (site.plan? env).isSome = true from declared)
    obtain ⟨ws, rel⟩ := typed_represented typed
    obtain ⟨key, digits, read, -, decoded⟩ := FlowRefinement.lookup_operands plan.fromInputs rel
    obtain ⟨tag, inside, row⟩ := FiniteLookup.decoded_total plan decoded
    refine ⟨.finiteTag site.output tag, ?_, rfl, by simp [plan.toOutput, inside]⟩
    simp [Evaluation.denote, Evaluation.lookupValue, found, read, row]
  case boolNot =>
    obtain ⟨x, rfl, hx⟩ := typed_one typed
    obtain ⟨a, rfl⟩ := bool_of hx; exact ⟨_, rfl, trivial⟩
  case boolAnd =>
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_two typed
    obtain ⟨a, rfl⟩ := bool_of hx; obtain ⟨b, rfl⟩ := bool_of hy; exact ⟨_, rfl, trivial⟩
  case boolOr =>
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_two typed
    obtain ⟨a, rfl⟩ := bool_of hx; obtain ⟨b, rfl⟩ := bool_of hy; exact ⟨_, rfl, trivial⟩
  all_goals simp [StraightLine.total] at total

end Typed

end VastitasOracle.StageValidation
