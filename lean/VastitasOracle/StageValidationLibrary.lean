import VastitasOracle.StageValidation
import VastitasOracle.ExactFold
import VastitasOracle.ExactLibrary
import VastitasOracle.IndexedEvaluation
import VastitasKernel.MidIR.StraightLine

set_option autoImplicit false

/-! Core-to-Opt validation of straight-line functions (#752).

The kernel's validator `VastitasKernel.MidIR.StraightLine.validate` walks a
Core body in evaluation order and matches each instruction of a one-block
optimization function. Its witness lists the SSA slot of each let binding.
For every witness, acceptance implies that each value of the block for an
argument list is a Core value of the function, and that the block has a value
for every argument list of its parameter types. A published library of one
boxed exact function passes with the kernel's witness. Composed with the
Opt-to-Exec and Exec-to-model equalities under exact foreign calls, its bytes
refine the Core function for every argument list of the parameter types.

The walk also matches a call as the call of the target that a resolver
selects for the callee's Core symbol. Its soundness holds relative to callee
contracts: the resolver of the block answers only with values of the Core
call. The library validator has no call targets, so its contracts hold
trivially; `VastitasOracle.CompositionCore` discharges them for programs. -/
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
  simp only [Evaluation.runWith, hb, Array.map_singleton, Evaluation.runGraph]
  rw [show Evaluation.graphSteps #[Evaluation.observeBlock call env b] = 0 + 1 by
    simp [Evaluation.graphSteps, Evaluation.observeBlock, ht, Terminator.back?], Evaluation.runGraph.go]
  simp only [Evaluation.observeBlock, ht, Array.getElem?_singleton, ite_true, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Array.toList_map, List.zipIdx_map, List.forIn_map]
  by_cases len : args.length = b.params.size
  · simp only [len, beq_self_eq_true, guard, Option.pure_def, Option.bind_some, ↓reduceIte]
    obtain ⟨F, loop, rep⟩ := args_loop args [] ∅ rep_empty
    simp only [List.length_nil] at loop
    rw [loop, Option.bind_some, List.nil_append] at *
    exact ops_loop env call b.params.size _ (fun _ _ _ => rfl) _ _ (fun F vals h => by rw [h]; rfl)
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
  case and =>
    cases hc; cases a <;> cases b <;> simp [Evaluation.denote] at h; simp [evalBinary, ← h]
  case or =>
    cases hc; cases a <;> cases b <;> simp [Evaluation.denote] at h; simp [evalBinary, ← h]
  all_goals
    first
    | (obtain ⟨t, _, rfl⟩ := hc
       exact compare_sound _ _ (by simp) t a b v h)
    | (split at hc
       next f g =>
         by_cases same : f = g <;> simp [guard, failure, same, Arithmetic.ofCore] at hc
         subst same hc
         simp only [Evaluation.denote, Evaluation.realResult] at h
         cases a <;> cases b <;> simp only [reduceCtorEq, guard] at h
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
         cases a <;> cases b <;> simp [Evaluation.denote, Evaluation.exactValue] at h <;>
         simp [evalBinary, evalNatBinary, evalIntBinary, ← h] <;> rfl)

/-! ## Soundness of the walk -/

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

private theorem expect_some {code : Opcode .optimization} {refs : List Nat} {s s' : StraightLine.State}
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
    StraightLine.walk resolve ctx t s = some (slot, s') → WalkSound env call m ctx t s slot s'
  | .natural n, _, _, _, _, h => sound_nullary env call m h fun _ v hv => by
      simp [Evaluation.denote] at hv; subst hv; exact IndexedEvaluation.natural ..
  | .integer n, _, _, _, _, h => sound_nullary env call m h fun _ v hv => by
      simp [Evaluation.denote] at hv; subst hv; exact IndexedEvaluation.integer ..
  | .boolean b, _, _, _, _, h => sound_nullary env call m h fun _ v hv => by
      simp [Evaluation.denote] at hv; subst hv; exact IndexedEvaluation.boolean ..
  | .variable x _, ctx, s, slot, s', h => by
      simp only [StraightLine.walk, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨k, found, rfl, rfl⟩ := h
      refine ⟨[], by simp, by simp, fun values vals vals' _ agree run => ?_⟩
      cases run
      obtain ⟨v, read, value⟩ := agree x k found
      exact ⟨v, read, IndexedEvaluation.variable_value value⟩
  | .scope body, ctx, s, slot, s', h => by
      obtain ⟨pre, ops, next, sem⟩ := walk_sound env call m resolve calls body ctx s slot s' h
      refine ⟨pre, ops, next, fun values vals vals' len agree run => ?_⟩
      obtain ⟨v, read, e⟩ := sem values vals vals' len agree run
      exact ⟨v, read, IndexedEvaluation.scope e⟩
  | .ascribe ty body, ctx, s, slot, s', h => by
      obtain ⟨pre, ops, next, sem⟩ := walk_sound env call m resolve calls body ctx s slot s' h
      refine ⟨pre, ops, next, fun values vals vals' len agree run => ?_⟩
      obtain ⟨v, read, e⟩ := sem values vals vals' len agree run
      exact ⟨v, read, IndexedEvaluation.ascribe ty e⟩
  | .letE x rhs body, ctx, s, slot, s', h => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨r, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h₂
      obtain ⟨pre₁, ops₁, next₁, sem₁⟩ := walk_sound env call m resolve calls rhs ctx s r s₁ h₁
      obtain ⟨pre₂, ops₂, next₂, sem₂⟩ := walk_sound env call m resolve calls body ((x, r) :: ctx) _ slot s' h₂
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
  | .unary .not arg _, ctx, s, slot, s', h => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h₂
      exact sound_unary env call m (walk_sound env call m resolve calls arg ctx s a s₁ h₁) h₂ fun values x v ex hv => by
        cases x <;> simp [Evaluation.denote] at hv
        subst hv; exact IndexedEvaluation.unary ex rfl
  | .unary .neg arg ann, ctx, s, slot, s', h => by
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
        exact sound_unary env call m (walk_sound env call m resolve calls arg ctx s a s₁ h₁) h₂
          fun values x v ex hv => by
          cases x <;> simp [Evaluation.denote, Evaluation.exactValue] at hv
          subst hv; exact IndexedEvaluation.unary ex rfl
  | .pair e l r, ctx, s, slot, s', h => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h'⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h'
      obtain ⟨⟨b, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp h'
      dsimp only at h₃
      exact sound_binary env call m (walk_sound env call m resolve calls l ctx s a s₁ h₁)
        (walk_sound env call m resolve calls r ctx s₁ b s₂ h₂) h₃
        fun values x y v ex ey hv => IndexedEvaluation.pair ex ey hv
  | .project e first arg, ctx, s, slot, s', h => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h₂
      exact sound_unary env call m (walk_sound env call m resolve calls arg ctx s a s₁ h₁) h₂
        fun values x v ex hv => IndexedEvaluation.project ex hv
  | .natToInt arg, ctx, s, slot, s', h => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h₂
      exact sound_unary env call m (walk_sound env call m resolve calls arg ctx s a s₁ h₁) h₂ fun values x v ex hv => by
        cases x <;> simp [Evaluation.denote, Evaluation.exactValue] at hv
        subst hv; exact IndexedEvaluation.natToInt ex
  | .binary op l r ann, ctx, s, slot, s', h => by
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
        exact sound_binary env call m (walk_sound env call m resolve calls l ctx s a s₁ h₁)
          (walk_sound env call m resolve calls r ctx s₁ b s₂ h₂) h₃
          fun values x y v ex ey hv => IndexedEvaluation.binary ex ey (binary_sound env hc hv)
  | .call id arguments [] _, ctx, s, slot, s', h => by
      simp only [StraightLine.walk, Option.bind_eq_bind] at h
      obtain ⟨t, ht, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨refs, s₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h'
      dsimp only at h₂
      obtain ⟨pre, ops₁, next₁, sem⟩ := args_sound env call m resolve calls arguments ctx s refs s₁ h₁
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
  | .finiteTag .., _, _, _, _, h | .finiteLookup .., _, _, _, _, h | .unit, _, _, _, _, h
  | .primitive .., _, _, _, _, h | .call _ _ (_ :: _) _, _, _, _, _, h | .branch .., _, _, _, _, h
  | .pack .., _, _, _, _, h | .unpack .., _, _, _, _, h => by simp [StraightLine.walk] at h

/-- Every successful walk of arguments is sound relative to the callee contracts. -/
theorem args_sound (env : Environment) (call : Evaluation.Resolver) (m : Core.Module)
    (resolve : Nat → Option CallTarget) (calls : CallsSound m resolve call) :
    ∀ (ts : List Core.Term) (ctx : List (Nat × Nat)) (s : StraightLine.State) (slots : List Nat)
      (s' : StraightLine.State),
    StraightLine.walkArgs resolve ctx ts s = some (slots, s') → ArgsSound env call m ctx ts s slots s'
  | [], ctx, s, slots, s', h => by
      simp only [StraightLine.walkArgs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, by simp, fun values vals vals' _ _ run => by
        cases run; exact ⟨[], rfl, IndexedEvaluation.arguments_nil ..⟩⟩
  | t :: ts, ctx, s, slots, s', h => by
      simp only [StraightLine.walkArgs, Option.bind_eq_bind] at h
      obtain ⟨⟨a, s₁⟩, h₁, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨as, s₂⟩, h₂, h₃⟩ := Option.bind_eq_some_iff.mp h'
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h₃
      obtain ⟨rfl, rfl⟩ := h₃
      obtain ⟨pre₁, ops₁, next₁, sem₁⟩ := walk_sound env call m resolve calls t ctx s a s₁ h₁
      obtain ⟨pre₂, ops₂, next₂, sem₂⟩ := args_sound env call m resolve calls ts ctx s₁ as s₂ h₂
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

/-- What a matched function is: one block over the function's parameters
that returns the slot of the walk of the body, which consumes every
instruction. -/
theorem matchedWith_spec {resolve : Nat → Option CallTarget} {f : Core.Function}
    {g : MidIR.Function .optimization} {w : List Nat} (h : StraightLine.matchedWith resolve f g = some w) :
    ∃ b tok result s, g.blocks = #[b] ∧ b.term = .ret tok ⟨0, result⟩ ∧ b.params = g.params ∧
      b.params.size = f.parameters.length ∧
      StraightLine.walk resolve (f.parameters.zipIdx.map fun (p, i) => (p.symbol, i)) f.body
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
    (args : List Value) {v : Value} (run : MidIR.runWith env g call args = some v) :
    ∃ values, bindArguments f.parameters args = some values ∧ Evaluates m values f.body v := by
  obtain ⟨b, tok, result, s, blocks, term, _, size, walked, empty, _⟩ := matchedWith_spec h
  rw [run_block env call g b tok result blocks term] at run
  split at run
  next len =>
    obtain ⟨vals', ran, read⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨values, bound⟩ := bind_exists f.parameters args (by rw [len, size])
    refine ⟨values, bound, ?_⟩
    obtain ⟨pre, ops, _, sem⟩ := walk_sound env call m resolve calls f.body _ _ result s walked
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
relative to the callee contracts: each value of the block, with calls
answered by the resolver, is a value of the Core function. -/
theorem validateWith_sound (env : Environment) (m : Core.Module) {resolve : Nat → Option CallTarget}
    {call : Evaluation.Resolver} (calls : CallsSound m resolve call) {f : Core.Function}
    {g : MidIR.Function .optimization} {w : List Nat} (h : StraightLine.validateWith resolve f g w = true)
    (args : List Value) {v : Value} (run : MidIR.runWith env g call args = some v) :
    ∃ values, bindArguments f.parameters args = some values ∧ Evaluates m values f.body v := by
  unfold StraightLine.validateWith at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with matched | ⟨folded, _⟩
  · exact matchedWith_sound env m calls matched args run
  · exact folded_sound env m folded call args run

/-- A matched function without calls has typed instructions and matches
with no call targets. -/
theorem matched_spec {f : Core.Function} {g : MidIR.Function .optimization} {w : List Nat}
    (h : StraightLine.matched f g = some w) :
    (∃ b, g.blocks.toList = [b] ∧ StraightLine.typed b = true) ∧
      StraightLine.matchedWith (fun _ => none) f g = some w := by
  unfold StraightLine.matched at h
  split at h
  next b blocks =>
    simp only [Option.bind_eq_bind, guard] at h
    split at h
    next typed => exact ⟨⟨b, blocks, typed⟩, by simpa using h⟩
    next => cases h
  next => cases h

/-- Soundness of the Core-to-Opt validator for every witness: each value of
the block for an argument list is a value of the Core function for it. -/
theorem straight_validate_sound (env : Environment) (m : Core.Module) {f : Core.Function}
    {g : MidIR.Function .optimization} {w : List Nat} (h : StraightLine.validate f g w = true)
    (args : List Value) {v : Value} (run : MidIR.run env g args = some v) :
    ∃ values, bindArguments f.parameters args = some values ∧ Evaluates m values f.body v := by
  unfold StraightLine.validate at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with matched | ⟨folded, _⟩
  · exact matchedWith_sound env m (calls_none m _) (matched_spec matched).2 args run
  · exact folded_sound env m folded _ args run

/-! ## A value for every argument list of the parameter types -/

/-- Values of the types the straight-line validator admits. -/
def HasTy : VastitasKernel.MidIR.Ty → Value → Prop
  | .nat, .natural _ | .int, .integer _ | .bool, .boolean _ => True
  | .pair .nat, .pairNat _ _ | .pair .int, .pairInt _ _ => True
  | _, _ => False

def Typed : List VastitasKernel.MidIR.Ty → List Value → Prop
  | [], [] => True
  | t :: ts, v :: vs => HasTy t v ∧ Typed ts vs
  | _, _ => False

theorem Typed.length : ∀ {ts : List VastitasKernel.MidIR.Ty} {vs : List Value}, Typed ts vs → ts.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.length]
  | [], _ :: _, h | _ :: _, [], h => h.elim

private theorem Typed.get : ∀ {ts : List VastitasKernel.MidIR.Ty} {vs : List Value} {i : Nat}
    {t : VastitasKernel.MidIR.Ty}, Typed ts vs → ts[i]? = some t → ∃ v, vs[i]? = some v ∧ HasTy t v
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, v :: _, 0, _, h, e => by simp at e; subst e; exact ⟨v, rfl, h.1⟩
  | _ :: _, _ :: _, i + 1, _, h, e => by simpa using Typed.get h.2 (by simpa using e)

private theorem Typed.snoc : ∀ {ts : List VastitasKernel.MidIR.Ty} {vs : List Value}
    {t : VastitasKernel.MidIR.Ty} {v : Value}, Typed ts vs → HasTy t v → Typed (ts ++ [t]) (vs ++ [v])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, _, _, h, ht => ⟨h.1, Typed.snoc h.2 ht⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

private theorem reads_typed (tys : List VastitasKernel.MidIR.Ty) (vals : List Value) (typed : Typed tys vals) :
    ∀ (refs : List Ref) (ts : List VastitasKernel.MidIR.Ty), refs.all (·.block == 0) = true →
      refs.map (fun r => tys[r.slot]?) = ts.map some → ∃ xs, refs.mapM (readSlot vals) = some xs ∧ Typed ts xs
  | [], [], _, _ => ⟨[], rfl, trivial⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h
  | r :: refs, t :: ts, blocks, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at blocks
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨x, read, hx⟩ := typed.get h.1
    obtain ⟨xs, reads, rest⟩ := reads_typed tys vals typed refs ts blocks.2 h.2
    refine ⟨x :: xs, ?_, hx, rest⟩
    simp [List.mapM_cons, readSlot, blocks.1, read, reads]

private theorem typed_nil {xs : List Value} (h : Typed [] xs) : xs = [] := by
  cases xs with | nil => rfl | cons => exact h.elim

private theorem typed_one {t : VastitasKernel.MidIR.Ty} {xs : List Value} (h : Typed [t] xs) :
    ∃ x, xs = [x] ∧ HasTy t x := by
  match xs, h with
  | [x], h => exact ⟨x, rfl, h.1⟩

private theorem typed_two {t u : VastitasKernel.MidIR.Ty} {xs : List Value} (h : Typed [t, u] xs) :
    ∃ x y, xs = [x, y] ∧ HasTy t x ∧ HasTy u y := by
  match xs, h with
  | [x, y], h => exact ⟨x, y, rfl, h.1, h.2.1⟩

private theorem nat_of {x : Value} (h : HasTy .nat x) : ∃ n, x = .natural n := by
  cases x <;> first | exact ⟨_, rfl⟩ | exact h.elim

private theorem int_of {x : Value} (h : HasTy .int x) : ∃ n, x = .integer n := by
  cases x <;> first | exact ⟨_, rfl⟩ | exact h.elim

private theorem bool_of {x : Value} (h : HasTy .bool x) : ∃ b, x = .boolean b := by
  cases x <;> first | exact ⟨_, rfl⟩ | exact h.elim

private theorem exact_progress (op : ExactOp) {xs : List Value} (typed : Typed op.operands xs) :
    ∃ v, Evaluation.exactValue op xs = some v ∧ HasTy op.result v := by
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

/-- A total opcode has a value of its result type on operands of its types. -/
theorem total_progress (env : Environment) {code : Opcode .optimization}
    (total : StraightLine.total code = true) {xs : List Value} (typed : Typed code.operands xs) :
    ∃ v, Evaluation.denote env code xs ⟨fun _ _ => none, fun _ _ => none⟩ = some v ∧ HasTy code.result v := by
  cases code
  case exactOp op => exact exact_progress op typed
  case compare k t =>
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_two typed
    cases t <;> simp only [StraightLine.total, Bool.false_eq_true] at total
    · obtain ⟨m, rfl⟩ := nat_of hx; obtain ⟨n, rfl⟩ := nat_of hy; exact ⟨_, rfl, trivial⟩
    · obtain ⟨m, rfl⟩ := int_of hx; obtain ⟨n, rfl⟩ := int_of hy; exact ⟨_, rfl, trivial⟩
  case natural n => cases typed_nil typed; exact ⟨_, rfl, trivial⟩
  case integer n => cases typed_nil typed; exact ⟨_, rfl, trivial⟩
  case boolean b => cases typed_nil typed; exact ⟨_, rfl, trivial⟩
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

theorem typedFrom_progress (env : Environment) : ∀ (ops : List (Op .optimization))
    (tys : List VastitasKernel.MidIR.Ty) (vals : List Value),
    StraightLine.typedFrom tys ops = true → Typed tys vals →
      ∃ vals', straightWith env ⟨fun _ _ => none, fun _ _ => none⟩ ops vals = some vals'
  | [], _, vals, _, _ => ⟨vals, rfl⟩
  | op :: rest, tys, vals, h, typed => by
    simp only [StraightLine.typedFrom, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨total, blocks⟩, types⟩, restTyped⟩ := h
    obtain ⟨xs, reads, hxs⟩ := reads_typed tys vals typed op.args op.code.operands blocks types
    obtain ⟨v, value, hv⟩ := total_progress env total hxs
    obtain ⟨vals', run⟩ := typedFrom_progress env rest _ _ restTyped (typed.snoc hv)
    exact ⟨vals', by simp [straightWith, reads, value, run]⟩

/-- An accepted block has a value for every argument list of the function's
parameter types. -/
theorem straight_validate_total (env : Environment) {f : Core.Function}
    {g : MidIR.Function .optimization} {w : List Nat} (h : StraightLine.validate f g w = true)
    (args : List Value) (typed : Typed g.params.toList args) : ∃ v, MidIR.run env g args = some v := by
  unfold StraightLine.validate at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨h, _⟩
  · obtain ⟨⟨b', blocks', blockTyped⟩, h⟩ := matched_spec h
    obtain ⟨b, tok, result, s, blocks, term, params, size, walked, empty, _⟩ := matchedWith_spec h
    have same : b' = b := by simpa [blocks] using blocks'.symm
    subst same
    have bt : StraightLine.typedFrom g.params.toList b'.ops.toList = true := by
      rw [← params]; exact blockTyped
    rw [params] at size
    have len : args.length = g.params.size := by simpa using typed.length.symm
    obtain ⟨vals', ran⟩ := typedFrom_progress env b'.ops.toList _ args bt typed
    obtain ⟨values, bound⟩ := bind_exists f.parameters args (by rw [len, size])
    obtain ⟨pre, ops, _, sem⟩ :=
      walk_sound env _ (default : Core.Module) _ (calls_none _ _) f.body _ _ result s walked
    rw [empty, List.append_nil] at ops
    have agree : Agree _ values args := fun x k found => by
      obtain ⟨_, v, read, value⟩ := params_agree f.parameters args values 0 bound x k found
      exact ⟨v, by simpa using read, value⟩
    obtain ⟨v, read, _⟩ :=
      sem values args vals' (by rw [len, ← params]) agree (by rw [← ops]; exact ran)
    refine ⟨v, ?_⟩
    have arity : args.length = b'.params.size := by rw [len, ← params]
    change MidIR.runWith env g ⟨fun _ _ => none, fun _ _ => none⟩ args = some v
    rw [run_block env _ g b' tok result blocks term]
    simp only [arity, ↓reduceIte, ran, Option.bind_some, read]
  · unfold StraightLine.folded at h
    simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff] at h
    obtain ⟨⟨_, params⟩, h⟩ := h
    split at h
    next n _ =>
      change ∃ v, MidIR.runWith env g ⟨fun _ _ => none, fun _ _ => none⟩ args = some v
      rw [run_block env _ g _ ⟨0⟩ 0 (of_decide_eq_true h) rfl]
      have : args = [] := by
        rw [params] at typed
        exact typed_nil typed
      subst this
      refine ⟨.integer n.val, ?_⟩
      simp [IntLiteral.block, straightWith, Evaluation.denote, IntLiteral.value]
    next => cases h

/-! ## Observers of a library function -/

/-- A MidIR function of either phase applied to an argument list. -/
def midFunction (p : Phase) (args : List Value) : Observer (Environment × MidIR.Function p) Value :=
  total fun x => MidIR.run x.1 x.2 args

/-- The modeled LLVM library under a runtime of foreign calls. -/
def libraryModel (rt : VastitasOracle.ExactLibrary.Runtime) (args : List Value) :
    Observer LLVM.ExactLibrary.Code Value :=
  total fun c => VastitasOracle.ExactLibrary.run rt c args

/-- Acceptance gives refinement of the Core function by the block for every
argument list of the parameter types, and every value of the block is a Core
value for every argument list. -/
theorem straight_refines (env : Environment) (m : Core.Module) {f : Core.Function}
    {g : MidIR.Function .optimization} {w : List Nat} (h : StraightLine.validate f g w = true)
    (args : List Value) :
    (∀ v, (midFunction .optimization args).Behaves (env, g) v → (coreFunction f args).Behaves m v) ∧
    (Typed g.params.toList args →
      Refines (coreFunction f args).Behaves (midFunction .optimization args).Behaves m (env, g)) := by
  have sound : ∀ v, (midFunction .optimization args).Behaves (env, g) v → (coreFunction f args).Behaves m v := by
    intro v hv
    rw [midFunction, total_behaves] at hv
    obtain ⟨values, bound, bound', e⟩ := straight_validate_sound env m h args hv
    exact ⟨bound', fun n le => by simp [coreFunction, bound, e n le]⟩
  refine ⟨sound, fun typed => ⟨?_, sound⟩⟩
  obtain ⟨v, run⟩ := straight_validate_total env h args typed
  exact ⟨v, (total_behaves _ _ _).mpr run⟩

private theorem refines_of_iff {α β O : Type} {B : α → O → Prop} {A : β → O → Prop} {x : α} {y : β}
    (same : ∀ o, A y o ↔ B x o) (some : ∃ o, B x o) : Refines B A x y :=
  ⟨let ⟨o, h⟩ := some; ⟨o, (same o).mpr h⟩, fun o h => (same o).mp h⟩

/-- A published library of one boxed exact function. The kernel's witness
passes the Core-to-Opt validator. For every argument list each value of the
bytes is a Core value of the source function. For every argument list of its
parameter types, each stage refines the one before under exact foreign calls,
and the bytes refine the Core function. -/
theorem library_validated {json : Lean.Json} {req : ResourceSource.Wire.CheckedInput json false}
    {header : LLVM.TargetHeader} (a : LLVM.ExactFunction.Artifact req header)
    (bytes : List UInt8) (read : LLVM.ExactLibrary.parse bytes = some a.model)
    (rt : VastitasOracle.ExactLibrary.Runtime) (law : rt.Exact) (args : List Value) :
    StraightLine.validate a.source a.optFn (StraightLine.witness a.source a.optFn) = true ∧
    (∀ v, (parsed LLVM.ExactLibrary.parse (libraryModel rt args)).Behaves bytes v →
      (coreFunction a.source args).Behaves (LLVM.UnaryFunction.checkedCore req) v) ∧
    (Typed a.optFn.params.toList args →
      Refines (coreFunction a.source args).Behaves (midFunction .optimization args).Behaves
        (LLVM.UnaryFunction.checkedCore req) (a.linked.opt.env, a.optFn) ∧
      Refines (midFunction .optimization args).Behaves (midFunction .execution args).Behaves
        (a.linked.opt.env, a.optFn) (a.linked.exe.env, a.exeFn) ∧
      Refines (midFunction .execution args).Behaves (libraryModel rt args).Behaves
        (a.linked.exe.env, a.exeFn) a.model ∧
      Refines (libraryModel rt args).Behaves (parsed LLVM.ExactLibrary.parse (libraryModel rt args)).Behaves
        a.model bytes ∧
      Refines (coreFunction a.source args).Behaves
        (parsed LLVM.ExactLibrary.parse (libraryModel rt args)).Behaves
        (LLVM.UnaryFunction.checkedCore req) bytes) := by
  have eqs := VastitasOracle.ExactLibrary.bytes_correspondence a bytes read rt law args
  have model : ∀ o, (libraryModel rt args).Behaves a.model o ↔
      VastitasOracle.ExactLibrary.run rt a.model args = some o := fun o => total_behaves _ _ _
  have opt : ∀ o, (midFunction .optimization args).Behaves (a.linked.opt.env, a.optFn) o ↔
      VastitasOracle.ExactLibrary.run rt a.model args = some o := fun o => by
    rw [midFunction, total_behaves, eqs.2.2.2.2.2.1]
  have exe : ∀ o, (midFunction .execution args).Behaves (a.linked.exe.env, a.exeFn) o ↔
      VastitasOracle.ExactLibrary.run rt a.model args = some o := fun o => by
    rw [midFunction, total_behaves, eqs.2.2.2.2.2.2.1]
  have out : ∀ o, (parsed LLVM.ExactLibrary.parse (libraryModel rt args)).Behaves bytes o ↔
      VastitasOracle.ExactLibrary.run rt a.model args = some o := fun o =>
    (parsed_behaves _ read o).trans (model o)
  have core := straight_refines a.linked.opt.env (LLVM.UnaryFunction.checkedCore req) a.validated args
  refine ⟨a.validated, fun v h => core.1 v ((opt v).mpr ((out v).mp h)), fun typed => ?_⟩
  have first := core.2 typed
  obtain ⟨o, ho⟩ := first.1
  have value := (opt o).mp ho
  exact ⟨first,
    refines_of_iff (fun o => (exe o).trans (opt o).symm) ⟨o, ho⟩,
    refines_of_iff (fun o => (model o).trans (exe o).symm) ⟨o, (exe o).mpr value⟩,
    refines_of_iff (fun o => (out o).trans (model o).symm) ⟨o, (model o).mpr value⟩,
    first.trans (refines_of_iff (fun o => (out o).trans (opt o).symm) ⟨o, ho⟩)⟩

/-! ## Validators of the later library stages

The execution function and the modeled module of a library are proved
translations of the stage before them for every argument list. Each of these
validators recomputes the translation from the before artifact and compares
it with the after artifact, so its witness carries no data. -/

/-- Opt-to-Exec of a library function: the same environment, and the
execution function is the phase translation of the optimization function. -/
def libraryOptToExec (before : Environment × MidIR.Function .optimization)
    (after : Environment × MidIR.Function .execution) (_ : Unit) : Bool :=
  decide (after.1 = before.1) && decide (before.2.execute before.1 = some after.2)

/-- Exec-to-modeled LLVM: the model is the translation of the execution
function for the model's target. -/
def libraryExecToModel (before : Environment × MidIR.Function .execution) (after : LLVM.ExactLibrary.Code)
    (_ : Unit) : Bool :=
  decide (LLVM.ExactLibrary.translate after.header before.2 = some after)

/-- Modeled LLVM to bytes: the bytes parse to the model. -/
def libraryModelToBytes (before : LLVM.ExactLibrary.Code) (after : List UInt8) (_ : Unit) : Bool :=
  decide (LLVM.ExactLibrary.parse after = some before)

/-- For every witness and every argument list, the execution function has
exactly the values of the optimization function. -/
theorem libraryOptToExec_sound {before : Environment × MidIR.Function .optimization}
    {after : Environment × MidIR.Function .execution} {w : Unit} (h : libraryOptToExec before after w = true)
    (args : List Value) (o : Value) :
    (midFunction .execution args).Behaves after o ↔ (midFunction .optimization args).Behaves before o := by
  simp only [libraryOptToExec, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨env, executed⟩ := h
  rw [midFunction, midFunction, total_behaves, total_behaves, env,
    VastitasOracle.MidIR.execute_run before.1 before.2 after.2 executed args]

/-- For every witness and every argument list, the modeled module under exact
foreign calls has exactly the values of the execution function. -/
theorem libraryExecToModel_sound {before : Environment × MidIR.Function .execution}
    {after : LLVM.ExactLibrary.Code} {w : Unit} (h : libraryExecToModel before after w = true)
    (rt : VastitasOracle.ExactLibrary.Runtime) (law : rt.Exact) (args : List Value) (o : Value) :
    (libraryModel rt args).Behaves after o ↔ (midFunction .execution args).Behaves before o := by
  simp only [libraryExecToModel, decide_eq_true_eq] at h
  have same : MidIR.run before.1 before.2 args = VastitasOracle.ExactLibrary.run rt after args :=
    (VastitasOracle.MidIR.checked_runWith before.1 before.2 ⟨fun _ _ => none, fun _ _ => none⟩ args).symm.trans
      (VastitasOracle.ExactLibrary.run_from_execution rt law _ _ _ _ _ h args)
  rw [libraryModel, midFunction, total_behaves, total_behaves, same]

/-- For every witness and every argument list, the bytes have exactly the
values of the modeled module. -/
theorem libraryModelToBytes_sound {before : LLVM.ExactLibrary.Code} {after : List UInt8} {w : Unit}
    (h : libraryModelToBytes before after w = true) (rt : VastitasOracle.ExactLibrary.Runtime)
    (args : List Value) (o : Value) :
    (parsed LLVM.ExactLibrary.parse (libraryModel rt args)).Behaves after o ↔
      (libraryModel rt args).Behaves before o :=
  parsed_behaves _ (of_decide_eq_true h) o

/-- A published library passes the later stage validators. -/
theorem library_stages_validated {json : Lean.Json} {req : ResourceSource.Wire.CheckedInput json false}
    {header : LLVM.TargetHeader} (a : LLVM.ExactFunction.Artifact req header)
    (bytes : List UInt8) (read : LLVM.ExactLibrary.parse bytes = some a.model) :
    libraryOptToExec (a.linked.opt.env, a.optFn) (a.linked.exe.env, a.exeFn) () = true ∧
    libraryExecToModel (a.linked.exe.env, a.exeFn) a.model () = true ∧
    libraryModelToBytes a.model bytes () = true := by
  have module := VastitasOracle.MidIR.execute_module a.linked.opt a.linked.exe a.linked.executed
  have executed : a.optFn.execute a.linked.opt.env = some a.exeFn := by
    have h := a.linked.executed
    simp only [MidIR.Module.execute, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, functions, mapped, out⟩ := h
    have fs : functions = #[a.exeFn] := by
      rw [← a.soleExe, ← Option.some.inj out]
    rw [a.soleOpt, fs] at mapped
    simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, bind, pure] at mapped
    cases e : a.optFn.execute a.linked.opt.env with
    | none => simp [e] at mapped
    | some g => simp [e] at mapped; rw [mapped]
  have target := (VastitasOracle.ExactLibrary.reconstruct _ _ _ a.lowered).1
  refine ⟨?_, ?_, ?_⟩
  · simp [libraryOptToExec, module.2.1, executed]
  · simp only [libraryExecToModel, target, decide_eq_true_eq]
    exact a.lowered
  · simp [libraryModelToBytes, read]

end VastitasOracle.StageValidation
