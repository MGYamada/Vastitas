import VastitasOracle.Composition
import VastitasOracle.StageValidationLibrary
import VastitasKernel.LLVM.ExactProgram

set_option autoImplicit false

/-! Composition of the boxed LLVM model across calls (#752).

The model `LLVM.ExactProgram.Code` calls a callee by its index alone and
threads a step budget through every call. Its translation is function-local:
each model function is the translation of the execution function at its
index. The link check of the translation (`linkedCalls`) adds what the
composition needs: each function sits at its Core symbol, and each call
names the callee at that symbol by its whole call target, with one argument
per parameter. Induction on call depth then shows that every answer of the
model, at any call, depth and budget, is an answer of the linked execution
module at the same call and depth. -/
namespace VastitasOracle.Composition
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.StageValidation (Extends readSlot)

/-! ## One-block functions with calls -/

/-- Run the instructions of one block in order with a call resolver, each
appending its value as the next slot. -/
def straightWith {p : Phase} (env : Environment) (resolve : Evaluation.Resolver) :
    List (Op p) → List Value → Option (List Value)
  | [], vals => some vals
  | op :: rest, vals => do
    let xs ← op.args.mapM (readSlot vals)
    let v ← Evaluation.denote env op.code xs resolve
    straightWith env resolve rest (vals ++ [v])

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

private theorem ops_loop {p : Phase} (env : Environment) (resolve : Evaluation.Resolver) (P : Nat) {β : Type}
    (body : Op p × Nat → Std.HashMap Ref Value → Option (ForInStep (Std.HashMap Ref Value)))
    (hb : ∀ op i F, body (op, i) F = (op.args.mapM (F[·]?)).bind fun vs =>
      (Evaluation.denote env op.code vs resolve).bind fun v => some (.yield (F.insert ⟨0, P + i⟩ v)))
    (k : Std.HashMap Ref Value → Option β) (k' : List Value → Option β)
    (hk : ∀ F vals, Rep F vals → k F = k' vals) (ops : List (Op p)) :
    ∀ (n : Nat) (F : Std.HashMap Ref Value) (vals : List Value), Rep F vals → vals.length = P + n →
      (forIn (ops.zipIdx n) F body).bind k = (straightWith env resolve ops vals).bind k' := by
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
      cases Evaluation.denote env op.code xs resolve with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        rw [← len]
        exact ih (n + 1) _ _ (rep_insert h v) (by simp; omega)

/-- A one-block function that returns a slot of its block runs its
instructions in order on the arguments, with calls answered by the resolver. -/
theorem run_block {p : Phase} (env : Environment) (resolve : Evaluation.Resolver) (g : MidIR.Function p)
    (b : Block p) (tok : Token) (r : Nat) (hb : g.blocks = #[b]) (ht : b.term = .ret tok ⟨0, r⟩)
    (args : List Value) :
    MidIR.runWith env g resolve args =
      if args.length = b.params.size then (straightWith env resolve b.ops.toList args).bind (·[r]?) else none := by
  rw [← MidIR.checked_runWith]
  simp only [Evaluation.runWith, hb, Array.map_singleton, Evaluation.runGraph]
  rw [show (#[_] : Array Evaluation.SemanticBlock).size = 0 + 1 from rfl, Evaluation.runGraph.go]
  simp only [Evaluation.observeBlock, ht, Array.getElem?_singleton, ite_true, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Array.toList_map, List.zipIdx_map, List.forIn_map]
  by_cases len : args.length = b.params.size
  · simp only [len, beq_self_eq_true, guard, Option.pure_def, Option.bind_some, ↓reduceIte]
    obtain ⟨F, loop, rep⟩ := args_loop args [] ∅ rep_empty
    simp only [List.length_nil] at loop
    rw [loop, Option.bind_some, List.nil_append] at *
    exact ops_loop env resolve b.params.size _ (fun _ _ _ => rfl) _ _ (fun F vals h => by rw [h]; rfl)
      b.ops.toList 0 F args rep (by simp [len])
  · simp [len, guard]

/-! ## The model's instruction loop -/

open LLVM.ExactProgram (Instruction evalFn translateFn linkedCalls)

/-- The model's bound on the bit length of each value. -/
def bounded : Value → Bool
  | .natural n => decide (n.log2 < 4096)
  | .integer n => decide (n.natAbs.log2 < 4096)
  | .pairNat a b => decide (a.log2 < 4096) && decide (b.log2 < 4096)
  | .pairInt a b => decide (a.natAbs.log2 < 4096) && decide (b.natAbs.log2 < 4096)
  | _ => false

/-- One model instruction, with `call` answering invocations. -/
def modelStep (call : Nat → List Value → StateT Nat Option Value) (values : Array Value) :
    Instruction → StateT Nat Option Value
  | .primitive (.nat n) => pure (.natural n)
  | .primitive (.int n) => pure (.integer n)
  | .primitive (.compare ..) => failure
  | .primitive (.apply op refs) => liftM (do Evaluation.exactValue op (← refs.mapM (values[·]?)))
  | .invoke idx refs => do call idx (← liftM (refs.mapM (values[·]?)))

/-- The model's instruction loop as a recursion. -/
def modelOps (call : Nat → List Value → StateT Nat Option Value) :
    List Instruction → Array Value → StateT Nat Option (Array Value)
  | [], values => pure values
  | op :: ops, values => do
    let v ← modelStep call values op
    guard (bounded v = true)
    modelOps call ops (values.push v)

private theorem forIn_modelOps (call : Nat → List Value → StateT Nat Option Value)
    (body : Instruction → Array Value → StateT Nat Option (ForInStep (Array Value)))
    (hb : ∀ op vals, body op vals = modelStep call vals op >>= fun v =>
      guard (bounded v = true) >>= fun _ => pure (ForInStep.yield (vals.push v))) :
    ∀ (ops : List Instruction) (init : Array Value), forIn ops init body = modelOps call ops init
  | [], _ => rfl
  | op :: ops, init => by
    simp only [List.forIn_cons, hb, modelOps, bind_assoc, pure_bind]
    simp only [forIn_modelOps call body hb ops]

/-- The model's function at `i` with depth `d + 1`: the budget pays for the
function, then the loop runs on the arguments and returns the result slot. -/
theorem evalFn_succ (fs : Array LLVM.ExactProgram.Function) (d i : Nat) (xs : List Value) :
    evalFn fs (d + 1) i xs = (do
      let f ← liftM fs[i]?
      let remaining ← get
      guard (1 + f.params.length + f.ops.length ≤ remaining)
      set (remaining - (1 + f.params.length + f.ops.length))
      let values ← modelOps (evalFn fs d) f.ops xs.toArray
      liftM values[f.result]?) := by
  rw [LLVM.ExactProgram.evalFn.eq_2]
  refine bind_congr fun f => bind_congr fun remaining => bind_congr fun _ => bind_congr fun _ => ?_
  dsimp only
  rw [forIn_modelOps (evalFn fs d) _ (fun op vals => by
    cases op with
    | primitive s => cases s <;> rfl
    | invoke idx refs => simp only [modelStep, bind_assoc]; rfl)]

/-! ## Instruction translation -/

/-- How a model instruction translates an execution instruction. -/
inductive OpRel : Op .execution → Instruction → Prop
  | nat (n : Nat) : OpRel ⟨.natural n, []⟩ (.primitive (.nat n))
  | int (n : Int) : OpRel ⟨.integer n, []⟩ (.primitive (.int n))
  | apply (e : ExactOp) (refs : List Nat) : OpRel ⟨.exactOp e, refs.map (⟨0, ·⟩)⟩ (.primitive (.apply e refs))
  | call (t : CallTarget) (refs : List Nat) : OpRel ⟨.call t, refs.map (⟨0, ·⟩)⟩ (.invoke t.symbol refs)

/-- Instruction lists that translate pointwise. -/
inductive Translated : List (Op .execution) → List Instruction → Prop
  | nil : Translated [] []
  | cons {op : Op .execution} {ins : Instruction} {ops : List (Op .execution)} {inss : List Instruction} :
      OpRel op ins → Translated ops inss → Translated (op :: ops) (ins :: inss)

private theorem translated_of_mapM {F : Op .execution → Option Instruction}
    (hF : ∀ op ins, F op = some ins → OpRel op ins) :
    ∀ {ops : List (Op .execution)} {inss : List Instruction}, ops.mapM F = some inss → Translated ops inss
  | [], inss, h => by cases Option.some.inj h.symm; exact .nil
  | op :: ops, inss, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨ins, hi, rest, hr, out⟩ := h
    cases Option.some.inj out
    exact .cons (hF op ins hi) (translated_of_mapM hF hr)

private theorem refs_inverse : ∀ (refs : List Ref), refs.all (·.block == 0) = true →
    (refs.map (·.slot)).map (fun i => (⟨0, i⟩ : Ref)) = refs
  | [], _ => rfl
  | ⟨b, i⟩ :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, tail⟩ := h
    simp [refs_inverse rest tail]

/-- A model function that translates an execution function: one block over
the function's parameters that returns a slot, with pointwise translated
instructions. -/
theorem translateFn_shape {f : MidIR.Function .execution} {g : LLVM.ExactProgram.Function}
    (h : translateFn f = some g) :
    ∃ b, f.blocks = #[b] ∧ b.params = f.params ∧ b.term = .ret ⟨0⟩ ⟨0, g.result⟩ ∧
      Translated b.ops.toList g.ops := by
  simp only [translateFn, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h <;> try contradiction
  rename_i b hb
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, checks, h⟩ := h
  split at h <;> try contradiction
  rename_i result ht
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨ops, os, hc⟩ := h
  cases Option.some.inj hc
  have same : b.params = f.params := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, guard] at checks
    split at checks <;> simp_all
  refine ⟨b, Array.toList_inj.mp (by rw [hb]), same, ht, translated_of_mapM ?_ os⟩
  intro ⟨code, args⟩ ins hi
  simp only [Option.bind_eq_some_iff, guard] at hi
  obtain ⟨_, ok, hi⟩ := hi
  split at ok <;> try contradiction
  rename_i blocks
  have back := refs_inverse args blocks
  split at hi <;> try contradiction
  all_goals (cases hi)
  · rename_i n e; rw [List.map_eq_nil_iff.mp e]; exact .nat n
  · rename_i n e; rw [List.map_eq_nil_iff.mp e]; exact .int n
  · rename_i e
    have r := OpRel.apply e (args.map (·.slot))
    rw [back] at r
    exact r
  · rename_i t
    have r := OpRel.call t (args.map (·.slot))
    rw [back] at r
    exact r

/-! ## The link check -/

/-- A call of a module is linked when it names the callee at its symbol by
the callee's whole call target, with one argument per parameter. -/
def CallLinked (m : MidIR.Module .execution) (op : Op .execution) : Prop :=
  ∀ t, op.code = .call t → op.args.length = t.params.length ∧ m.functions[t.symbol]?.map (·.target) = some t

/-- What the link check of the translation gives. -/
theorem linkedCalls_spec {m : MidIR.Module .execution} (h : linkedCalls m = true) :
    (∀ id, m.entry = some id → ∃ f, m.functions[id]? = some f ∧ f.params.size = 0) ∧
    ∀ (i : Nat) (f : MidIR.Function .execution), m.functions[i]? = some f → f.coreId = i ∧
      ∀ b ∈ f.blocks.toList, ∀ op ∈ b.ops.toList, CallLinked m op := by
  simp only [linkedCalls, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨entry, fns⟩ := h
  refine ⟨fun id hid => ?_, fun i f hf => ?_⟩
  · rw [hid] at entry
    simp only [Option.all_some, Option.any_eq_true, Array.isEmpty_iff_size_eq_zero] at entry
    exact entry
  · have mem : (f, i) ∈ m.functions.toList.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact hf)
    have hfi := fns _ mem
    simp only [beq_iff_eq] at hfi
    refine ⟨hfi.1, fun b hb op hop t ht => ?_⟩
    have hop' := hfi.2 b hb op hop
    rw [ht] at hop'
    simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hop'

/-! ## Simulation by call depth -/

private theorem reads (vals : Array Value) : ∀ refs : List Nat,
    (refs.map (fun i => (⟨0, i⟩ : Ref))).mapM (readSlot vals.toList) = refs.mapM (vals[·]?)
  | [] => rfl
  | k :: rest => by
    simp only [List.map_cons, List.mapM_cons, readSlot, ite_true, Array.getElem?_toList, reads vals rest]

private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length :=
  fun h => (mapM_at h).1

/-- One translated instruction list: each answer of the model loop is an
answer of the execution block, when each model call answers only with values
of the linked call at the same depth. -/
theorem ops_sim (x : MidIR.Module .execution) (fs : Array LLVM.ExactProgram.Function) (d : Nat)
    (contract : ∀ (t : CallTarget) (xs : List Value) (s : Nat) (v : Value) (s' : Nat),
      (evalFn fs d t.symbol xs).run s = some (v, s') → x.functions[t.symbol]?.map (·.target) = some t →
      xs.length = t.params.length → MidIR.invoke x d t xs = some v) :
    ∀ {ops : List (Op .execution)} {inss : List Instruction}, Translated ops inss →
      (∀ op ∈ ops, CallLinked x op) →
      ∀ {vals : Array Value} {s : Nat} {vals' : Array Value} {s' : Nat},
        (modelOps (evalFn fs d) inss vals).run s = some (vals', s') →
        straightWith x.env (MidIR.invoke x d) ops vals.toList = some vals'.toList := by
  intro ops inss tr
  induction tr with
  | nil =>
    intro _ vals s vals' s' h
    simp only [modelOps, StateT.run_pure] at h
    cases h
    rfl
  | @cons op ins ops inss rel _ ih =>
    intro linked vals s vals' s' h
    simp only [modelOps, StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨v, s1⟩, step, ⟨u, s2⟩, guarded, rest⟩ := h
    have tail := ih (fun o ho => linked o (List.mem_cons_of_mem _ ho)) rest
    simp only [Array.toList_push] at tail
    suffices hv : (op.args.mapM (readSlot vals.toList)).bind
        (fun xs => Evaluation.denote x.env op.code xs (MidIR.invoke x d)) = some v by
      obtain ⟨xs, hxs, hd⟩ := Option.bind_eq_some_iff.mp hv
      simp only [straightWith, Option.bind_eq_bind, hxs, Option.bind_some, hd]
      exact tail
    have here := linked op (List.mem_cons_self ..)
    cases rel with
    | nat n =>
      simp only [modelStep, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, -⟩ := step
      simp [Evaluation.denote]
    | int n =>
      simp only [modelStep, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, -⟩ := step
      simp [Evaluation.denote]
    | apply e refs =>
      simp only [modelStep, liftM, monadLift, MonadLift.monadLift, StateT.run_lift, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨w, ⟨xs, hxs, hw⟩, rfl, -⟩ := step
      simp only [reads, hxs, Option.bind_some, Evaluation.denote, hw]
    | call t refs =>
      simp only [modelStep, liftM, monadLift, MonadLift.monadLift, StateT.run_bind, StateT.run_lift,
        Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at step
      obtain ⟨⟨xs, s3⟩, ⟨xs', hxs, same⟩, call⟩ := step
      cases Option.some.inj same
      obtain ⟨arity, target⟩ := here t rfl
      have len : xs.length = t.params.length := by
        rw [← arity, mapM_length hxs]; simp
      rw [reads, hxs, Option.bind_some]
      exact contract t xs s v s1 call target len

/-- What the translation of a module gives: its entry, its link check, its
header, and at each index the translation of the function there. -/
theorem translate_spec {m : MidIR.Module .execution} {header : LLVM.TargetHeader} {c : LLVM.ExactProgram.Code}
    (h : LLVM.ExactProgram.translate m header = some c) :
    m.entry = some c.entry ∧ linkedCalls m = true ∧ c.header = header ∧
    c.functions.size = m.functions.size ∧
    ∀ (i : Nat) (f : MidIR.Function .execution), m.functions[i]? = some f →
      ∃ g, c.functions[i]? = some g ∧ translateFn f = some g := by
  simp only [LLVM.ExactProgram.translate, bind, Option.bind_eq_some_iff, guard, Bool.and_eq_true] at h
  obtain ⟨entry, he, u, checks, fs, mapped, w, -, out⟩ := h
  split at checks <;> try contradiction
  rename_i ok
  cases Option.some.inj out
  simp only [Array.mapM_eq_mapM_toList, Functor.map, Option.map_eq_some_iff] at mapped
  obtain ⟨gs, mapped, rfl⟩ := mapped
  obtain ⟨len, each⟩ := mapM_at mapped
  refine ⟨he, ok.2, rfl, by simp [len], fun i f hf => ?_⟩
  have hf' : m.functions.toList[i]? = some f := by rw [Array.getElem?_toList]; exact hf
  have hi : i < gs.length := len ▸ (List.getElem?_eq_some_iff.mp hf').1
  exact ⟨gs[i], by simp [hi], each i f gs[i] hf' (List.getElem?_eq_getElem hi)⟩

/-- The composition of the boxed model across calls: after the translation,
each answer of the model at any call, depth and step budget is an answer of
the linked execution module at the same call and depth. The call names its
callee by the whole call target and supplies one argument per parameter. -/
theorem model_calls {x : MidIR.Module .execution} {header : LLVM.TargetHeader} {c : LLVM.ExactProgram.Code}
    (h : LLVM.ExactProgram.translate x header = some c) (d : Nat) :
    ∀ (t : CallTarget) (xs : List Value) (s : Nat) (v : Value) (s' : Nat),
      (evalFn c.functions d t.symbol xs).run s = some (v, s') →
      x.functions[t.symbol]?.map (·.target) = some t → xs.length = t.params.length →
      MidIR.invoke x d t xs = some v := by
  obtain ⟨-, linked, -, -, translated⟩ := translate_spec h
  have fns := (linkedCalls_spec linked).2
  induction d with
  | zero =>
    intro t xs s v s' hrun
    simp [LLVM.ExactProgram.evalFn.eq_1, StateT.run, failure, StateT.failure] at hrun
  | succ d ih =>
    intro t xs s v s' hrun target len
    obtain ⟨f, hf, ht⟩ : ∃ f, x.functions[t.symbol]? = some f ∧ f.target = t := by
      simpa only [Option.map_eq_some_iff] using target
    obtain ⟨g, hg, tr⟩ := translated t.symbol f hf
    obtain ⟨b, hb, params, term, ops⟩ := translateFn_shape tr
    rw [evalFn_succ] at hrun
    simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift, hg,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff] at hrun
    obtain ⟨_, _, _, _, _, _, ⟨vals', s''⟩, loop, w, res, out⟩ := hrun
    cases Option.some.inj out
    have sim := ops_sim x c.functions d ih ops
      (fun op hop => (fns _ f hf).2 b (by simp [hb]) op hop) loop
    have arity : xs.length = b.params.size := by
      rw [params, len, ← ht]; simp [MidIR.Function.target]
    simp only [MidIR.invoke, hf, bind, Option.bind_some, ht, decide_true, guard, ↓reduceIte,
      Option.pure_def]
    rw [run_block x.env _ f b ⟨0⟩ g.result hb term]
    simpa [arity, sim, Array.getElem?_toList] using res

/-- The entry of the model: its value is the observation of the linked entry
of the execution module. -/
theorem model_entry {x : MidIR.Module .execution} {header : LLVM.TargetHeader} {c : LLVM.ExactProgram.Code}
    (h : LLVM.ExactProgram.translate x header = some c) {n : Int} (hv : c.entryValue = some n) :
    (StageValidation.mid .execution).Behaves x (.integer n) := by
  obtain ⟨entry, linked, -, -, -⟩ := translate_spec h
  obtain ⟨atEntry, fns⟩ := linkedCalls_spec linked
  obtain ⟨f, hf, noParams⟩ := atEntry c.entry entry
  have symbol : f.target.symbol = c.entry := (fns _ f hf).1
  simp only [LLVM.ExactProgram.Code.entryValue, StateT.run', bind, Option.bind_eq_some_iff,
    Functor.map, Option.map_eq_some_iff] at hv
  obtain ⟨w, ⟨⟨r, s'⟩, run, rfl⟩, hw⟩ := hv
  cases r <;> simp at hw
  rw [hw] at run
  have call := model_calls h c.functions.size f.target [] 32768 (.integer n) s' (by rw [symbol]; exact run)
    (by rw [symbol, hf]; rfl) (by simp [MidIR.Function.target, noParams])
  refine (StageValidation.mid .execution).persists (n := c.functions.size) ?_
  simp only [StageValidation.mid, PackageLink.entry, entry, hf, bind, Option.bind_some]
  exact call

/-- A published boxed program composes across calls. Each answer of its
model at any call, depth and budget, where the call names its callee by the
whole call target with one argument per parameter, is the observation of
the same call of the linked execution and optimization modules. The model's
entry value is the observation of both linked entries. -/
theorem program_composes {json : Lean.Json} {main : Bool} {header : LLVM.TargetHeader}
    {req : ResourceSource.Wire.CheckedInput json main} (a : LLVM.ExactProgram.Artifact req header)
    (bytes : List UInt8) (read : LLVM.ExactProgram.parse bytes = some a.model) :
    bytes = a.model.print ∧
    (∀ (t : CallTarget) (xs : List Value) (v : Value),
      a.linked.exe.functions[t.symbol]?.map (·.target) = some t → xs.length = t.params.length →
      (∃ d s s', (evalFn a.model.functions d t.symbol xs).run s = some (v, s')) →
      (StageValidation.midCall .execution t xs).Behaves a.linked.exe v ∧
      (StageValidation.midCall .optimization t xs).Behaves a.linked.opt v) ∧
    (StageValidation.mid .execution).Behaves a.linked.exe (.integer a.value) ∧
    (StageValidation.mid .optimization).Behaves a.linked.opt (.integer a.value) := by
  have link := linked_validated a.linked
  have entry := model_entry a.lowered a.modeled
  refine ⟨(LLVM.ExactProgram.parse_sound read).2, fun t xs v target len ⟨d, s, s', run⟩ => ?_, entry,
    entry_refines optToExec link.1 entry⟩
  have exe := (StageValidation.midCall .execution t xs).persists
    (model_calls a.lowered d t xs s v s' run target len)
  exact ⟨exe, link.2.2 t xs v exe⟩

end VastitasOracle.Composition
