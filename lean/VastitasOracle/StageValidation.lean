import VastitasOracle.HostRun
import VastitasOracle.PackageLink
import VastitasOracle.FiniteEntryEvaluation
import VastitasKernel.LLVM.ExitStatus
import VastitasKernel.MidIR.StorageEntry

set_option autoImplicit false

/-! Stage validators with untrusted witnesses (#752).

An observer runs an artifact under an increasing budget, such as Core fuel or
MidIR call depth. A value once observed persists at every larger budget, so an
artifact has at most one observation. A validator receives the before and
after artifacts and a data witness: a budget for each side and the claimed
observation. Soundness holds for every witness. The meaning of each artifact
comes from its evaluator, never from a validator. -/
namespace VastitasOracle.StageValidation
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics

/-- Every value of `x` is also the value of `y`. -/
def Extends {α : Type} (x y : Option α) : Prop := ∀ v, x = some v → y = some v

theorem Extends.refl {α : Type} (x : Option α) : Extends x x := fun _ h => h

theorem Extends.none {α : Type} (y : Option α) : Extends none y := fun _ h => nomatch h

theorem Extends.trans {α : Type} {x y z : Option α} (xy : Extends x y) (yz : Extends y z) :
    Extends x z := fun v h => yz v (xy v h)

theorem Extends.bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (ab : Extends a b) (fg : ∀ x, Extends (f x) (g x)) : Extends (a.bind f) (b.bind g) := by
  intro v h
  obtain ⟨x, found, res⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨x, ab _ found, fg _ _ res⟩

private theorem forIn_extends {α β : Type} (l : List α) (init : β)
    {f g : α → β → Option (ForInStep β)} (fg : ∀ a b, Extends (f a b) (g a b)) :
    Extends (forIn l init f) (forIn l init g) := by
  induction l generalizing init with
  | nil => exact Extends.refl _
  | cons a l ih =>
    simp only [List.forIn_cons]
    refine Extends.bind (fg a init) fun r => ?_
    cases r with
    | done b => exact Extends.refl _
    | yield b => exact ih b

/-! ## MidIR call depth -/

/-- Every value that `r` resolves, `s` resolves too. -/
structure ResolverExtends (r s : Evaluation.Resolver) : Prop where
  call : ∀ t a, Extends (r t a) (s t a)
  primitive : ∀ d a, Extends (r.primitive d a) (s.primitive d a)

/-- Only a call, a pullback or a primitive consults the resolver, and it returns the resolved value. -/
private theorem denote_extends {p : Phase} (env : Environment) (op : Opcode p) (args : List Value)
    {r s : Evaluation.Resolver} (h : ResolverExtends r s) :
    Extends (Evaluation.denote env op args r) (Evaluation.denote env op args s) := by
  intro v hv
  cases op with
  | call t | callWith t _ => exact h.call _ _ _ hv
  | pullback _ t => exact h.call _ _ _ hv
  | primitive d _ _ => exact h.primitive _ _ _ hv
  | _ => exact hv

private theorem blockValues_extends {p : Phase} (env : Environment) (b : MidIR.Block p)
    {r s : Evaluation.Resolver} (h : ResolverExtends r s) (pc : Nat) (frame : HostRun.Frame) (args : List Value) :
    Extends (HostRun.blockValues (Evaluation.observeBlock r env b) pc frame args)
      (HostRun.blockValues (Evaluation.observeBlock s env b) pc frame args) := by
  simp only [HostRun.blockValues, Evaluation.observeBlock, Evaluation.observeOp, Array.toList_map, List.zipIdx_map,
    List.forIn_map, Prod.map, Option.bind_eq_bind]
  refine Extends.bind (Extends.refl _) fun _ => Extends.bind (Extends.refl _) fun _ => ?_
  refine Extends.bind (forIn_extends _ _ fun x _ => ?_) fun values => Extends.refl _
  obtain ⟨op, _⟩ := x
  exact Extends.bind (Extends.refl _) fun vals =>
    Extends.bind (denote_extends env op.code vals h) fun _ => Extends.refl _

private theorem map_extends {α β : Type} {x y : Option α} (f : α → β) (h : Extends x y) :
    Extends (x.map f) (y.map f) := by
  intro v e
  obtain ⟨a, found, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [h _ found]
  rfl

/-- A run under a storage runtime keeps its outcome when its operations may
resolve more. -/
theorem go_extends {p : Phase} {σ : Type} (host : HostRun.Host σ) (env : Environment) (bs : Array (MidIR.Block p))
    {r s : Evaluation.Resolver} (h : ResolverExtends r s) :
    ∀ (fuel pc : Nat) (frame : HostRun.Frame) (args : List Value) (state : σ),
      Extends (HostRun.go host (bs.map (Evaluation.observeBlock r env)) fuel pc frame args state)
        (HostRun.go host (bs.map (Evaluation.observeBlock s env)) fuel pc frame args state)
  | 0, _, _, _, _ => Extends.none _
  | fuel + 1, pc, frame, args, state => by
    rw [HostRun.go, HostRun.go]
    simp only [Array.getElem?_map]
    cases bs[pc]? with
    | none => exact Extends.none _
    | some b =>
      simp only [Option.map_some, Option.bind_some]
      refine Extends.bind (blockValues_extends env b h pc frame args) fun values => ?_
      have next (edge : Edge) (state : σ) := Extends.bind (Extends.refl (edge.args.mapM (values[·]?))) fun args =>
        go_extends host env bs h fuel edge.dest values args state
      simp only [Evaluation.observeBlock]
      cases b.term with
      | ret _ _ => exact Extends.refl _
      | jump edge => exact next edge state
      | branch choice yes no =>
        dsimp only
        split
        · exact next _ _
        · exact Extends.none _
      | invoke site normal failed => exact Extends.bind (Extends.refl _) fun _ => map_extends _ (next _ _)
      | fail => exact Extends.refl _

/-- What a run leaves stays when its operations may resolve more. -/
theorem trace_extends {p : Phase} (env : Environment) (bs : Array (MidIR.Block p)) {r s : Evaluation.Resolver}
    (h : ResolverExtends r s) :
    ∀ (fuel pc : Nat) (frame : HostRun.Frame) (args : List Value) (seen : Evaluation.Trace),
      Extends (Evaluation.traceGraph.go (bs.map (Evaluation.observeBlock r env)) fuel pc frame args seen)
        (Evaluation.traceGraph.go (bs.map (Evaluation.observeBlock s env)) fuel pc frame args seen)
  | 0, _, _, _, _ => Extends.none _
  | fuel + 1, pc, frame, args, seen => by
    rw [HostRun.trace_step, HostRun.trace_step]
    simp only [Array.getElem?_map]
    cases bs[pc]? with
    | none => exact Extends.none _
    | some b =>
      simp only [Option.map_some, Option.bind_some]
      refine Extends.bind (blockValues_extends env b h pc frame args) fun values => ?_
      have next (edge : Edge) (seen : Evaluation.Trace) :=
        Extends.bind (Extends.refl (edge.args.mapM (values[·]?))) fun args =>
          trace_extends env bs h fuel edge.dest values args seen
      simp only [Evaluation.observeBlock]
      cases b.term with
      | ret _ _ => exact Extends.refl _
      | jump edge => exact next edge _
      | invoke _ edge _ => exact Extends.bind (Extends.refl _) fun _ => next edge _
      | branch choice yes no =>
        dsimp only
        split
        · exact next _ _
        · exact Extends.none _
      | fail => exact Extends.refl _

/-- The step bound of a graph depends on its jumps only. -/
theorem graphSteps_observed {p : Phase} (env : Environment) (bs : Array (MidIR.Block p)) (r s : Evaluation.Resolver) :
    Evaluation.graphSteps (bs.map (Evaluation.observeBlock r env)) =
      Evaluation.graphSteps (bs.map (Evaluation.observeBlock s env)) := by
  simp only [Evaluation.graphSteps, Array.toList_map, List.zipIdx_map, List.any_map, Array.size_map,
    Function.comp_def, Prod.map, Evaluation.observeBlock]

/-- A function body keeps each result when its operations may resolve more. -/
theorem runWith_extends {p : Phase} (env : Environment) (f : MidIR.Function p)
    {r s : MidIR.Resolver} (h : ResolverExtends r s) (args : List Value) :
    Extends (MidIR.runWith env f r args) (MidIR.runWith env f s args) := by
  rw [← MidIR.checked_runWith, ← MidIR.checked_runWith]
  simp only [Evaluation.runWith, HostRun.runGraph_accept, graphSteps_observed env f.blocks r s]
  exact Extends.bind (go_extends HostRun.accept env f.blocks h _ _ _ _ _) fun _ => Extends.refl _

/-- A successful invocation keeps its value at every larger call depth. -/
theorem invoke_extends {p : Phase} (m : MidIR.Module p) (depth : Nat) (target : CallTarget)
    (args : List Value) : Extends (MidIR.invoke m depth target args) (MidIR.invoke m (depth + 1) target args) := by
  induction depth generalizing target args with
  | zero => exact Extends.none _
  | succ depth ih =>
    simp only [MidIR.invoke]
    refine Extends.bind (Extends.refl _) fun f => Extends.bind (Extends.refl _) fun _ => ?_
    exact runWith_extends m.env f (r := ⟨MidIR.invoke m depth, MidIR.primitiveValue m⟩) (s := ⟨MidIR.invoke m (depth + 1), MidIR.primitiveValue m⟩) ⟨fun t a => ih t a, fun _ _ => Extends.refl _⟩ args

private theorem resolver_extends {p : Phase} (m : MidIR.Module p) (depth : Nat) :
    ResolverExtends ⟨Evaluation.invoke m depth, Evaluation.primitiveValue m⟩
      ⟨Evaluation.invoke m (depth + 1), Evaluation.primitiveValue m⟩ :=
  ⟨fun t a => by
    dsimp only
    rw [MidIR.checked_invoke, MidIR.checked_invoke]
    exact invoke_extends m depth t a, fun _ _ => Extends.refl _⟩

/-- The run of the entry of a module stays at every larger call depth. -/
theorem traceEntry_extends {p : Phase} (m : MidIR.Module p) : ∀ depth,
    Extends (StorageEntry.traceEntry m depth) (StorageEntry.traceEntry m (depth + 1))
  | 0 => Extends.none _
  | depth + 1 => by
    refine Extends.bind (Extends.refl _) fun _ => Extends.bind (Extends.refl _) fun f => ?_
    simp only [Evaluation.traceWith, Evaluation.traceGraph,
      graphSteps_observed m.env f.blocks ⟨Evaluation.invoke m depth, Evaluation.primitiveValue m⟩
        ⟨Evaluation.invoke m (depth + 1), Evaluation.primitiveValue m⟩]
    exact trace_extends m.env f.blocks (resolver_extends m depth) _ _ _ _ _

/-- The run of the entry of a module under a storage runtime. As in
`Evaluation.invoke`, the entry takes one level of the call depth. -/
def hostEntry {σ : Type} (host : HostRun.Host σ) (m : MidIR.Module .execution) (state : σ) :
    Nat → Option (HostRun.Outcome Value)
  | 0 => none
  | depth + 1 => do
    let f ← m.functions[← m.entry]?
    let blocks := f.blocks.map (Evaluation.observeBlock ⟨Evaluation.invoke m depth, Evaluation.primitiveValue m⟩ m.env)
    HostRun.go host blocks (Evaluation.graphSteps blocks) 0 {} [] state

theorem hostEntry_extends {σ : Type} (host : HostRun.Host σ) (m : MidIR.Module .execution) (state : σ) : ∀ depth,
    Extends (hostEntry host m state depth) (hostEntry host m state (depth + 1))
  | 0 => Extends.none _
  | depth + 1 => by
    refine Extends.bind (Extends.refl _) fun _ => Extends.bind (Extends.refl _) fun f => ?_
    dsimp only
    rw [graphSteps_observed m.env f.blocks ⟨Evaluation.invoke m depth, Evaluation.primitiveValue m⟩
      ⟨Evaluation.invoke m (depth + 1), Evaluation.primitiveValue m⟩]
    exact go_extends host m.env f.blocks (resolver_extends m depth) _ _ _ _ _

/-! ## Observers, refinement and the generic validator -/

/-- The semantics of one artifact kind, run under a budget. -/
structure Observer (α O : Type) where
  run : α → Nat → Option O
  mono : ∀ a n, Extends (run a n) (run a (n + 1))

/-- `a` has observation `o`: from some budget on, every run returns `o`. -/
def Observer.Behaves {α O : Type} (s : Observer α O) (a : α) (o : O) : Prop :=
  ∃ bound, ∀ n, bound ≤ n → s.run a n = some o

theorem Observer.persists {α O : Type} (s : Observer α O) {a : α} {n : Nat} {o : O}
    (h : s.run a n = some o) : s.Behaves a o := by
  refine ⟨n, fun k le => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact h
  | succ d ih => exact s.mono a (n + d) o ih

/-- An artifact has at most one observation. -/
theorem Observer.unique {α O : Type} (s : Observer α O) {a : α} {o o' : O}
    (h : s.Behaves a o) (h' : s.Behaves a o') : o = o' := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := h'
  have x := hb (b + b') (Nat.le_add_right _ _)
  rw [hb' (b + b') (Nat.le_add_left _ _)] at x
  exact (Option.some.inj x).symm

/-- `after` refines `before`: it has an observation, and each of its
observations is one of `before`. -/
def Refines {α β O : Type} (B : α → O → Prop) (A : β → O → Prop) (before : α) (after : β) : Prop :=
  (∃ o, A after o) ∧ ∀ o, A after o → B before o

theorem Refines.trans {α β γ O : Type} {B : α → O → Prop} {M : β → O → Prop} {A : γ → O → Prop}
    {x : α} {y : β} {z : γ} (xy : Refines B M x y) (yz : Refines M A y z) : Refines B A x z :=
  ⟨yz.1, fun o h => xy.2 o (yz.2 o h)⟩

/-- Untrusted data: a budget for each artifact and the claimed observation.
Neither the compiler nor any other producer is trusted for it. -/
structure Witness (O : Type) where
  before : Nat
  after : Nat
  observation : O
  deriving Repr, DecidableEq

/-- Run both artifacts under the witnessed budgets and compare each result
with the claimed observation. -/
def validate {α β O : Type} [DecidableEq O] (S : Observer α O) (T : Observer β O)
    (before : α) (after : β) (w : Witness O) : Bool :=
  decide (S.run before w.before = some w.observation) && decide (T.run after w.after = some w.observation)

theorem validate_iff {α β O : Type} [DecidableEq O] (S : Observer α O) (T : Observer β O)
    (before : α) (after : β) (w : Witness O) :
    validate S T before after w = true ↔
      S.run before w.before = some w.observation ∧ T.run after w.after = some w.observation := by
  simp [validate]

/-- Soundness for every witness: acceptance implies that `after` refines
`before`, and both artifacts have exactly the claimed observation. -/
theorem validate_sound {α β O : Type} [DecidableEq O] (S : Observer α O) (T : Observer β O)
    (before : α) (after : β) (w : Witness O) (h : validate S T before after w = true) :
    Refines S.Behaves T.Behaves before after ∧
      S.Behaves before w.observation ∧ T.Behaves after w.observation := by
  obtain ⟨hs, ht⟩ := (validate_iff S T before after w).mp h
  have bs := S.persists hs
  have bt := T.persists ht
  exact ⟨⟨⟨_, bt⟩, fun o ho => T.unique bt ho ▸ bs⟩, bs, bt⟩

/-- A witness that claims any other observation is rejected, whatever its budgets. -/
theorem validate_rejects {α β O : Type} [DecidableEq O] (S : Observer α O) (T : Observer β O)
    (before : α) (after : β) (w w' : Witness O) (h : validate S T before after w = true)
    (other : w'.observation ≠ w.observation) : validate S T before after w' = false := by
  cases h' : validate S T before after w' with
  | false => rfl
  | true =>
    exact absurd (T.unique (validate_sound S T before after w' h').2.2
      (validate_sound S T before after w h).2.2) other

/-- Read the observation through a partial map, such as the projection of an
Int to a process status. -/
def Observer.map {α O P : Type} (s : Observer α O) (f : O → Option P) : Observer α P where
  run a n := (s.run a n).bind f
  mono a n := Extends.bind (s.mono a n) fun _ => Extends.refl _

theorem Observer.map_behaves {α O P : Type} (s : Observer α O) (f : O → Option P) {a : α} {o : O} {q : P}
    (h : s.Behaves a o) (fo : f o = some q) : (s.map f).Behaves a q := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun n le => by simp [Observer.map, hb n le, fo]⟩

theorem Observer.behaves_of_map {α O P : Type} (s : Observer α O) (f : O → Option P) {a : α} {q : P}
    (h : (s.map f).Behaves a q) : ∃ o, s.Behaves a o ∧ f o = some q := by
  obtain ⟨b, hb⟩ := h
  have hq := hb b (Nat.le_refl _)
  simp only [Observer.map] at hq
  obtain ⟨o, ho, fo⟩ := Option.bind_eq_some_iff.mp hq
  exact ⟨o, s.persists ho, fo⟩

/-- Refinement survives reading both sides through the same map. -/
theorem Refines.map {α β O P : Type} {S : Observer α O} {T : Observer β O} (f : O → Option P)
    {before : α} {after : β} (r : Refines S.Behaves T.Behaves before after)
    (some : ∃ q, (T.map f).Behaves after q) :
    Refines (S.map f).Behaves (T.map f).Behaves before after := by
  refine ⟨some, fun q hq => ?_⟩
  obtain ⟨o, ho, fo⟩ := T.behaves_of_map f hq
  exact S.map_behaves f (r.2 o ho) fo

/-! ## Core and MidIR closed entries -/

/-- The Core entry with fuel as its budget. -/
def core : Observer Core.Module Value where
  run := LLVM.FiniteCost.coreEntry
  mono m n v h := by
    simp only [LLVM.FiniteCost.coreEntry, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨id, main, f, found, args, bound, result⟩ := h
    exact ⟨id, main, f, found, args, bound, FiniteEntryEvaluation.eval_succ result⟩

/-- The linked MidIR entry with call depth as its budget. -/
def mid (p : Phase) : Observer (MidIR.Module p) Value where
  run := PackageLink.entry
  mono m n := by
    simp only [PackageLink.entry]
    exact Extends.bind (Extends.refl _) fun _ => Extends.bind (Extends.refl _) fun f =>
      invoke_extends m n f.target []

/-- The process status of a returned Int: its residue modulo 256. -/
def status : Value → Option UInt32
  | .integer n => some (LLVM.exitStatus n).toUInt32
  | _ => none

/-- An observer that ignores its budget, for an artifact evaluated in full. -/
def total {α O : Type} (run : α → Option O) : Observer α O where
  run a _ := run a
  mono _ _ := Extends.refl _

theorem total_behaves {α O : Type} (run : α → Option O) (a : α) (o : O) :
    (total run).Behaves a o ↔ run a = some o :=
  ⟨fun ⟨b, h⟩ => h b (Nat.le_refl _), fun h => ⟨0, fun _ _ => h⟩⟩

/-- Bytes observed through a parser: the observation of the parsed module. -/
def parsed {C O : Type} (parse : List UInt8 → Option C) (s : Observer C O) : Observer (List UInt8) O where
  run bytes n := (parse bytes).bind (s.run · n)
  mono _ n := Extends.bind (Extends.refl _) fun c => s.mono c n

/-- Bytes that parse to a module have exactly its observations. -/
theorem parsed_behaves {C O : Type} {parse : List UInt8 → Option C} (s : Observer C O)
    {bytes : List UInt8} {c : C} (read : parse bytes = some c) (o : O) :
    (parsed parse s).Behaves bytes o ↔ s.Behaves c o := by
  simp [Observer.Behaves, parsed, read]

/-! ## Functions over finite domains -/

/-- A Core function applied to an argument list in a module, with fuel as its
budget. The function is data of the point, and its body runs in that module. -/
def coreFunction (f : Core.Function) (args : List Value) : Observer Core.Module Value where
  run m fuel := (bindArguments f.parameters args).bind fun ctx => eval m fuel ctx f.body
  mono _ _ := Extends.bind (Extends.refl _) fun _ _ h => FiniteEntryEvaluation.eval_succ h

/-- A linked MidIR call with call depth as its budget. The call checks the
callee's whole target, so the point fixes the function identity. -/
def midCall (p : Phase) (target : CallTarget) (args : List Value) : Observer (MidIR.Module p) Value where
  run m depth := MidIR.invoke m depth target args
  mono m n := invoke_extends m n target args

/-- Validate at each listed point. A point pairs an argument of the before
artifact with its representation in the after artifact, and the witness has
one entry for each point, in order. -/
def validateAt {α β A B O : Type} [DecidableEq O] (S : A → Observer α O) (T : B → Observer β O)
    (points : List (A × B)) (before : α) (after : β) (w : List (Witness O)) : Bool :=
  w.length == points.length && (points.zip w).all fun x => validate (S x.1.1) (T x.1.2) before after x.2

private theorem zip_partner {A B : Type} : ∀ (xs : List A) (ys : List B), ys.length = xs.length →
    ∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, _, h => nomatch h
  | x :: xs, [], h, _, _ => nomatch h
  | x :: xs, y :: ys, h, z, hz => by
    rcases List.mem_cons.mp hz with rfl | tail
    · exact ⟨y, List.mem_cons_self ..⟩
    · obtain ⟨y', hy'⟩ := zip_partner xs ys (Nat.succ.inj h) z tail
      exact ⟨y', List.mem_cons_of_mem _ hy'⟩

/-- Soundness for every witness list: acceptance gives refinement at every
listed point. -/
theorem validateAt_sound {α β A B O : Type} [DecidableEq O] (S : A → Observer α O)
    (T : B → Observer β O) (points : List (A × B)) (before : α) (after : β) (w : List (Witness O))
    (h : validateAt S T points before after w = true) :
    ∀ p ∈ points, Refines (S p.1).Behaves (T p.2).Behaves before after := by
  simp only [validateAt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro p hp
  obtain ⟨x, hx⟩ := zip_partner points w h.1 p hp
  exact (validate_sound _ _ _ _ _ (h.2 _ hx)).1

private theorem zip_map_self {A W : Type} (f : A → W) (g : A × W → Bool) : ∀ xs : List A,
    (xs.zip (xs.map f)).all g = xs.all fun x => g (x, f x)
  | [] => rfl
  | x :: xs => by simp [List.zip_cons_cons, zip_map_self f g xs]

/-- A witness list built point by point passes when each point passes. -/
theorem validateAt_of_forall {α β A B O : Type} [DecidableEq O] (S : A → Observer α O)
    (T : B → Observer β O) (points : List (A × B)) (before : α) (after : β)
    (f : A × B → Witness O) (h : ∀ p ∈ points, validate (S p.1) (T p.2) before after (f p) = true) :
    validateAt S T points before after (points.map f) = true := by
  simp only [validateAt, List.length_map, beq_self_eq_true, Bool.true_and, zip_map_self,
    List.all_eq_true]
  exact h

end VastitasOracle.StageValidation
