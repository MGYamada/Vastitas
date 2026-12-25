import VastitasOracle.MidIR
import VastitasKernel.LLVM.ExitStatus

set_option autoImplicit false

/-! Runs of a MidIR graph under a storage runtime.

A storage call of the execution phase ends its block. The runtime decides
whether the call succeeds, and the run follows the normal or the failure edge.
A false guard of storage with run-time extents ends the run without a call. `go`
interprets the blocks for any runtime. A run in which every call succeeds
determines all others: each runtime performs the same calls in order up to its
first failure (`go_trace`). -/
namespace VastitasOracle.HostRun
open VastitasKernel VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open MidIR.StorageEffects (Call Site)
open MidIR.Evaluation (SemanticBlock Trace)

/-- A storage runtime: the next state and whether the call succeeded. A state
that counts calls gives any sequence of responses. -/
abbrev Host (σ : Type) := σ → Call → σ × Bool

/-- The runtime in which every call succeeds. -/
def accept : Host Unit := fun _ _ => ((), true)

/-- What a run leaves: the calls in order, and its value unless a failed call or
a refusal stopped it. -/
abbrev Outcome (α : Type) := List Call × Option α

/-- Perform the calls of an ordered list up to the first failure. When all of
them succeed, the run leaves `result`, which a program that stops at a guard does
not have. -/
def runCalls {σ α : Type} (host : Host σ) (result : Option α) : σ → List Call → Outcome α
  | _, [] => ([], result)
  | state, call :: rest => match host state call with
    | (next, true) => (call :: (runCalls host result next rest).1, (runCalls host result next rest).2)
    | (_, false) => ([call], none)

theorem runCalls_accept {α : Type} (result : Option α) : ∀ calls, runCalls accept result () calls = (calls, result)
  | [] => rfl
  | call :: rest => by
    change (call :: (runCalls accept result () rest).1, (runCalls accept result () rest).2) = _
    rw [runCalls_accept result rest]

/-- The performed calls are a prefix of the list. A run that did not perform all
of them stopped at its last call, which failed. -/
theorem runCalls_prefix {σ α : Type} (host : Host σ) (result : Option α) : ∀ calls state,
    (runCalls host result state calls).1 <+: calls ∧
      ((runCalls host result state calls).2 = result ∧ (runCalls host result state calls).1 = calls ∨
        (runCalls host result state calls).2 = none ∧ (runCalls host result state calls).1 ≠ [])
  | [], _ => ⟨List.prefix_refl _, .inl ⟨rfl, rfl⟩⟩
  | call :: rest, state => by
    simp only [runCalls]
    split
    next next _ =>
      obtain ⟨before, out⟩ := runCalls_prefix host result rest next
      refine ⟨List.cons_prefix_cons.mpr ⟨rfl, before⟩, ?_⟩
      rcases out with ⟨value, all⟩ | ⟨stopped, _⟩
      · exact .inl ⟨value, by simp [all]⟩
      · exact .inr ⟨stopped, by simp⟩
    next => exact ⟨List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩, .inr ⟨rfl, by simp⟩⟩

/-! ## Graphs -/

abbrev Frame := Std.HashMap Ref Value

/-- The values after the operations of a block. -/
def blockValues (block : SemanticBlock) (pc : Nat) (frame : Frame) (args : List Value) : Option Frame := do
  guard (args.length == block.params.size)
  let mut values := frame
  for (arg, i) in args.zipIdx do
    values := values.insert ⟨pc, i⟩ arg
  for (op, i) in block.ops.toList.zipIdx do
    let vals ← op.args.mapM (values[·]?)
    let value ← op.eval vals
    values := values.insert ⟨pc, block.params.size + i⟩ value
  return values

/-- Run the blocks from `pc` under a storage runtime, with fuel as the budget. A
call takes the extents that its site reads from the values of the run. -/
def go {σ : Type} (host : Host σ) (blocks : Array SemanticBlock) :
    Nat → Nat → Frame → List Value → σ → Option (Outcome Value)
  | 0, _, _, _, _ => none
  | fuel + 1, pc, frame, args, state =>
    (blocks[pc]?).bind fun block => (blockValues block pc frame args).bind fun values =>
      let next (edge : Edge) (state : σ) :=
        (edge.args.mapM (values[·]?)).bind fun args => go host blocks fuel edge.dest values args state
      match block.term with
      | .ret _ ref => (values[ref]?).map fun value => ([], some value)
      | .jump edge => next edge state
      | .branch choice yes no => match values[choice]? with
        | some (.boolean b) => next (if b then yes else no) state
        | _ => none
      | .invoke site normal failed => (site.call (Evaluation.readExtent values)).bind fun call =>
        (next (if (host state call).2 then normal else failed) (host state call).1).map fun out =>
          (call :: out.1, out.2)
      | .fail .. => some ([], none)

/-- One step of the evaluator of the compiler. -/
theorem trace_step (blocks : Array SemanticBlock) (fuel pc : Nat) (frame : Frame) (args : List Value)
    (seen : Trace) :
    Evaluation.traceGraph.go blocks (fuel + 1) pc frame args seen =
      (blocks[pc]?).bind fun block => (blockValues block pc frame args).bind fun values =>
        let next (edge : Edge) (seen : Trace) := (edge.args.mapM (values[·]?)).bind fun args =>
          Evaluation.traceGraph.go blocks fuel edge.dest values args seen
        match block.term with
        | .ret _ ref => (values[ref]?).map fun value => (seen.enter pc block values).close (some value)
        | .jump edge => next edge (seen.enter pc block values)
        | .invoke site edge _ => (site.call (Evaluation.readExtent values)).bind fun call =>
          next edge ((seen.enter pc block values).perform call)
        | .branch choice yes no => match values[choice]? with
          | some (.boolean b) => next (if b then yes else no) (seen.enter pc block values)
          | _ => none
        | .fail .. => some ((seen.enter pc block values).close none) := by
  rw [Evaluation.traceGraph.go]
  simp only [blockValues, Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some]
  refine congrArg _ (funext fun block => congrArg _ (funext fun _ => ?_))
  congr 1
  funext _
  congr 1
  funext values
  cases block.term with
  | ret _ ref => dsimp only; cases values[ref]? <;> rfl
  | branch choice yes no =>
    dsimp only
    cases values[choice]? with
    | none => rfl
    | some v => cases v <;> rfl
  | _ => rfl

/-- Every failure edge leads to an empty block that ends in `fail`. -/
def Stops (blocks : Array SemanticBlock) : Prop :=
  ∀ (i : Nat) (block : SemanticBlock) (site : Site Ref) (normal failed : Edge), blocks[i]? = some block →
    block.term = .invoke site normal failed →
    failed.args = [] ∧ ∃ token, blocks[failed.dest]? = some ⟨#[], #[], .fail token none, []⟩

private theorem go_stop {σ : Type} (host : Host σ) {blocks : Array SemanticBlock} {i : Nat} {token : Token}
    (at_ : blocks[i]? = some ⟨#[], #[], .fail token none, []⟩) (fuel : Nat) (frame : Frame) (state : σ) :
    go host blocks (fuel + 1) i frame [] state = some ([], none) := by
  simp [go, at_, blockValues, guard]

/-- A run of the compiler's evaluator, in which every call succeeds, determines
the run under each runtime: the calls of the run in order up to the first
failure, then the value when there was none and no guard stopped the run. -/
theorem go_trace {blocks : Array SemanticBlock} (stops : Stops blocks) :
    ∀ (fuel pc : Nat) (frame : Frame) (args : List Value) (seen t : Trace),
      Evaluation.traceGraph.go blocks fuel pc frame args seen = some t →
      ∃ calls, t.calls = seen.calls.reverse ++ calls ∧ ∀ {σ : Type} (host : Host σ) (state : σ),
        go host blocks fuel pc frame args state = some (runCalls host t.value state calls)
  | 0, _, _, _, _, _, h => by simp [Evaluation.traceGraph.go] at h
  | fuel + 1, pc, frame, args, seen, t, h => by
    rw [trace_step] at h
    obtain ⟨block, at_, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨values, bound, h⟩ := Option.bind_eq_some_iff.mp h
    have follow {edge : Edge} {seen : Trace} (h : ((edge.args.mapM (values[·]?)).bind fun args =>
        Evaluation.traceGraph.go blocks fuel edge.dest values args seen) = some t) :
        ∃ calls, t.calls = seen.calls.reverse ++ calls ∧ ∀ {σ : Type} (host : Host σ) (state : σ),
          ((edge.args.mapM (values[·]?)).bind fun args => go host blocks fuel edge.dest values args state) =
            some (runCalls host t.value state calls) := by
      obtain ⟨xs, read, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨calls, same, runs⟩ := go_trace stops fuel _ _ _ _ _ h
      exact ⟨calls, same, fun host state => by rw [read]; exact runs host state⟩
    dsimp only at h
    cases term : block.term with
    | ret token ref =>
      simp only [term, Option.map_eq_some_iff] at h
      obtain ⟨value, read, rfl⟩ := h
      refine ⟨[], by simp [Trace.close, Trace.enter], fun host state => ?_⟩
      simp [go, at_, bound, term, read, Trace.close, runCalls]
    | jump edge =>
      simp only [term] at h
      obtain ⟨calls, same, runs⟩ := follow h
      refine ⟨calls, same, fun host state => ?_⟩
      simp only [go, at_, bound, term, Option.bind_some]
      exact runs host state
    | branch choice yes no =>
      simp only [term] at h
      split at h
      next b read =>
        obtain ⟨calls, same, runs⟩ := follow h
        refine ⟨calls, same, fun host state => ?_⟩
        simp only [go, at_, bound, term, Option.bind_some, read]
        exact runs host state
      next => cases h
    | invoke site normal failed =>
      simp only [term] at h
      obtain ⟨call, performed, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨calls, same, runs⟩ := follow h
      refine ⟨call :: calls, by simpa [Trace.perform, Trace.enter] using same, fun host state => ?_⟩
      simp only [go, at_, bound, term, Option.bind_some, performed, runCalls]
      cases answer : host state call with
      | mk next ok =>
        cases ok with
        | true => simp only [ite_true, runs host next, Option.map_some]
        | false =>
          obtain ⟨none, token, stop⟩ := stops pc block site normal failed at_ term
          obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := by
            cases fuel with
            | zero =>
              obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
              simp [Evaluation.traceGraph.go] at h
            | succ k => exact ⟨k, rfl⟩
          simp [none, go_stop host stop]
    | fail =>
      simp only [term, Option.some.injEq] at h
      subst h
      refine ⟨[], by simp [Trace.close, Trace.enter], fun host state => ?_⟩
      simp [go, at_, bound, term, Trace.close, runCalls]

/-- The value of the compiler's evaluator is that of the run in which every
call succeeds. -/
theorem trace_value (blocks : Array SemanticBlock) : ∀ (fuel pc : Nat) (frame : Frame) (args : List Value)
    (seen : Trace), (Evaluation.traceGraph.go blocks fuel pc frame args seen).bind Trace.value =
      (go accept blocks fuel pc frame args ()).bind Prod.snd
  | 0, _, _, _, _ => rfl
  | fuel + 1, pc, frame, args, seen => by
    rw [trace_step, go]
    rw [Option.bind_assoc, Option.bind_assoc]
    refine congrArg _ (funext fun block => ?_)
    rw [Option.bind_assoc, Option.bind_assoc]
    refine congrArg _ (funext fun values => ?_)
    have next (edge : Edge) (seen : Trace) : (((edge.args.mapM (values[·]?)).bind fun args =>
        Evaluation.traceGraph.go blocks fuel edge.dest values args seen).bind Trace.value) =
        ((edge.args.mapM (values[·]?)).bind fun args => go accept blocks fuel edge.dest values args ()).bind
          Prod.snd := by
      rw [Option.bind_assoc, Option.bind_assoc]
      exact congrArg _ (funext fun args => trace_value blocks fuel edge.dest values args seen)
    dsimp only
    cases block.term with
    | ret _ ref => dsimp only; cases values[ref]? <;> rfl
    | jump edge => exact next edge _
    | branch choice yes no =>
      dsimp only
      split
      · exact next _ _
      · rfl
    | invoke site normal failed =>
      dsimp only
      rw [Option.bind_assoc, Option.bind_assoc]
      refine congrArg _ (funext fun call => ?_)
      simp only [accept, ite_true]
      rw [next normal, Option.bind_map]
      rfl
    | fail => rfl

theorem runGraph_accept (blocks : Array SemanticBlock) (args : List Value) :
    Evaluation.runGraph blocks args =
      (go accept blocks (Evaluation.graphSteps blocks) 0 {} args ()).bind Prod.snd :=
  trace_value blocks _ 0 {} args {}

end VastitasOracle.HostRun
