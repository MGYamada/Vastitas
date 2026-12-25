import VastitasOracle.CompositionStraight

set_option autoImplicit false

/-! Stage validators for the functions of a published module (#752).

A program and a library hold functions with arguments. The validators run at
any finite list of points. A point is an argument list of the parameter types
with the words that represent it in the model: a tag of a finite sort is its
ordinal in the declared tag list, and any other value is itself. The
observation at the LLVM level reads a returned word back as the value that it
represents. -/
namespace VastitasOracle.StageValidation
open VastitasKernel VastitasKernel.Indexed
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.Composition (Straight straight_computes)

/-- Read a model value of a type back as the value that it represents. -/
def readBack (env : Environment) : VastitasKernel.MidIR.Ty → Value → Option Value
  | .finite sort, .natural n => (FiniteSort.tags env sort).bind (·[n]?.map (.finiteTag sort))
  | .finite _, _ => none
  | _, w => some w

/-- Reading a representation back gives the represented value. -/
theorem readBack_represents {env : Environment} {t : VastitasKernel.MidIR.Ty} {v w : Value} (typed : HasTy env t v)
    (rep : FlowRefinement.Represents env t v w) : readBack env t w = some v := by
  by_cases scalar : Composition.Scalar t = true
  · obtain rfl := (Composition.represents_scalar scalar typed).mp rep
    cases t <;> first | rfl | cases scalar
  · cases t
    case finite sort =>
      obtain ⟨tags, tag, n, known, rfl, position, rfl⟩ := rep
      obtain ⟨inside, is, -⟩ := List.idxOf?_eq_some_iff.mp position
      simp [readBack, known, List.getElem?_eq_getElem inside, is]
    all_goals first | exact absurd rfl scalar | exact typed.elim

/-- A call of a function of the model with call depth as its budget. -/
def modelCall (i : Nat) (ws : List Value) : Observer LLVM.ExactFlow.Code Value where
  run c depth := FlowRefinement.invoke c depth i ws
  mono c depth := Composition.model_stable c depth i ws

/-- Every listed point has a witness, so the list has one. -/
theorem validateAt_exists {α β A B O : Type} [DecidableEq O] (S : A → Observer α O) (T : B → Observer β O)
    (before : α) (after : β) : ∀ points : List (A × B),
    (∀ x ∈ points, ∃ w, validate (S x.1) (T x.2) before after w = true) →
      ∃ w, validateAt S T points before after w = true
  | [], _ => ⟨[], rfl⟩
  | x :: points, each => by
    obtain ⟨w, head⟩ := each x List.mem_cons_self
    obtain ⟨ws, tail⟩ := validateAt_exists S T before after points fun y mem => each y (List.mem_cons_of_mem _ mem)
    simp only [validateAt, Bool.and_eq_true, beq_iff_eq] at tail
    exact ⟨w :: ws, by simp [validateAt, tail.1, head, tail.2]⟩

section Functions
variable {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
  {header : LLVM.TargetHeader}

/-- At one point all five levels return the same value for one budget. -/
private theorem point (a : LLVM.ExactFlow.Artifact req header) {i id : Nat} {fn : Core.Function}
    {f : MidIR.Function .execution} (atId : a.linked.originals[i]? = some id)
    (atSlot : a.linked.exe.functions[i]? = some f)
    (found : (MidIR.PackageLink.functions req)[id]? = some fn)
    (straight : Straight (MidIR.PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id)
    (bytes : List UInt8) (read : LLVM.ExactFlow.parse bytes = some a.model) {xs ws : List Value}
    (typed : Typed a.linked.exe.env f.params.toList xs)
    (rel : FlowRefinement.Values a.linked.exe.env f.params.toList xs ws) :
    ∃ (n : Nat) (o : Value),
      (coreFunction fn xs).run (MidIR.PackageLink.core req) n = some o ∧
      (midCall .optimization f.target xs).run a.linked.opt n = some o ∧
      (midCall .execution f.target xs).run a.linked.exe n = some o ∧
      ((modelCall i ws).map (readBack a.linked.exe.env f.result)).run a.model n = some o ∧
      ((parsed LLVM.ExactFlow.parse (modelCall i ws)).map (readBack a.linked.exe.env f.result)).run bytes n =
        some o := by
  obtain ⟨-, v, ⟨fn', act, hit, bound, fuel, core⟩, hv, ⟨depth, phases⟩, model⟩ :=
    (straight_computes a atId atSlot straight).2 xs typed
  cases Option.some.inj ((Composition.functions_find a.linked.accounted found).symm.trans hit)
  obtain ⟨w, rep, ⟨height, value⟩, -⟩ := model ws rel
  let n := max fuel (max depth height)
  have hf : fuel ≤ n := Nat.le_max_left ..
  have hd : depth ≤ n := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hh : height ≤ n := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have called : ((modelCall i ws).map (readBack a.linked.exe.env f.result)).run a.model n = some v := by
    simp [Observer.map, modelCall, value n hh, readBack_represents hv rep]
  exact ⟨n, v, by simp [coreFunction, bound, core n hf], (phases n hd).1, (phases n hd).2, called,
    by simpa [Observer.map, parsed, read] using called⟩

/-- Each stage of a published module accepts a witness list for each straight
function at every finite list of points of its parameter types. For each
argument list of those types the bytes refine the Core function. -/
theorem function_validated (a : LLVM.ExactFlow.Artifact req header) {i id : Nat} {fn : Core.Function}
    {f : MidIR.Function .execution} (atId : a.linked.originals[i]? = some id)
    (atSlot : a.linked.exe.functions[i]? = some f)
    (found : (MidIR.PackageLink.functions req)[id]? = some fn)
    (straight : Straight (MidIR.PackageLink.functions req) (LLVM.ExactFlow.observedEntry req) id)
    (bytes : List UInt8) (read : LLVM.ExactFlow.parse bytes = some a.model)
    (points : List (List Value × List Value))
    (typed : ∀ x ∈ points, Typed a.linked.exe.env f.params.toList x.1 ∧
      FlowRefinement.Values a.linked.exe.env f.params.toList x.1 x.2) :
    let back := readBack a.linked.exe.env f.result
    let atModel := fun ws => (modelCall i ws).map back
    let atBytes := fun ws => (parsed LLVM.ExactFlow.parse (modelCall i ws)).map back
    (∃ w, validateAt (coreFunction fn) (midCall .optimization f.target) (points.map fun x => (x.1, x.1))
      (MidIR.PackageLink.core req) a.linked.opt w = true) ∧
    (∃ w, validateAt (midCall .optimization f.target) (midCall .execution f.target) (points.map fun x => (x.1, x.1))
      a.linked.opt a.linked.exe w = true) ∧
    (∃ w, validateAt (midCall .execution f.target) atModel points a.linked.exe a.model w = true) ∧
    (∃ w, validateAt atModel atBytes (points.map fun x => (x.2, x.2)) a.model bytes w = true) ∧
    ∀ x ∈ points, Refines (coreFunction fn x.1).Behaves (atBytes x.2).Behaves (MidIR.PackageLink.core req) bytes := by
  have each : ∀ x ∈ points, _ := fun x mem =>
    point a atId atSlot found straight bytes read (typed x mem).1 (typed x mem).2
  have lift {S T : List Value × List Value → List Value} {α β : Type} {F : List Value → Observer α Value}
      {G : List Value → Observer β Value} {before : α} {after : β}
      (one : ∀ x ∈ points, ∃ n o, (F (S x)).run before n = some o ∧ (G (T x)).run after n = some o) :
      ∃ w, validateAt F G (points.map fun x => (S x, T x)) before after w = true := by
    refine validateAt_exists _ _ _ _ _ fun y mem => ?_
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨n, o, first, second⟩ := one x inside
    exact ⟨⟨n, n, o⟩, (validate_iff _ _ _ _ _).mpr ⟨first, second⟩⟩
  refine ⟨lift (S := Prod.fst) (T := Prod.fst) fun x mem => ?_, lift (S := Prod.fst) (T := Prod.fst) fun x mem => ?_,
    ?_, lift (S := Prod.snd) (T := Prod.snd) fun x mem => ?_, fun x mem => ?_⟩
  · obtain ⟨n, o, core, opt, -⟩ := each x mem; exact ⟨n, o, core, opt⟩
  · obtain ⟨n, o, -, opt, exe, -⟩ := each x mem; exact ⟨n, o, opt, exe⟩
  · have := lift (S := Prod.fst) (T := Prod.snd) (F := midCall .execution f.target)
      (G := fun ws => (modelCall i ws).map (readBack a.linked.exe.env f.result)) (before := a.linked.exe)
      (after := a.model) fun x mem => by
        obtain ⟨n, o, -, -, exe, model, -⟩ := each x mem; exact ⟨n, o, exe, model⟩
    simpa using this
  · obtain ⟨n, o, -, -, -, model, out⟩ := each x mem; exact ⟨n, o, model, out⟩
  · obtain ⟨n, o, core, -, -, -, out⟩ := each x mem
    exact (validate_sound _ _ _ _ ⟨n, n, o⟩ ((validate_iff _ _ _ _ _).mpr ⟨core, out⟩)).1

/-! ## Validators of the module stages

The execution phase and the model of a module are proved translations of the
stage before them for every function and every argument list. Each of these
validators recomputes the translation from the before artifact and compares it
with the after artifact. The Opt-to-Exec validator is `Composition.optToExec`. -/

/-- Exec-to-modeled LLVM: the model is the translation of the execution phase
for the model's target and outputs. The witness lists the exported names. -/
def execToCode (before : MidIR.Module .execution) (after : LLVM.ExactFlow.Code)
    (names : Array (Option String)) : Bool :=
  decide (LLVM.ExactFlow.translate before after.header after.outputs names = some after)

/-- Modeled LLVM to bytes: the bytes parse to the model. -/
def codeToBytes (before : LLVM.ExactFlow.Code) (after : List UInt8) (_ : Unit) : Bool :=
  decide (LLVM.ExactFlow.parse after = some before)

/-- For every witness, each function of the model computes its execution
function for every argument list. -/
theorem execToCode_sound {before : MidIR.Module .execution} {after : LLVM.ExactFlow.Code}
    {names : Array (Option String)} (h : execToCode before after names = true) :
    FlowRefinement.Computes before after :=
  FlowRefinement.translate_computes (of_decide_eq_true h)

/-- For every witness and every call, the bytes have exactly the values of
the model. -/
theorem codeToBytes_sound {before : LLVM.ExactFlow.Code} {after : List UInt8} {w : Unit}
    (h : codeToBytes before after w = true) (i : Nat) (ws : List Value) (o : Value) :
    (parsed LLVM.ExactFlow.parse (modelCall i ws)).Behaves after o ↔ (modelCall i ws).Behaves before o :=
  parsed_behaves _ (of_decide_eq_true h) o

/-- A published program or library passes the later module stages. -/
theorem module_stages_validated (a : LLVM.ExactFlow.Artifact req header) (bytes : List UInt8)
    (read : LLVM.ExactFlow.parse bytes = some a.model) :
    Composition.validate Composition.optToExec a.linked.opt a.linked.exe
      (List.replicate a.linked.opt.functions.size ()) = true ∧
    execToCode a.linked.exe a.model (LLVM.ExactFlow.exportNames req a.linked.exe) = true ∧
    codeToBytes a.model bytes () = true := by
  refine ⟨(Composition.linked_validated a.linked).1, ?_, decide_eq_true read⟩
  have outputs := (FlowRefinement.translate_frame a.lowered).2.2
  simp only [execToCode, a.target, outputs, decide_eq_true_eq]
  exact a.lowered

end Functions

end VastitasOracle.StageValidation
