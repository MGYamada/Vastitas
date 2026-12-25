import VastitasOracle.CompositionProgram

set_option autoImplicit false

/-! Core-to-Opt composition across calls (#752).

The kernel validates each optimization function of a boxed program against
its original Core function with the straight-line validator, where each Core
call must be the call of the target of its callee's optimization function
(`LLVM.ExactProgram.coreValidated`). The validator is sound relative to
callee contracts, so induction on call depth shows that each answer of the
optimization module at any call and depth is a value of the Core call of the
callee's original symbol. With the Opt-to-Exec and Exec-to-model
compositions, every answer of a published boxed program's model at a call of
any function is a value of the Core call of its source function. -/
namespace VastitasOracle.Composition
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.StageValidation (CoreCall CallsSound validateWith_sound)
open LLVM.ExactProgram (evalFn coreValidated resolver)

/-- The resolver of the program check. -/
abbrev programResolver (originals : Array Nat) (opt : MidIR.Module .optimization) : Nat → Option CallTarget :=
  resolver (Std.HashMap.ofList originals.toList.zipIdx) originals opt

/-- A selected target is the target of the optimization function at an index
whose original is the symbol. -/
theorem resolver_some {locals : Std.HashMap Nat Nat} {originals : Array Nat} {opt : MidIR.Module .optimization}
    {id : Nat} {t : CallTarget} (h : resolver locals originals opt id = some t) :
    ∃ (i : Nat) (g : MidIR.Function .optimization), originals[i]? = some id ∧ opt.functions[i]? = some g ∧
      g.target = t := by
  simp only [resolver, bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨i, -, u, checks, g, hg, out⟩ := h
  split at checks
  next same => exact ⟨i, g, by simpa using same, hg, Option.some.inj out⟩
  next => cases checks

/-- What the program check gives at each optimization function. -/
theorem coreValidated_at {m : Core.Module} {originals : Array Nat} {opt : MidIR.Module .optimization}
    (h : coreValidated m originals opt = true) {i : Nat} {g : MidIR.Function .optimization}
    (hg : opt.functions[i]? = some g) :
    ∃ (id : Nat) (fn : Core.Function) (w : List Nat), originals[i]? = some id ∧ m.functions[id]? = some fn ∧
      StraightLine.validateWith (programResolver originals opt) fn g w = true := by
  simp only [coreValidated, List.all_eq_true] at h
  have mem : (g, i) ∈ opt.functions.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact hg)
  have hi := h _ mem
  dsimp only at hi
  split at hi
  next fn found =>
    obtain ⟨id, hid, hfn⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨id, fn, _, hid, by simpa using hfn, hi⟩
  next => cases hi

/-- In a list whose functions sit at their symbols, the lookup of a symbol
finds the function at that index. -/
private theorem find_dense : ∀ (l : List Core.Function) (n : Nat),
    (∀ j fn, l[j]? = some fn → fn.id = n + j) →
    ∀ j fn, l[j]? = some fn → l.find? (fun f => f.id == n + j) = some fn
  | [], _, _, _, _, h => by simp at h
  | x :: xs, n, dense, j, fn, h => by
    have hx : x.id = n := by simpa using dense 0 x rfl
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [hx]
    | succ j =>
      have ne : (x.id == n + (j + 1)) = false := by simp [hx]
      rw [List.find?_cons, ne]
      have rest := find_dense xs (n + 1) (fun k f hk => by
        have := dense (k + 1) f (by simpa using hk); omega) j fn (by simpa using h)
      rwa [show n + 1 + j = n + (j + 1) by omega] at rest

/-- Core-to-Opt composition across calls: after the program check, each
answer of the optimization module at any call and depth is a value of the
Core call of the callee's original symbol. The Core functions sit at their
symbols, and each optimization function's target names its index. -/
theorem core_calls {m : Core.Module} {originals : Array Nat} {opt : MidIR.Module .optimization}
    (h : coreValidated m originals opt = true)
    (dense : ∀ (j : Nat) (fn : Core.Function), m.functions[j]? = some fn → fn.id = j)
    (symbols : ∀ (i : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g → g.target.symbol = i)
    (d : Nat) :
    (∀ (i : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g →
      ∀ (xs : List Value) (v : Value), MidIR.invoke opt d g.target xs = some v →
        ∃ id, originals[i]? = some id ∧ CoreCall m id xs v) ∧
    CallsSound m (programResolver originals opt) (MidIR.resolver opt d) := by
  have calls_of : ∀ e, (∀ (i : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g →
      ∀ (xs : List Value) (v : Value), MidIR.invoke opt e g.target xs = some v →
        ∃ id, originals[i]? = some id ∧ CoreCall m id xs v) →
      CallsSound m (programResolver originals opt) (MidIR.resolver opt e) := by
    intro e first id t ht xs v hv
    obtain ⟨i, g, hid, hg, rfl⟩ := resolver_some ht
    obtain ⟨id', hid', call⟩ := first i g hg xs v hv
    rw [hid] at hid'
    cases hid'
    exact call
  induction d with
  | zero =>
    have first : ∀ (i : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g →
        ∀ (xs : List Value) (v : Value), MidIR.invoke opt 0 g.target xs = some v →
          ∃ id, originals[i]? = some id ∧ CoreCall m id xs v := by
      intro _ _ _ _ _ hv; simp [MidIR.invoke] at hv
    exact ⟨first, calls_of _ first⟩
  | succ d ih =>
    have first : ∀ (i : Nat) (g : MidIR.Function .optimization), opt.functions[i]? = some g →
        ∀ (xs : List Value) (v : Value), MidIR.invoke opt (d + 1) g.target xs = some v →
          ∃ id, originals[i]? = some id ∧ CoreCall m id xs v := by
      intro i g hg xs v hv
      simp only [MidIR.invoke, bind, Option.bind_eq_some_iff] at hv
      obtain ⟨f, hf, -, -, run⟩ := hv
      rw [symbols i g hg, hg] at hf
      cases hf
      obtain ⟨id, fn, w, hid, hfn, valid⟩ := coreValidated_at h hg
      obtain ⟨values, bound, e⟩ := validateWith_sound opt.env m ih.2 valid xs run
      refine ⟨id, hid, fn, values, ?_, bound, e⟩
      have := find_dense m.functions 0 (fun j f hj => by rw [dense j f hj]; omega) id fn hfn
      simpa using this
    exact ⟨first, calls_of _ first⟩

private theorem map_some {α : Type} {x : Option (List α)} {ds : Array α} (h : List.toArray <$> x = some ds) :
    ∃ l, x = some l := by
  cases x with
  | none => cases h
  | some l => exact ⟨l, rfl⟩

/-- The Core functions of a linked program sit at their symbols. -/
theorem ledger_dense {json : Lean.Json} {main : Bool} {req : PackageLink.Request json main}
    {originals : Array Nat} {ds : Array PackageLink.Disposition} (plain : PackageLink.reverseSites req = [])
    (h : PackageLink.ledger req originals = some ds) :
    ∀ (j : Nat) (fn : Core.Function), (PackageLink.core req).functions[j]? = some fn → fn.id = j := by
  intro j fn hj
  simp only [PackageLink.ledger, PackageLink.functions_plain plain, bind, Option.bind_eq_some_iff, guard] at h
  obtain ⟨u, -, h⟩ := h
  rw [Array.mapM_eq_mapM_toList] at h
  obtain ⟨ds', mapped⟩ := map_some h
  have mem : (fn, j) ∈ ((PackageLink.core req).functions.toArray.zipIdx).toList := by
    rw [Array.toList_zipIdx]
    exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨-, each⟩ := mapM_at mapped
  have hk' : k < ds'.length := by
    have := (mapM_at mapped).1
    rw [this]; exact (List.getElem?_eq_some_iff.mp hk).1
  have step := each k (fn, j) ds'[k] hk (List.getElem?_eq_getElem hk')
  simp only [Option.bind_eq_some_iff, Bool.and_eq_true, beq_iff_eq] at step
  obtain ⟨_, _, _, _, _, checks, _⟩ := step
  split at checks
  next ok => exact ok.1
  next => cases checks

/-- Core-to-Opt composition for a linked program: after the straight-line
check, each answer of the optimization module at a call of any function, at any
depth, is a value of the Core call of the function's original symbol. -/
theorem linked_core_calls {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    (linked : PackageLink.Linked req) (plain : PackageLink.reverseSites req = [])
    (validated : coreValidated (PackageLink.core req) linked.originals linked.opt = true) (d : Nat) :
    ∀ (i : Nat) (g : MidIR.Function .optimization), linked.opt.functions[i]? = some g →
      ∀ (xs : List Value) (v : Value), MidIR.invoke linked.opt d g.target xs = some v →
        ∃ id, linked.originals[i]? = some id ∧ CoreCall (PackageLink.core req) id xs v := by
  refine (core_calls validated (ledger_dense plain linked.accounted) (fun i g hg => ?_) d).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ :=
    PackageLink.aligned_target req plain linked.originals linked.opt linked.lowering i g hg
  rw [ht]

/-- `linked_core_calls` for a published boxed program. -/
theorem program_core_calls {json : Lean.Json} {main : Bool} {header : LLVM.TargetHeader}
    {req : ResourceSource.Wire.CheckedInput json main} (a : LLVM.ExactProgram.Artifact req header) (d : Nat) :
    ∀ (i : Nat) (g : MidIR.Function .optimization), a.linked.opt.functions[i]? = some g →
      ∀ (xs : List Value) (v : Value), MidIR.invoke a.linked.opt d g.target xs = some v →
        ∃ id, a.linked.originals[i]? = some id ∧ CoreCall (PackageLink.core req) id xs v :=
  linked_core_calls a.linked.toLinked a.linked.noReverse a.validated d

/-- A published boxed program refines its Core functions across calls. The
bytes are the model's canonical print. Each answer of the model at a call of
any function, at any depth and step budget, with one argument per parameter,
is a value of the Core call of the function's original symbol, and the
observation of the same call of the linked optimization and execution
modules. -/
theorem program_refines_core {json : Lean.Json} {main : Bool} {header : LLVM.TargetHeader}
    {req : ResourceSource.Wire.CheckedInput json main} (a : LLVM.ExactProgram.Artifact req header)
    (bytes : List UInt8) (read : LLVM.ExactProgram.parse bytes = some a.model) :
    bytes = a.model.print ∧
    ∀ (i : Nat) (f : MidIR.Function .execution), a.linked.exe.functions[i]? = some f →
      ∀ (xs : List Value) (v : Value), xs.length = f.params.size →
        (∃ d s s', (evalFn a.model.functions d i xs).run s = some (v, s')) →
        (∃ id, a.linked.originals[i]? = some id ∧ CoreCall (PackageLink.core req) id xs v) ∧
        (StageValidation.midCall .optimization f.target xs).Behaves a.linked.opt v ∧
        (StageValidation.midCall .execution f.target xs).Behaves a.linked.exe v := by
  obtain ⟨print, calls, -, -⟩ := program_composes a bytes read
  refine ⟨print, fun i f hf xs v len run => ?_⟩
  have symbol : f.target.symbol = i := ((linkedCalls_spec (translate_spec a.lowered).2.1).2 i f hf).1
  have target : a.linked.exe.functions[f.target.symbol]?.map (·.target) = some f.target := by
    rw [symbol, hf]; rfl
  have arity : xs.length = f.target.params.length := by simp [MidIR.Function.target, len]
  obtain ⟨exe, opt⟩ := calls f.target xs v target arity (by rw [symbol]; exact run)
  obtain ⟨g, hg, same, -⟩ := at_index (linked_validated a.linked).1 hf
  obtain ⟨bound, hb⟩ := opt
  have hv : MidIR.invoke a.linked.opt bound g.target xs = some v := by
    rw [same]; exact hb bound (Nat.le_refl _)
  exact ⟨program_core_calls a bound i g hg xs v hv, ⟨bound, hb⟩, exe⟩

end VastitasOracle.Composition
