import VastitasKernel.LLVM.FiniteCost
import VastitasKernel.MidIR.PackageObservation
import VastitasOracle.IndexedFunctions
import VastitasOracle.IndexedReverseCore
import VastitasOracle.MidIR
import VastitasOracle.Support

set_option autoImplicit false

namespace VastitasOracle.PackageLink
open VastitasKernel VastitasKernel.Indexed VastitasKernel.Indexed.Core
open VastitasKernel.MidIR.PackageLink
open Core.Semantics

private theorem same_mapM {α β : Type} (xs : List α) (f g : α → Option β)
    (agree : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, agree x (by simp), ih (by intro y h; exact agree y (by simp [h]))]

private theorem lookup_retained (m : Core.Module) (ids : Array Nat) (id : Nat)
    (keep : ids.contains id = true) :
    (selected m ids).functions.find? (·.id == id) = m.functions.find? (·.id == id) := by
  simp only [selected, List.find?_filter]
  congr 1
  funext f
  have member : id ∈ ids := by simpa using keep
  by_cases h : f.id = id <;> simp [h, member]

private theorem function_closed {m : Core.Module} {ids : Array Nat} (hclosed : closed m ids = true)
    {f : Core.Function} (mem : f ∈ (selected m ids).functions) :
    ∀ id ∈ f.body.callIds, ids.contains id = true :=
  List.all_eq_true.mp (List.all_eq_true.mp hclosed f mem)

private theorem individual {xs : List Core.Term} {ids : Array Nat}
    (all : ∀ id ∈ xs.flatMap Core.Term.callIds, ids.contains id = true)
    {t : Core.Term} (mem : t ∈ xs) :
    ∀ id ∈ t.callIds, ids.contains id = true :=
  fun id h => all id (List.mem_flatMap.mpr ⟨t,mem,h⟩)

/-- Two evaluators that agree on every term with retained calls run a flow with
retained calls to the same exit. -/
private theorem flow_selected {f g : Values → Core.Term → Option Value} {ids : Array Nat}
    (agree : ∀ values t, (∀ id ∈ t.callIds, ids.contains id = true) → f values t = g values t)
    (fuel : Nat) (values : Values) (flow : Core.Flow)
    (calls : ∀ id ∈ flow.callIds, ids.contains id = true) :
    execFlow f fuel values flow = execFlow g fuel values flow := by
  induction fuel generalizing flow values with
  | zero => rfl
  | succ fuel ih =>
    cases flow with
    | jump label args =>
      simp only [Core.Flow.callIds] at calls
      simp only [execFlow, same_mapM args _ _ (fun t h => agree values t (individual calls h))]
    | branch c y n =>
      simp only [Core.Flow.callIds, List.mem_append, or_imp] at calls
      have hy := ih values y (fun i h => ((calls i).1).2 h)
      have hn := ih values n (fun i h => (calls i).2 h)
      have arms (b : Bool) : execFlow f fuel values (if b then y else n) =
          execFlow g fuel values (if b then y else n) := by cases b <;> assumption
      simp only [execFlow, agree values c (fun i h => ((calls i).1).1 h), arms]
    | letE _ x y =>
      simp only [Core.Flow.callIds, List.mem_append, or_imp] at calls
      simp only [execFlow, agree values x (fun i h => (calls i).1 h), ih _ y (fun i h => (calls i).2 h)]
    | join _ _ x y =>
      simp only [Core.Flow.callIds, List.mem_append, or_imp] at calls
      simp only [execFlow, ih _ y (fun i h => (calls i).1 h), ih _ x (fun i h => (calls i).2 h)]
    | loop _ _ args _ x =>
      simp only [Core.Flow.callIds, List.mem_append, or_imp] at calls
      simp only [execFlow, same_mapM args _ _ (fun t h => agree values t (individual (fun i hi => (calls i).1 hi) h)),
        ih _ x (fun i h => (calls i).2 h)]

/-- Filtering the original, independently checked Core module for closed
linkage preserves every bounded evaluation of a term whose calls are retained.
This equality includes failure and both branches at all fuel values. -/
theorem eval_selected (m : Core.Module) (ids : Array Nat) (hclosed : closed m ids = true)
    (fuel : Nat) (values : Values) (t : Core.Term)
    (calls : ∀ id ∈ t.callIds, ids.contains id = true) :
    eval (selected m ids) fuel values t = eval m fuel values t := by
  induction fuel generalizing t values with
  | zero => rfl
  | succ fuel ih =>
    cases t with
    | finiteTag | finiteLookup | integer | natural | boolean | real | unit | «variable» => rfl
    | unary op t r | project _ _ t | natToInt t | ascribe _ t | scope t =>
      simp only [Core.Term.callIds] at calls
      simp only [eval, ih _ t calls]
    | binary op x y r | pair _ x y | letE _ x y | unpack _ _ x y =>
      simp only [Core.Term.callIds, List.mem_append, or_imp] at calls
      simp only [eval, ih _ x (fun i h => (calls i).1 h), ih _ y (fun i h => (calls i).2 h)]
    | region _ _ flow x =>
      simp only [Core.Term.callIds, List.mem_append, or_imp] at calls
      simp only [eval, flow_selected ih fuel values flow (fun i h => (calls i).1 h), ih _ x (fun i h => (calls i).2 h)]
    | branch c y n r =>
      simp only [Core.Term.callIds, List.mem_append, or_imp] at calls
      have hc := ih values c (fun i h => ((calls i).1).1 h)
      have hy := ih values y (fun i h => ((calls i).1).2 h)
      have hn := ih values n (fun i h => (calls i).2 h)
      have arms (b : Bool) :
          eval (selected m ids) fuel values (if b then y else n) =
            eval m fuel values (if b then y else n) := by cases b <;> assumption
      simp only [eval, hc, arms]
    | primitive decl args r =>
      simp only [Core.Term.callIds] at calls
      have argsEq := same_mapM args _ _ (fun t h => ih values t (individual calls h))
      simp only [eval, argsEq]
      rfl
    | call id args sub r =>
      have keep : ids.contains id = true := calls id (by simp [Core.Term.callIds])
      have argsEq := same_mapM args _ _ (fun t h => ih values t (individual
        (fun i hi => calls i (by simp [Core.Term.callIds, hi])) h))
      have found := lookup_retained m ids id keep
      simp only [eval, argsEq]
      cases hit : (selected m ids).functions.find? (·.id == id) with
      | none => rw [← found, hit]; rfl
      | some f =>
        have hbody := function_closed hclosed (List.mem_of_find?_eq_some hit)
        rw [← found, hit]
        simp only [Option.bind_some, bind, ih _ f.body hbody]
    | pack decl obj fields =>
      simp only [Core.Term.callIds, List.mem_append, or_imp] at calls
      have ho := ih values obj (fun i hi => (calls i).1 hi)
      have fieldsEq := same_mapM fields
        (fun field => do
          let .indexed v ← eval (selected m ids) fuel values field | none
          pure v)
        (fun field => do
          let .indexed v ← eval m fuel values field | none
          pure v)
        (fun field h => by rw [ih values field (individual (fun i hi => (calls i).2 hi) h)])
      simp only [eval, ho]
      erw [fieldsEq]
      rfl

theorem retained_body {json main} {req : Request json main} (a : Linked req)
    (f : Core.Function) (member : f ∈ (selected (core req) a.originals).functions)
    (fuel : Nat) (values : Values) :
    eval (selected (core req) a.originals) fuel values f.body = eval (core req) fuel values f.body :=
  eval_selected _ _ a.allCalls _ _ _ (function_closed a.allCalls member)

open Indexed.FunctionSource.Compiler in
/-- A static use in a retained specialization resolves to a prepared definition
of its exact Fn type. Every emitted sibling of that definition is retained,
including when the caller passes the value without invoking it. The siblings
are the instances of one declaration, or those of one scalar body of a resource
function. -/
theorem retained_static_use {json main} {req : Request json main} (a : Artifact req)
    (use : StaticUse) (used : use ∈ (passes req).executable.lowered.staticUses)
    {id : Nat} (retained : id ∈ a.originals) {caller : Key} (atCaller : use.caller = some caller)
    (origin : (passes req).executable.lowered.origins[id]? = some caller) :
    ∃ d p, use.target.name = .concrete d ∧ (passes req).compiler.input.prepared[d]? = some p ∧
      p.callable = some use.expected ∧ use.target.signature = use.expected ∧
      ∀ f ∈ (core req).functions, family req f = (p.definition.owner, body? req d) → f.id ∈ a.originals := by
  let src := passes req
  obtain ⟨d, concrete⟩ := IndexedFunctions.executable_target_concrete src.executable use used
  obtain ⟨p, prepared, fnType, signature⟩ :=
    IndexedFunctions.target_signature_exact src.executable use used d concrete
  refine ⟨d, p, concrete, prepared, fnType, signature, ?_⟩
  have checked := a.staticTargets
  simp only [staticClosed, Bool.and_eq_true, List.all_eq_true] at checked
  have covered := checked.2 use used
  simp only [atCaller, concrete] at covered
  rw [show (passes req).compiler.input.prepared[d]? = some p from prepared] at covered
  simp at covered
  intro f member owner
  apply Classical.byContradiction
  intro omitted
  exact covered.elim (fun missing => missing id retained origin)
    (fun missing => missing f member omitted owner)

/-- The original main remains the entry, independently of how many
dependency-owned functions were excluded or where the local address lies. A
request without `main` has no entry on either side. -/
theorem entry_all_fuel {json main} {req : Request json main} (a : Linked req) (fuel : Nat) :
    LLVM.FiniteCost.coreEntry (selected (core req) a.originals) fuel =
      LLVM.FiniteCost.coreEntry (core req) fuel := by
  cases started : (core req).main with
  | none => simp [LLVM.FiniteCost.coreEntry, show (selected (core req) a.originals).main = _ from started, started]
  | some sourceEntry =>
    have mapped := a.entered.1.symm.trans started
    obtain ⟨_, _, atEntry⟩ := Option.bind_eq_some_iff.mp mapped
    have keep : a.originals.contains sourceEntry = true := by
      simpa using Array.mem_of_getElem? atEntry
    have found := lookup_retained (core req) a.originals sourceEntry keep
    simp only [LLVM.FiniteCost.coreEntry, show (selected (core req) a.originals).main = _ from started,
      started, Option.bind_some, bind]
    rw [← found]
    cases hit : (selected (core req) a.originals).functions.find? (·.id == sourceEntry) with
    | none => rfl
    | some f =>
      have body := retained_body a f (List.mem_of_find?_eq_some hit) fuel
      simp only [Option.bind_some, body]

/-- The Core of a request keeps the declaration tables that its source resolves
to, with or without the scalar bodies of its resource functions. Projections and
reverse sites only add primitives. -/
theorem core_declarations {json main} (req : Request json main) :
    let resolved := req.checked.pureProgram.authority.headers.declarations.resolved.declarations
    (core req).declarations.indexed = resolved.indexed ∧ (core req).declarations.packages = resolved.packages ∧
      ∀ entry ∈ resolved.primitives, entry ∈ (core req).declarations.primitives := by
  let src := passes req
  have env : src.executable.core.module.declarations = FunctionSource.Compiler.withProjections
      req.checked.pureProgram.authority.headers.declarations.resolved.declarations src.compiler.projections := by
    rw [src.executable.coreInput, IndexedFunctions.pass_env src.executable.reconstructed]
    exact IndexedFunctions.prepared_env src.prepareFrom
  have shape := (IndexedReverseCore.compiled_shape src.compiled).1
  rw [env] at shape
  show src.compiled.core.module.declarations.indexed = _ ∧ src.compiled.core.module.declarations.packages = _ ∧
    ∀ _, _ → _ ∈ src.compiled.core.module.declarations.primitives
  rw [shape]
  exact ⟨rfl, rfl, fun entry member => List.mem_append_left _ (List.mem_append_left _ member)⟩

/-- The Core of a request and the Core of its source functions alone have the
same indexed declarations and packages. -/
theorem core_source {json main} (req : Request json main) :
    (core req).declarations.indexed = req.checked.pureProgram.compiled.core.module.declarations.indexed ∧
      (core req).declarations.packages = req.checked.pureProgram.compiled.core.module.declarations.packages := by
  let src := req.checked.pureProgram
  have env : src.executable.core.module.declarations = FunctionSource.Compiler.withProjections
      src.authority.headers.declarations.resolved.declarations src.compiler.projections := by
    rw [src.executable.coreInput, IndexedFunctions.pass_env src.executable.reconstructed]
    exact IndexedFunctions.prepared_env src.prepareFrom
  have shape := (IndexedReverseCore.compiled_shape src.compiled).1
  rw [env] at shape
  obtain ⟨indexed, packages, _⟩ := core_declarations req
  rw [indexed, packages, shape]
  exact ⟨rfl, rfl⟩

def entry {p : VastitasKernel.MidIR.Phase} (m : VastitasKernel.MidIR.Module p)
    (depth : Nat) : Option Value := do
  let id ← m.entry
  let f ← m.functions[id]?
  MidIR.invoke m depth f.target []

open VastitasKernel.MidIR in
/-- Read the family, specialization and call signature of an execution slot
from its original Core function, including retained uncalled methods. -/
theorem executed_origin {json main} {req : Request json main} (a : Artifact req)
    {i : Nat} {exe : Function .execution} (atExe : a.exe.functions[i]? = some exe) :
    ∃ id orig key target opt, a.originals[i]? = some id ∧ (core req).functions.toArray[id]? = some orig ∧
      orig.id = id ∧ (passes req).executable.lowered.origins[id]? = some key ∧
      ownedBy req orig key = true ∧ CallTarget.ofCore orig key = some target ∧
      a.opt.functions[i]? = some opt ∧ opt.target = {target with symbol := i} ∧ exe.target = opt.target := by
  have converted := a.executed
  simp only [Module.execute, bind, Option.bind_eq_some_iff] at converted
  obtain ⟨_, _, funcs, mapped, result⟩ := converted
  have list : a.opt.functions.toList.mapM (Function.execute a.opt.env) = some funcs.toList := by
    rw [← Array.toList_mapM, mapped]; rfl
  rw [← Option.some.inj result] at atExe
  have atSlot := (Support.mapM_some_index list).2 i
  simp only [Array.getElem?_toList] at atSlot
  obtain ⟨opt, atOpt, step⟩ := Option.bind_eq_some_iff.mp (atSlot.trans atExe)
  have same : exe.target = opt.target := by
    simp only [Function.execute, bind, Option.bind_eq_some_iff] at step
    obtain ⟨_, _, _, _, _, _, last⟩ := step
    cases Option.some.inj last
    rfl
  obtain ⟨id, orig, key, target, atId, atCore, symbol, atKey, valid, signature, relocated⟩ :=
    aligned_target req a.noReverse _ _ a.lowering i opt atOpt
  exact ⟨id, orig, key, target, opt, atId, atCore, symbol, atKey, valid, signature, atOpt, relocated, same⟩

private theorem taken {α : Type} {x : Option α} {v : α} (h : x = some v) : takeChecked x = some ⟨v,h⟩ := by
  subst x; rfl

private theorem certified {P : Prop} [Decidable P] (h : P) : certify P = some ⟨h⟩ := dite_eq_left h

/-- `link` returns every `Linked` value that keeps the retained functions, the
local entry and the declared primitives and packages, when the revision has its bound. The
other fields leave no choice. A certificate can thus give the modules and
check each part alone. -/
theorem link_complete {json main} {req : Request json main} (l : Linked req) (allowOutput : Bool)
    (kept : retained req allowOutput = some l.originals)
    (bound : ResourceSource.FunctionRevision.boundedDerived
      (ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json) req.checked) = true)
    (entry : l.opt.entry = localEntry req l.originals)
    (primitives : l.opt.primitives = (core req).declarations.primitives)
    (packages : l.opt.packages = (core req).declarations.packages) :
    link req allowOutput = some l := by
  obtain ⟨ids, rows, ⟨rev, env, functions, start, prims, pkgs⟩, exe, outputs, entered, accounted, allRoots, omitted, rootSources,
    rootMethods, allSiblings, staticTargets, allCalls, bodies, lowering, pulled, revision, environment, executed⟩ := l
  dsimp only at kept entry primitives packages bodies revision environment
  subst revision environment entry primitives packages rootSources
  unfold link
  simp only [kept, bound, bind, Option.bind_some, guard, ite_true, pure, taken bodies, certified entered,
    certified allRoots, certified rootMethods, certified allSiblings,
    certified staticTargets, certified allCalls, certified lowering, certified pulled]
  split
  next h1 h2 =>
    cases h1.symm.trans executed
    cases h2.symm.trans accounted
    rfl
  next other => exact absurd accounted (other _ _ executed)

end VastitasOracle.PackageLink
