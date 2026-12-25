import VastitasKernel.MidIR.Checked

set_option autoImplicit false

/-! The one entry from a checked request to MidIR for its pure functions.
`link` serves an executable and a library, with or without compiled reverse
sites. `compile` adds what an executable needs. Resource functions have the
lowering of `MidIR.StorageFunction`. -/
namespace VastitasKernel.MidIR.PackageLink

open Indexed

abbrev Request := ResourceSource.Wire.CheckedInput

abbrev core {json main} (req : Request json main) := req.checked.pureProgram.compiled.core.module

/-- The reverse sites that the checked request compiled. -/
abbrev reverseSites {json main} (req : Request json main) := req.checked.pureProgram.compiled.entries

/-- The Core functions in the order of their symbols. Reverse compilation
lists the functions that it generates before the source functions. -/
def functions {json main} (req : Request json main) : Array Core.Function :=
  if (reverseSites req).isEmpty then (core req).functions.toArray
  else ((core req).functions.mergeSort fun a b => a.id ≤ b.id).toArray

/-- The specialization of the Core function `id`. A generated backward
function takes the specialization of the function that holds its site. -/
def origin {json main} (req : Request json main) (id : Nat) : Option FunctionSource.Compiler.Key :=
  let origins := req.checked.pureProgram.executable.lowered.origins
  match (reverseSites req).find? (·.function == id) with
  | some site => origins[site.caller]?
  | none => origins[id]?

/-- A generated backward function is exactly the function that reverse
compilation generated for its site. Every other function has its checked
source owner. With reverse sites, the owner's body is the one before reverse
compilation, and `Core.Reverse.Compiled.validated` ties the two bodies. -/
def originates {json main} (req : Request json main) (f : Core.Function)
    (key : FunctionSource.Compiler.Key) : Bool :=
  match (reverseSites req).find? (·.function == f.id) with
  | some site => Core.Reverse.functionEq f site.generated
  | none =>
    if (reverseSites req).isEmpty then validOrigin req.checked.pureProgram f key
    else (req.checked.pureProgram.executable.core.module.functions[f.id]?).any fun source =>
      source.id == f.id && source.definition == f.definition && source.parameters == f.parameters &&
        source.returnType == f.returnType && validOrigin req.checked.pureProgram source key

theorem functions_plain {json main} {req : Request json main} (plain : reverseSites req = []) :
    functions req = (core req).functions.toArray := by simp [functions, plain]

theorem origin_plain {json main} {req : Request json main} (plain : reverseSites req = []) (id : Nat) :
    origin req id = req.checked.pureProgram.executable.lowered.origins[id]? := by simp [origin, plain]

theorem originates_plain {json main} {req : Request json main} (plain : reverseSites req = [])
    (f : Core.Function) (key : FunctionSource.Compiler.Key) :
    originates req f key = validOrigin req.checked.pureProgram f key := by simp [originates, plain]

/-- Static references can name a family even when the callee ignores the
argument. Recover them from the same executable pass as the direct calls. -/
abbrev StaticEdges := Std.HashMap FunctionSource.Compiler.Key (List DeclId)

def staticEdges {json main} (req : Request json main) : Option StaticEdges := do
  let src := req.checked.pureProgram
  let pass := src.executable.lowered
  let keys := Std.HashSet.ofList pass.origins.toList
  let mut edges : StaticEdges := {}
  for ref in pass.familyRefs do
    let caller ← src.compiler.input.prepared[ref.caller.definition]?
    guard (keys.contains ref.caller && caller.definition.bodyScope == ref.scope)
    edges := edges.alter ref.caller (fun ids => some (ref.target.owner :: ids.getD []))
  for use in pass.staticUses do
    let caller ← use.caller
    let .concrete defId := use.target.name | none
    let target ← src.compiler.input.prepared[defId]?
    guard (keys.contains caller)
    edges := edges.alter caller (fun ids => some (target.definition.owner :: ids.getD []))
  return edges

/-- Start from every root function and every family edited or explicitly
sealed by the root. Reaching one specialization retains its whole emitted
family, including methods whose definition and edit owners differ. -/
def closure (m : Core.Module) (root : String) (rootEdited : Std.HashSet DeclId)
    (origins : Array FunctionSource.Compiler.Key) (edges : StaticEdges) :
    Std.HashSet Nat := Id.run do
  let functions := m.functions.toArray
  let mut siblings : Std.HashMap DeclId (List Nat) := {}
  let mut work := []
  let mut seen : Std.HashSet Nat := {}
  for f in functions do
    siblings := siblings.alter f.definition (fun ids => some (f.id :: ids.getD []))
    if f.definition.scope.package.source == root || rootEdited.contains f.definition then
      work := f.id :: work
      seen := seen.insert f.id
  let mut expanded : Std.HashSet DeclId := {}
  for _ in [:functions.size] do
    let id :: rest := work | break
    work := rest
    let some f := functions[id]? | continue
    let mut nextIds := f.body.callIds
    for owner in f.definition :: ((origins[id]?).bind (edges[·]?)).getD [] do
      unless expanded.contains owner do
        nextIds := (siblings[owner]?.getD []) ++ nextIds
        expanded := expanded.insert owner
    for next in nextIds do
      if !seen.contains next then
        seen := seen.insert next
        work := next :: work
  return seen

/-- The original symbol, nominal owner, exact method or template key and its
concrete static indices survive linkage even for an excluded dependency. -/
structure Disposition where
  original : Nat
  owner : DeclId
  bodyScope : Namespace.Scope
  specialization : FunctionSource.Compiler.Key
  indices : List FunctionSource.StaticIndex
  localId : Option Nat

def selected (m : Core.Module) (originals : Array Nat) : Core.Module :=
  {m with functions := m.functions.filter (fun f => originals.contains f.id)}

def closed (m : Core.Module) (originals : Array Nat) : Bool :=
  (selected m originals).functions.all (fun f => f.body.callIds.all originals.contains)

def rootCovered (m : Core.Module) (root : String) (originals : Array Nat) : Bool :=
  m.functions.all fun f => f.definition.scope.package.source != root || originals.contains f.id

/-- A declaration of the root package that has no function in the module. The
checker accepted its body: only its lowering is absent. -/
inductive Omission where
  /-- A generic declaration or a sealed family without a concrete instance. -/
  | uninstantiated (owner : DeclId)
  /-- A resource function. `MidIR.StorageFunction` has its lowering. -/
  | resource (owner : DeclId)
  deriving DecidableEq, Repr

/-- Account for every callable that the root declares and every family that
its assembly explicitly seals: each has a retained concrete definition or an
entry of this list. -/
def omissions {json main} (req : Request json main) (originals : Array Nat) : List Omission :=
  let src := req.checked.pureProgram
  let owners := Std.HashSet.ofList ((selected (core req) originals).functions.filterMap fun f => do
    let key ← src.executable.lowered.origins[f.id]?
    let prepared ← src.compiler.input.prepared[key.definition]?
    guard (!prepared.definition.isLambda)
    return f.definition)
  let declared := req.input.pureProgram.source.headers.indexed.declarations.filterMap fun d =>
    if d.owner.scope.package.source == req.input.root && (d.kind == .function || d.kind == .generic) then some d.owner
    else none
  let resources := req.input.packages.flatMap fun pkg =>
    if pkg.id.source != req.input.root then [] else pkg.modules.flatMap fun m =>
      m.functions.map fun f => Omission.resource ⟨⟨pkg.id, m.pureModule.module.path⟩, f.name⟩
  let absent := (declared ++ src.authority.headers.assembled.state.sealed.toList).filter (!owners.contains ·)
  absent.eraseDups.map .uninstantiated ++ resources

/-- Check every applied concrete definition in an explicitly sealed family
and every applied root implementation, including uncalled and nonwinning
instances. The separate unapplied audit has no executable instance to retain. -/
def rootMethodsCovered {json main} (req : Request json main) (originals : Array Nat) : Bool :=
  let src := req.checked.pureProgram
  let kept := Std.HashSet.ofList (originals.toList.filterMap fun i =>
    src.executable.lowered.origins[i]?.map (·.definition))
  src.authority.applied.all fun method =>
    (method.scope.package.source != req.input.root &&
      !src.authority.headers.assembled.state.sealed.contains method.owner) ||
      src.dispatcher.definitions[(method.method,method.key)]?.any kept.contains

def familiesCovered (m : Core.Module) (originals : Array Nat) : Bool := Id.run do
  let mut owners : Std.HashMap DeclId Bool := {}
  for f in m.functions do
    let keep := originals.contains f.id
    if let some prior := owners[f.definition]? then
      if prior != keep then return false
    owners := owners.insert f.definition keep
  return true

def callSymbol? {p : Phase} (op : Op p) : Option Nat := op.code.callee?.map (·.symbol)

/-- Local callee addresses in block and instruction order, including
repetitions and the generated functions of pullbacks. -/
def callIds {p : Phase} (f : Function p) : List Nat :=
  f.blocks.toList.flatMap fun b => b.ops.toList.filterMap callSymbol?

/-- Every emitted sibling of a static reference must survive linkage. An
unused higher-order declaration may have only its separate source audit. -/
def staticClosed {json main} (req : Request json main) (ids : Array Nat) : Bool :=
  let src := req.checked.pureProgram
  let pass := src.executable.lowered
  let keep := Std.HashSet.ofList ids.toList
  let keys := Std.HashSet.ofList (ids.toList.filterMap (pass.origins[·]?))
  let excluded := Std.HashSet.ofList ((core req).functions.filterMap fun f =>
    if keep.contains f.id then none else some f.definition)
  let covered caller owner := !keys.contains caller || !excluded.contains owner
  pass.familyRefs.all (fun ref => covered ref.caller ref.target.owner) &&
    pass.staticUses.all fun use => match use.caller, use.target.name with
      | some caller, .concrete defId => (src.compiler.input.prepared[defId]?).any fun target =>
        covered caller target.definition.owner
      | _, _ => false

private def alignedFunction {json main} (req : Request json main) (fs : Array Core.Function)
    (originals : Array Nat) (f : Function .optimization) (i : Nat) : Option Unit := do
  let id ← originals[i]?
  let orig ← fs[id]?
  let key ← origin req id
  let target ← CallTarget.ofCore orig key
  let called ← (callIds f).mapM (originals[·]?)
  guard (orig.id == id && originates req orig key &&
    decide (f.target = {target with symbol := i}) && Finite.sameCounts called orig.body.callIds)

/-- Structural witness on every local symbol, including original call edge
multiplicity and finite-template origin. Calls can be spelled in a different
order by A-normalization, so the CFG also remains part of the artifact. -/
def aligned {json main} (req : Request json main) (originals : Array Nat)
    (opt : Module .optimization) : Bool :=
  let fs := functions req
  originals.size == opt.functions.size && opt.functions.toList.zipIdx.all fun (f, i) =>
    (alignedFunction req fs originals f i).isSome

private theorem aligned_at {json main} {req : Request json main} {ids opt}
    (h : aligned req ids opt = true) {i : Nat} {f : Function .optimization} (atSlot : opt.functions[i]? = some f) :
    alignedFunction req (functions req) ids f i = some () := by
  have member := List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using atSlot :
    opt.functions.toList[i]? = some f)
  simp only [aligned, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨u, success⟩ := Option.isSome_iff_exists.mp (h.2 (f,i) member)
  cases u
  exact success

/-- Recover the checked Core origin and complete call ABI for any local
address in an aligned package without reverse sites. Only its dense symbol
address is remapped. -/
theorem aligned_target {json main} (req : Request json main) (plain : reverseSites req = []) (originals : Array Nat)
    (opt : Module .optimization) (alignedAll : aligned req originals opt = true)
    (i : Nat) (f : Function .optimization) (localFn : opt.functions[i]? = some f) :
    ∃ id orig key target, originals[i]? = some id ∧ (core req).functions.toArray[id]? = some orig ∧
      orig.id = id ∧ req.checked.pureProgram.executable.lowered.origins[id]? = some key ∧
      validOrigin req.checked.pureProgram orig key = true ∧ CallTarget.ofCore orig key = some target ∧
      f.target = {target with symbol := i} := by
  have success := aligned_at alignedAll localFn
  simp only [alignedFunction, functions_plain plain, origin_plain plain, originates_plain plain, bind, Option.bind_eq_some_iff] at success
  obtain ⟨id, atId, orig, atFn, key, atKey, target, atTarget, _, _, conditions⟩ := success
  simp only [guard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at conditions
  split at conditions
  next h => exact ⟨id, orig, key, target, atId, atFn, h.1.1.1, atKey, h.1.1.2, atTarget, h.1.2⟩
  next => contradiction

/-- Each function of an aligned module names its own index, and its original
symbol is the one of a listed Core function. -/
theorem aligned_symbol {json main} {req : Request json main} {originals : Array Nat} {opt : Module .optimization}
    (alignedAll : aligned req originals opt = true) {i : Nat} {f : Function .optimization}
    (localFn : opt.functions[i]? = some f) :
    f.target.symbol = i ∧ ∃ id orig, originals[i]? = some id ∧ (functions req)[id]? = some orig ∧ orig.id = id := by
  have success := aligned_at alignedAll localFn
  simp only [alignedFunction, bind, Option.bind_eq_some_iff] at success
  obtain ⟨id, atId, orig, atFn, key, _, target, _, _, _, conditions⟩ := success
  simp only [guard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at conditions
  split at conditions
  next h => exact ⟨by rw [h.1.2], id, orig, atId, atFn, h.1.1.1⟩
  next => contradiction

/-- Relocation maps every call in a retained body back to a Core symbol.
The checked counts preserve repeated calls of the same specialization. -/
theorem aligned_calls {json main} {req : Request json main} (plain : reverseSites req = []) {ids opt}
    (h : aligned req ids opt = true) {i : Nat} {f : Function .optimization} (atSlot : opt.functions[i]? = some f) :
    ∃ (id : Nat) (orig : Core.Function) (called : List Nat), ids[i]? = some id ∧ (core req).functions.toArray[id]? = some orig ∧
      (callIds f).mapM (ids[·]?) = some called ∧ called.Perm orig.body.callIds := by
  have success := aligned_at h atSlot
  simp only [alignedFunction, functions_plain plain, bind, Option.bind_eq_some_iff] at success
  obtain ⟨id, atId, orig, atFn, _, _, _, _, called, mapped, conditions⟩ := success
  simp only [guard] at conditions
  split at conditions
  next ok =>
    refine ⟨id, orig, called, atId, atFn, mapped, List.perm_iff_count.mpr ?_⟩
    intro target
    simp only [Bool.and_eq_true] at ok
    have counts := ok.2
    by_cases member : target ∈ called ++ orig.body.callIds
    · have equal := List.all_eq_true.mp counts target member
      simpa [Finite.countIndex_lookup, List.count_eq_countP] using equal
    · simp at member
      simp [List.count_eq_zero.mpr member.1, List.count_eq_zero.mpr member.2]
  next => contradiction

def lowerBody (env : Environment) (key : FunctionSource.Compiler.Key) (orig : Core.Function)
    (resolve : Links) (observations : List Core.Observation) :
    Option (Function .optimization × Array (Nat × Option String)) :=
  if orig.parameters.isEmpty && !observations.isEmpty then
    lowerObservedEntry env key orig resolve observations
  else (lowerLinkedFunction env key orig resolve).map (·, #[])

/-- Run structural lowering over each retained original body; the resolver
remaps only checked direct calls. The call of a generated backward function
is the pullback of its site. Every other call must also occur in the source
compiler's emitted-call multiset. -/
def lowerFunctions {json main} (req : Request json main) (originals : Array Nat) :
    Option (Array (Function .optimization) × Array (Nat × Option String)) := do
  let locals := Std.HashMap.ofList originals.toList.zipIdx
  let src := req.checked.pureProgram
  let fs := functions req
  let env := (core req).declarations.indexed
  let resolve : Links := {
    call := fun id => do
      let localId ← locals[id]?
      let f ← fs[id]?
      guard (f.id == id)
      let t ← CallTarget.ofCore f (← origin req id)
      return {t with symbol := localId}
    package := (core req).declarations.package? }
  let bodies ← originals.mapM fun id => do
    let orig ← fs[id]?
    let key ← origin req id
    let observations := if (core req).main == some id then req.checked.observations else []
    let (f, outputs) ← lowerBody env key {orig with id := ← locals[id]?} resolve observations
    return (linkPullbacks (reverseSites req) f, outputs)
  let functions := bodies.map Prod.fst
  let outputs := bodies.flatMap Prod.snd
  guard (outputs.toList.map Prod.snd == req.checked.observations.map (·.label))
  let keys := Std.HashSet.ofList (functions.toList.map (·.specialization))
  let recorded ← (src.executable.lowered.emittedCalls.filter (fun e => keys.contains e.caller)).mapM fun e => do
    return {e with id := ← locals[e.id]?}
  guard (exactCalls functions.toList recorded)
  return (functions, outputs)

/-- One disposition in original order for each accepted Core symbol. -/
def ledger {json main} (req : Request json main) (originals : Array Nat) :
    Option (Array Disposition) := do
  let src := req.checked.pureProgram
  let locals := Std.HashMap.ofList originals.toList.zipIdx
  guard (locals.size == originals.size)
  (functions req).zipIdx.mapM fun (f,i) => do
    let key ← origin req i
    let prep ← src.compiler.input.prepared[key.definition]?
    guard (f.id == i && originates req f key)
    return ⟨i, f.definition, prep.definition.bodyScope, key, prep.finiteKey, locals[i]?⟩

/-- The MidIR modules of the pure functions of one checked request, with dense
local addresses and the exact original address and source identity of every
emitted function. An executable retains the functions that its root package
reaches. `omitted` lists the declarations of the root package without a
function in the module. A library has no entry. A request with compiled reverse sites
retains every function, because a site records Core symbols. -/
structure Linked {json main} (req : Request json main) where
  originals : Array Nat
  dispositions : Array Disposition
  opt : Module .optimization
  exe : Module .execution
  outputs : Array (Nat × Option String)
  entered : (core req).main = opt.entry.bind (originals[·]?) ∧ opt.entry.isSome = (core req).main.isSome
  accounted : ledger req originals = some dispositions
  allRoots : rootCovered (core req) req.input.root originals = true
  omitted : List Omission
  rootSources : omissions req originals = omitted
  rootMethods : rootMethodsCovered req originals = true
  allSiblings : familiesCovered (core req) originals = true
  staticTargets : staticClosed req originals = true
  allCalls : closed (core req) originals = true
  bodies : lowerFunctions req originals = some (opt.functions, outputs)
  lowering : aligned req originals opt = true
  pulled : pulledBack opt.functions.toList (reverseSites req) = true
  revision : opt.revision = ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json) req.checked
  environment : opt.env = (core req).declarations.indexed
  executed : opt.execute = some exe

/-- The execution phase has the revision of the checked request. -/
theorem Linked.executedRevision {json main} {req : Request json main} (a : Linked req) :
    a.exe.revision = ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json) req.checked :=
  (execute_identity _ _ a.executed).2.trans a.revision

/-- The execution phase has the declarations of the checked request. -/
theorem Linked.executedEnvironment {json main} {req : Request json main} (a : Linked req) :
    a.exe.env = (core req).declarations.indexed :=
  (execute_identity _ _ a.executed).1.trans a.environment

/-- Program link for a closed executable. -/
structure Executable {json main} (req : Request json main) extends Linked req where
  sourceEntry : Nat
  entry : Nat
  originalEntry : (core req).main = some sourceEntry
  entryMap : originals[entry]? = some sourceEntry
  optEntry : opt.entry = some entry

/-- Program link for a closed executable without reverse sites. -/
structure Artifact {json main} (req : Request json main) extends Executable req where
  noReverse : reverseSites req = []

/-- The value of an option with its equation. -/
def takeChecked {α : Type} (x : Option α) : Option {y // x = some y} :=
  match x with | some y => some ⟨y,rfl⟩ | none => none

/-- A proof of a decidable condition that holds. -/
def certify (P : Prop) [Decidable P] : Option (PLift P) := if h : P then some ⟨h⟩ else none

/-- The original symbols that the link retains. The caller states whether it
can publish the observed outputs. -/
def retained {json main} (req : Request json main) (allowOutput : Bool) : Option (Array Nat) := do
  let checked := req.checked
  let src := checked.pureProgram
  guard (allowOutput || checked.observations.isEmpty)
  let fs := functions req
  if let some sourceEntry := (core req).main then
    let mainFn ← fs[sourceEntry]?
    guard (mainFn.id == sourceEntry && mainFn.definition.scope.package.source == req.input.root &&
      mainFn.definition.name == "main" && mainFn.definition.scope.path.isEmpty)
  let rootEdited := src.authority.applied.foldl (init := src.authority.headers.assembled.state.sealed)
    fun owners method => if method.scope.package.source == req.input.root then owners.insert method.owner else owners
  let edges ← staticEdges req
  let keep := closure (core req) req.input.root rootEdited src.executable.lowered.origins edges
  return (fs.filter (fun f => !(reverseSites req).isEmpty || keep.contains f.id)).map (·.id)

/-- The local entry of a link that retains `originals`. -/
def localEntry {json main} (req : Request json main) (originals : Array Nat) : Option Nat :=
  (core req).main.bind ((Std.HashMap.ofList originals.toList.zipIdx)[·]?)

/-- Lower the pure functions of a checked request. -/
def link {json main} (req : Request json main) (allowOutput : Bool := false) : Option (Linked req) := do
  let checked := req.checked
  let m := core req
  let originals ← retained req allowOutput
  let ⟨(functions,outputs),bodies⟩ ← takeChecked (lowerFunctions req originals)
  let rev := ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json) checked
  guard (ResourceSource.FunctionRevision.boundedDerived rev)
  let opt := Module.mk rev m.declarations.indexed functions (localEntry req originals) m.declarations.primitives
    m.declarations.packages
  let ⟨entered⟩ ← certify (m.main = opt.entry.bind (originals[·]?) ∧ opt.entry.isSome = m.main.isSome)
  let ⟨allRoots⟩ ← certify (rootCovered m req.input.root originals = true)
  let ⟨rootMethods⟩ ← certify (rootMethodsCovered req originals = true)
  let ⟨allSiblings⟩ ← certify (familiesCovered m originals = true)
  let ⟨staticTargets⟩ ← certify (staticClosed req originals = true)
  let ⟨allCalls⟩ ← certify (closed m originals = true)
  let ⟨lowering⟩ ← certify (aligned req originals opt = true)
  let ⟨pulled⟩ ← certify (pulledBack opt.functions.toList (reverseSites req) = true)
  match h : opt.execute, recorded : ledger req originals with
  | some exe, some dispositions =>
    return ⟨originals,dispositions,opt,exe,outputs,entered,recorded,allRoots,_,rfl,rootMethods,
      allSiblings,staticTargets,allCalls,bodies,lowering,pulled,rfl,rfl,h⟩
  | _, _ => none

/-- Link an executable: the request has an entry. -/
def executable {json main} (req : Request json main) (allowOutput : Bool := false) : Option (Executable req) := do
  let linked ← link req allowOutput
  let ⟨sourceEntry,originalEntry⟩ ← takeChecked (core req).main
  let ⟨entry,optEntry⟩ ← takeChecked linked.opt.entry
  let ⟨entryMap⟩ ← certify (linked.originals[entry]? = some sourceEntry)
  return { toLinked := linked, sourceEntry, entry, originalEntry, entryMap, optEntry }

/-- Link an executable without a reverse site. -/
def compile {json main} (req : Request json main) (allowOutput : Bool := false) : Option (Artifact req) := do
  let ⟨noReverse⟩ ← certify (reverseSites req = [])
  let linked ← executable req allowOutput
  return { toExecutable := linked, noReverse }

end VastitasKernel.MidIR.PackageLink
