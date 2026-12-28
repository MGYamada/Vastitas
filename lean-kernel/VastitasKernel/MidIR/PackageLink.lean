import VastitasKernel.MidIR.Checked
import VastitasKernel.MidIR.ExactFold

set_option autoImplicit false

/-! The one entry from a checked request to MidIR for its Core functions.
`link` serves an executable and a library, with or without compiled reverse
sites. `compile` refuses a request with one. The Core functions of a resource
entry include the scalar bodies of the resource functions. `MidIR.StorageEntry`
adds the entry itself, which calls them. -/
namespace VastitasKernel.MidIR.PackageLink

open Indexed

abbrev Request := ResourceSource.Wire.CheckedInput

/-- The checked passes of the Core functions of one request. `fragments` are the
scalar bodies of its resource functions, prepared after the source functions. -/
structure Passes {json main} (req : Request json main) where
  fragments : ResourcePure.Fragments
  lifted : FunctionSource.Lifted
  compiler : FunctionSource.Compiler.PreparedProgram
  prepareFrom : FunctionSource.Compiler.prepareProgram req.input.pureProgram.source
    req.checked.pureProgram.authority.headers.declarations.resolved.declarations lifted
    req.checked.pureProgram.dispatcher req.checked.pureProgram.authority.excluded = .ok compiler
  requireMain : Bool
  executable : FunctionSource.Compiler.CheckedPass compiler false requireMain
  compiled : Core.Reverse.Compiled executable.core

/-- The passes of the source functions alone. -/
def Passes.pure {json main} (req : Request json main) : Passes req :=
  let src := req.checked.pureProgram
  ⟨[], src.lifted, src.compiler, src.prepareFrom, _, src.executable, src.compiled⟩

/-- The passes of the source functions with the scalar bodies of the resource
functions. The checked request holds the list of these bodies, so a lookup in it
does not lower the resource functions again. -/
def Passes.values {json main} (req : Request json main) : Passes req :=
  let src := req.checked.values
  ⟨req.checked.lowered.fragments, src.lifted, src.compiler, src.prepareFrom, false, src.executable, src.compiled⟩

/-- A resource entry runs the bodies of its resource functions. Every other
request uses only its source functions. -/
def passes {json main} (req : Request json main) : Passes req :=
  match req.input.entry with
  | none => .pure req
  | some _ => .values req

theorem passes_pure {json main} {req : Request json main} (entry : req.input.entry = none) :
    passes req = .pure req := by simp [passes, entry]

theorem passes_values {json main} {req : Request json main} {id : Nat} (entry : req.input.entry = some id) :
    passes req = .values req := by simp [passes, entry]

abbrev core {json main} (req : Request json main) := (passes req).compiled.core.module

/-- The reverse sites that the checked request compiled. -/
abbrev reverseSites {json main} (req : Request json main) := (passes req).compiled.entries

/-- The resource function whose scalar body has the definition index
`definition`. These bodies come right after the source functions and the
methods. -/
def fragment? {json main} (req : Request json main) (definition : Nat) : Option DeclId :=
  let seeds := req.checked.pureProgram.authority.seeds.length
  if definition < seeds then none else (passes req).fragments[definition - seeds]?.map (·.1)

/-- Match the checked owner of a specialization. The body of a resource
function keeps the declaration of that function. Every other definition is a
source function, a method or a lambda of one of these. -/
def ownedBy {json main} (req : Request json main) (f : Core.Function)
    (key : FunctionSource.Compiler.Key) : Bool :=
  validOriginWith (passes req).compiler.input (fun origin owner =>
    match fragment? req origin with
    | some resource => resource == owner
    | none => methodOwner req.checked.pureProgram origin owner) f key

theorem fragment_pure {json main} {req : Request json main} (entry : req.input.entry = none) (definition : Nat) :
    fragment? req definition = none := by simp [fragment?, passes_pure entry, Passes.pure]

/-- Without a resource entry, the owners are those of the source functions. -/
theorem ownedBy_pure {json main} {req : Request json main} (entry : req.input.entry = none) (f : Core.Function)
    (key : FunctionSource.Compiler.Key) : ownedBy req f key = validOrigin req.checked.pureProgram f key := by
  simp only [ownedBy, fragment_pure entry, validOrigin, passes_pure entry, Passes.pure]

/-- The Core functions in the order of their symbols. Reverse compilation
lists the functions that it generates before the source functions. -/
def functions {json main} (req : Request json main) : Array Core.Function :=
  if (reverseSites req).isEmpty then (core req).functions.toArray
  else ((core req).functions.mergeSort fun a b => a.id ≤ b.id).toArray

/-- The specialization of the Core function `id`. A generated backward
function takes the specialization of the function that holds its site. -/
def origin {json main} (req : Request json main) (id : Nat) : Option FunctionSource.Compiler.Key :=
  let origins := (passes req).executable.lowered.origins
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
    if (reverseSites req).isEmpty then ownedBy req f key
    else ((passes req).executable.core.module.functions[f.id]?).any fun source =>
      source.id == f.id && source.definition == f.definition && source.parameters == f.parameters &&
        source.returnType == f.returnType && ownedBy req source key

/-- The scalar body of a resource function to which a prepared definition
belongs: that body itself or a lambda of it. -/
def body? {json main} (req : Request json main) (definition : Nat) : Option Nat := do
  let entry ← (passes req).compiler.input.prepared[definition]?
  guard (fragment? req entry.definition.origin).isSome
  return entry.definition.origin

theorem body_pure {json main} {req : Request json main} (entry : req.input.entry = none) (definition : Nat) :
    body? req definition = none := by simp [body?, fragment_pure entry, guard]

/-- The functions that a link retains together: every instance of one
declaration. Each scalar body of a resource function has its own family. -/
abbrev Family := DeclId × Option Nat

def family {json main} (req : Request json main) (f : Core.Function) : Family :=
  (f.definition, (origin req f.id).bind fun key => body? req key.definition)

/-- Without a resource entry, a family is a declaration. -/
theorem family_pure {json main} {req : Request json main} (entry : req.input.entry = none) (f : Core.Function) :
    family req f = (f.definition, none) := by simp [family, body_pure entry]

/-- The Core function `id` belongs to the scalar body of a resource function,
which `omissions` records. -/
def resourceBody {json main} (req : Request json main) (id : Nat) : Bool :=
  ((origin req id).bind fun key => body? req key.definition).isSome

theorem resourceBody_pure {json main} {req : Request json main} (entry : req.input.entry = none) (id : Nat) :
    resourceBody req id = false := by simp [resourceBody, body_pure entry]

theorem functions_plain {json main} {req : Request json main} (plain : reverseSites req = []) :
    functions req = (core req).functions.toArray := by simp [functions, plain]

theorem origin_plain {json main} {req : Request json main} (plain : reverseSites req = []) (id : Nat) :
    origin req id = (passes req).executable.lowered.origins[id]? := by simp [origin, plain]

theorem originates_plain {json main} {req : Request json main} (plain : reverseSites req = [])
    (f : Core.Function) (key : FunctionSource.Compiler.Key) :
    originates req f key = ownedBy req f key := by simp [originates, plain]

/-- Static references can name a family even when the callee ignores the
argument. Recover them from the same executable pass as the direct calls. -/
abbrev StaticEdges := Std.HashMap FunctionSource.Compiler.Key (List Family)

def staticEdges {json main} (req : Request json main) : Option StaticEdges := do
  let src := passes req
  let pass := src.executable.lowered
  let keys := Std.HashSet.ofList pass.origins.toList
  let mut edges : StaticEdges := {}
  for ref in pass.familyRefs do
    let caller ← src.compiler.input.prepared[ref.caller.definition]?
    guard (keys.contains ref.caller && caller.definition.bodyScope == ref.scope)
    edges := edges.alter ref.caller (fun ids => some ((ref.target.owner, none) :: ids.getD []))
  for use in pass.staticUses do
    let caller ← use.caller
    let .concrete defId := use.target.name | none
    let target ← src.compiler.input.prepared[defId]?
    guard (keys.contains caller)
    edges := edges.alter caller (fun ids =>
      some ((target.definition.owner, body? req defId) :: ids.getD []))
  return edges

/-- The value of a body that needs no function: a literal, or integer operators
on literals. -/
def constant? : Core.Term → Option (Opcode .optimization)
  | .scope .unit => some .unit
  | .scope (.boolean b) => some (.boolean b)
  | .scope (.natural n) => some (.natural n)
  | body => match IntLiteral.body body with
    | some literal => some (.integer literal.val.value)
    | none => (ExactFold.integer body).map fun ⟨n, _⟩ => .integer n

/-- The constant of the Core function `id`, when it takes no argument and its
body needs no function. -/
def constantAt {json main} (req : Request json main) (id : Nat) : Option (Opcode .optimization) := do
  let f ← (functions req)[id]?
  guard (f.id == id && f.parameters.isEmpty)
  constant? f.body

/-- The Core functions that the schedule of the resource entry calls. A
constant body needs no call. -/
def scheduled {json main} (req : Request json main) : List Nat :=
  match entry : req.input.entry with
  | none => []
  | some id =>
    let flow := (req.checked.execution id entry).checked.context.flow.toList
    ((Storage.ValueFlow.fragments flow).eraseDups.filterMap fun fragment =>
      (req.checked.targets.entries[fragment]?).map (·.function)).filter fun id => (constantAt req id).isNone

/-- A program starts from its entry or its resource schedule. A library
starts from every root function and family edited or sealed by the root. Reaching one
specialization retains its whole emitted family, including methods whose
definition and edit owners differ. The body of a resource function is no start
of its own. -/
def closure (m : Core.Module) (root : String) (rootEdited : Std.HashSet DeclId)
    (origins : Array FunctionSource.Compiler.Key) (edges : StaticEdges)
    (family : Core.Function → Family := fun f => (f.definition, none)) (schedule : Option (List Nat) := none) :
    Std.HashSet Nat := Id.run do
  let functions := m.functions.toArray
  let mut siblings : Std.HashMap Family (List Nat) := {}
  let mut work := []
  let mut seen : Std.HashSet Nat := {}
  let starts := Std.HashSet.ofList (m.main.toList ++ schedule.getD [])
  let library := m.main.isNone && schedule.isNone
  for f in functions do
    let own := family f
    siblings := siblings.alter own (fun ids => some (f.id :: ids.getD []))
    if starts.contains f.id || (library && own.2.isNone &&
        (f.definition.scope.package.source == root || rootEdited.contains f.definition)) then
      work := f.id :: work
      seen := seen.insert f.id
  let mut expanded : Std.HashSet Family := {}
  for _ in [:functions.size] do
    let id :: rest := work | break
    work := rest
    let some f := functions[id]? | continue
    let mut nextIds := f.body.callIds
    for own in family f :: ((origins[id]?).bind (edges[·]?)).getD [] do
      unless expanded.contains own do
        nextIds := (siblings[own]?.getD []) ++ nextIds
        expanded := expanded.insert own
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

/-- The entry and all calls of a schedule must be present. Only a library
has an open set of callers. -/
def rootCovered (m : Core.Module) (root : String) (originals : Array Nat)
    (schedule : Option (List Nat) := none) : Bool :=
  let keep := Std.HashSet.ofList originals.toList
  if m.main.isSome || schedule.isSome then
    (m.main.toList ++ schedule.getD []).all keep.contains
  else m.functions.all fun f => f.definition.scope.package.source != root || keep.contains f.id

def entrySchedule {json main} (req : Request json main) : Option (List Nat) :=
  req.input.entry.map fun _ => scheduled req

/-- A declaration of the root package that has no function in the module. The
checker accepted its body: only its lowering is absent. -/
inductive Omission where
  /-- A generic declaration or a sealed family without a concrete instance. -/
  | uninstantiated (owner : DeclId)
  /-- A checked family with concrete instances outside the entry's closure. -/
  | unreachable (owner : DeclId)
  /-- A resource function. The entry of a program contains the steps of each
  one that it calls. -/
  | resource (owner : DeclId)
  deriving DecidableEq, Repr

/-- Account for every callable that the root declares and every family that
its assembly explicitly seals: each has a retained concrete definition or an
entry of this list. -/
def omissions {json main} (req : Request json main) (originals : Array Nat) : List Omission := Id.run do
  let src := req.checked.pureProgram
  let keep := Std.HashSet.ofList originals.toList
  let mut owners : Std.HashSet DeclId := {}
  let mut instances : Std.HashSet DeclId := {}
  for f in (core req).functions do
    let some key := (passes req).executable.lowered.origins[f.id]? | continue
    let some prepared := (passes req).compiler.input.prepared[key.definition]? | continue
    if prepared.definition.isLambda || (body? req key.definition).isSome then continue
    instances := instances.insert f.definition
    if keep.contains f.id then owners := owners.insert f.definition
  let declared := req.input.pureProgram.source.headers.indexed.declarations.filterMap fun d =>
    if d.owner.scope.package.source == req.input.root && (d.kind == .function || d.kind == .generic) then some d.owner
    else none
  let resources := req.input.packages.flatMap fun pkg =>
    if pkg.id.source != req.input.root then [] else pkg.modules.flatMap fun m =>
      m.functions.map fun f => Omission.resource ⟨⟨pkg.id, m.pureModule.module.path⟩, f.name⟩
  let edited := src.authority.applied.filterMap fun method =>
    if method.scope.package.source == req.input.root then some method.owner else none
  let mut absent := []
  for owner in declared ++ src.authority.headers.assembled.state.sealed.toList ++ edited do
    unless owners.contains owner do
      owners := owners.insert owner
      absent := (if instances.contains owner then Omission.unreachable owner else .uninstantiated owner) :: absent
  return absent.reverse ++ resources

/-- Check the definition of each applied root method. A library retains
all such methods. A program retains all methods of each reached family,
including nonwinning instances. -/
def rootMethodsCovered {json main} (req : Request json main) (originals : Array Nat) : Bool :=
  let src := req.checked.pureProgram
  let kept := Std.HashSet.ofList (originals.toList.filterMap fun i =>
    (passes req).executable.lowered.origins[i]?.map (·.definition))
  let fs := functions req
  let reached := Std.HashSet.ofList (originals.toList.filterMap fun i => fs[i]?.map (·.definition))
  let program := (core req).main.isSome || req.input.entry.isSome
  src.authority.applied.all fun method =>
    (method.scope.package.source != req.input.root &&
      !src.authority.headers.assembled.state.sealed.contains method.owner) ||
      src.dispatcher.definitions[(method.method,method.key)]?.any fun d =>
        kept.contains d || (program && !reached.contains method.owner)

def familiesCovered (m : Core.Module) (originals : Array Nat)
    (family : Core.Function → Family := fun f => (f.definition, none)) : Bool := Id.run do
  let mut owners : Std.HashMap Family Bool := {}
  for f in m.functions do
    let keep := originals.contains f.id
    let own := family f
    if let some prior := owners[own]? then
      if prior != keep then return false
    owners := owners.insert own keep
  return true

def callSymbol? {p : Phase} (op : Op p) : Option Nat := op.code.callee?.map (·.symbol)

/-- Local callee addresses in block and instruction order, including
repetitions and the generated functions of pullbacks. -/
def callIds {p : Phase} (f : Function p) : List Nat :=
  f.blocks.toList.flatMap fun b => b.ops.toList.filterMap callSymbol?

/-- Every emitted sibling of a static reference must survive linkage. An
unused higher-order declaration may have only its separate source audit. -/
def staticClosed {json main} (req : Request json main) (ids : Array Nat) : Bool :=
  let src := passes req
  let pass := src.executable.lowered
  let keep := Std.HashSet.ofList ids.toList
  let keys := Std.HashSet.ofList (ids.toList.filterMap (pass.origins[·]?))
  let excluded := Std.HashSet.ofList ((core req).functions.filterMap fun f =>
    if keep.contains f.id then none else some (family req f))
  let covered caller own := !keys.contains caller || !excluded.contains own
  pass.familyRefs.all (fun ref => covered ref.caller (ref.target.owner, none)) &&
    pass.staticUses.all fun use => match use.caller, use.target.name with
      | some caller, .concrete defId => (src.compiler.input.prepared[defId]?).any fun target =>
        covered caller (target.definition.owner, body? req defId)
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
      orig.id = id ∧ (passes req).executable.lowered.origins[id]? = some key ∧
      ownedBy req orig key = true ∧ CallTarget.ofCore orig key = some target ∧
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
    (resolve : Links) (observations : List Core.Output) :
    Option (Function .optimization × Array (Nat × Option String)) :=
  if orig.parameters.isEmpty && !observations.isEmpty then
    lowerObservedEntry env key orig resolve observations
  else (lowerLinkedFunction env key orig resolve).map (·, #[])

/-- A backward function has exactly one caller. Relocate both symbols
together, preserving the nominal site index, scope, seed and residuals. -/
def localSites (locals : Std.HashMap Nat Nat) (entries : List Core.Reverse.Entry) :
    List Core.Reverse.Entry :=
  entries.filterMap fun e => do
    return {e with caller := ← locals[e.caller]?, function := ← locals[e.function]?}

def sitesCovered (originals : Array Nat) (fs : Array (Function .optimization))
    (entries : List Core.Reverse.Entry) : Bool :=
  let locals := Std.HashMap.ofList originals.toList.zipIdx
  entries.all (fun e => locals.contains e.caller == locals.contains e.function) &&
    pulledBack fs.toList (localSites locals entries)

/-- Run structural lowering over each retained original body; the resolver
remaps only checked direct calls. The call of a generated backward function
is the pullback of its site. Every other call must also occur in the source
compiler's emitted-call multiset. -/
def lowerFunctions {json main} (req : Request json main) (originals : Array Nat) :
    Option (Array (Function .optimization) × Array (Nat × Option String)) := do
  let locals := Std.HashMap.ofList originals.toList.zipIdx
  let src := passes req
  let fs := functions req
  let env := (core req).declarations.indexed
  let sites := localSites locals (reverseSites req)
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
    return (linkPullbacks sites f, outputs)
  let functions := bodies.map Prod.fst
  let outputs := bodies.flatMap Prod.snd
  guard (outputs.size == req.checked.observations.length && outputs.size ≤ 4096)
  let keys := Std.HashSet.ofList (functions.toList.map (·.specialization))
  let recorded ← (src.executable.lowered.emittedCalls.filter (fun e => keys.contains e.caller)).mapM fun e => do
    return {e with id := ← locals[e.id]?}
  guard (exactCalls functions.toList recorded)
  return (functions, outputs)

/-- One disposition in original order for each accepted Core symbol. -/
def ledger {json main} (req : Request json main) (originals : Array Nat) :
    Option (Array Disposition) := do
  let src := passes req
  let locals := Std.HashMap.ofList originals.toList.zipIdx
  guard (locals.size == originals.size)
  (functions req).zipIdx.mapM fun (f,i) => do
    let key ← origin req i
    let prep ← src.compiler.input.prepared[key.definition]?
    guard (f.id == i && originates req f key)
    return ⟨i, f.definition, prep.definition.bodyScope, key, prep.finiteKey, locals[i]?⟩

/-- The MidIR modules of the Core functions of one checked request, with dense
local addresses and the exact original address and source identity of every
emitted function. An executable retains the functions that its root package
reaches. `omitted` lists the declarations of the root package without a
function in the module. A library has no entry. Each retained reverse site
has its original identity and two checked local addresses. -/
structure Linked {json main} (req : Request json main) where
  originals : Array Nat
  dispositions : Array Disposition
  opt : Module .optimization
  exe : Module .execution
  outputs : Array (Nat × Option String)
  entered : (core req).main = opt.entry.bind (originals[·]?) ∧ opt.entry.isSome = (core req).main.isSome
  accounted : ledger req originals = some dispositions
  allRoots : rootCovered (core req) req.input.root originals (entrySchedule req) = true
  omitted : List Omission
  rootSources : omissions req originals = omitted
  rootMethods : rootMethodsCovered req originals = true
  allSiblings : familiesCovered (core req) originals (family req) = true
  staticTargets : staticClosed req originals = true
  allCalls : closed (core req) originals = true
  bodies : lowerFunctions req originals = some (opt.functions, outputs)
  lowering : aligned req originals opt = true
  pulled : sitesCovered originals opt.functions (reverseSites req) = true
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

private theorem lowerBody_pure {env : Environment} {key : FunctionSource.Compiler.Key} {orig : Core.Function}
    {resolve : Links} {observations : List Core.Output} {f : Function .optimization}
    {outputs : Array (Nat × Option String)} (lowered : lowerBody env key orig resolve observations = some (f, outputs)) :
    f.PureExits := by
  unfold lowerBody at lowered
  split at lowered
  · exact lowerObservedEntry_pure lowered
  · obtain ⟨_, body, same⟩ := Option.map_eq_some_iff.mp lowered
    cases same
    exact lowerLinkedFunction_pure body

private theorem lowerFunctions_pure {json main} {req : Request json main} {originals : Array Nat}
    {functions : Array (Function .optimization)} {outputs : Array (Nat × Option String)}
    (lowered : lowerFunctions req originals = some (functions, outputs)) : ∀ f ∈ functions, f.PureExits := by
  simp only [lowerFunctions, bind, Option.bind_eq_some_iff] at lowered
  obtain ⟨bodies, made, _, _, _, _, _, _, last⟩ := lowered
  cases last
  intro f member
  obtain ⟨⟨f, written⟩, known, rfl⟩ := Array.mem_map.mp member
  obtain ⟨id, _, step⟩ := mapM_image made _ known
  simp only [Option.bind_eq_some_iff] at step
  obtain ⟨orig, _, key, _, own, _, ⟨g, _⟩, body, last⟩ := step
  cases last
  exact linkPullbacks_pure _ (lowerBody_pure body)

/-- No linked function performs a storage call or stops the program. Only the
entry of a resource program does (`MidIR.StorageEntry`). -/
theorem Linked.pureExits {json main} {req : Request json main} (a : Linked req) :
    ∀ f ∈ a.exe.functions, f.PureExits := by
  have executed := a.executed
  simp only [Module.execute, bind, Option.bind_eq_some_iff] at executed
  obtain ⟨_, _, functions, made, last⟩ := executed
  rw [← Option.some.inj last]
  intro f member b block
  obtain ⟨g, known, step⟩ := mapM_image made f member
  simp only [Function.execute, bind, Option.bind_eq_some_iff] at step
  obtain ⟨_, _, blocks, run, _, _, last⟩ := step
  cases Option.some.inj last
  obtain ⟨c, source, step⟩ := mapM_image run b block
  simp only [Block.execute, bind, Option.bind_eq_some_iff] at step
  obtain ⟨_, _, last⟩ := step
  cases Option.some.inj last
  exact lowerFunctions_pure a.bodies g known c source

/-- The link of a request without reverse sites. -/
structure Artifact {json main} (req : Request json main) extends Linked req where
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
  -- Reverse compilation places generated functions first. Index by symbol.
  let keep := closure {core req with functions := fs.toList} req.input.root rootEdited
    (passes req).executable.lowered.origins edges (family req)
    (entrySchedule req)
  return (fs.filter (fun f => keep.contains f.id)).map (·.id)

/-- The local entry of a link that retains `originals`. -/
def localEntry {json main} (req : Request json main) (originals : Array Nat) : Option Nat :=
  (core req).main.bind ((Std.HashMap.ofList originals.toList.zipIdx)[·]?)

/-- Lower the Core functions of a checked request. -/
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
  let ⟨allRoots⟩ ← certify (rootCovered m req.input.root originals (entrySchedule req) = true)
  let ⟨rootMethods⟩ ← certify (rootMethodsCovered req originals = true)
  let ⟨allSiblings⟩ ← certify (familiesCovered m originals (family req) = true)
  let ⟨staticTargets⟩ ← certify (staticClosed req originals = true)
  let ⟨allCalls⟩ ← certify (closed m originals = true)
  let ⟨lowering⟩ ← certify (aligned req originals opt = true)
  let ⟨pulled⟩ ← certify (sitesCovered originals opt.functions (reverseSites req) = true)
  match h : opt.execute, recorded : ledger req originals with
  | some exe, some dispositions =>
    return ⟨originals,dispositions,opt,exe,outputs,entered,recorded,allRoots,_,rfl,rootMethods,
      allSiblings,staticTargets,allCalls,bodies,lowering,pulled,rfl,rfl,h⟩
  | _, _ => none

/-- Link a request without a reverse site. -/
def compile {json main} (req : Request json main) (allowOutput : Bool := false) : Option (Artifact req) := do
  let ⟨noReverse⟩ ← certify (reverseSites req = [])
  let linked ← link req allowOutput
  return { toLinked := linked, noReverse }

end VastitasKernel.MidIR.PackageLink
