import VastitasOracle.ResourceSource
import VastitasOracle.IndexedAuthority
import VastitasOracle.CompositionAcceptance
import VastitasOracle.BinaryTable
import VastitasOracle.StorageSafety
import VastitasOracle.IndexedReverseCore

set_option autoImplicit false

/-! # Finite constitutional statements (#763)

#192 owns the CS, MS and CF propositions, #184 composes them, and #763
states and proves their finite v0.1.0 fragment. This module states
`CSFin`, `MSFin` and `CFFin` and proves `CSFin` (`cs_fin`) from the
existing acceptance theorems. `ConstitutionStorage` proves `MSFin`
(`ms_fin`) and `ConstitutionCategory` proves `CFFin` (`cf_fin`).

The interface of #350 is read off the public check:
- `U` is the protocol 10 wire profile of this checkout (`Admissible`).
- `P` and `E` are the request: the decoded source program with every
  package, dependency, manifest and physical file of its environment.
- `Q` is the requested profile: an executable or a library, and the target.
- `C` is the returned Core of the same checked program.
- The evidence is the checked revision and, for a build, the published
  output of `LLVM.Emission.check`.

The owner's decisions on #763 (2026-12-17):
- CS_fin relates source and Core at the identity level. Each source
  definition, owner, selected method and physical file replays to its typed,
  total Core function under the revision. No source evaluator exists, and
  Rust parsing stays an explicit premise.
- The applicable Domain obligations of the finite profile are the laws of
  the admitted finite declaration kinds, with dispatch optimality and
  authority exclusivity. The eight Domain checkers of #184 stay future work.
- MS_fin observes the call trace and the result. Every state the plan
  checker visits passes the audit, owners are used only while live and
  end once, and the published module gives the source's call trace and exit
  value for any foreign responses. Byte values are not modeled.
- CF_fin uses a generic category whose opposite reverses composition by
  definition. A checked table names such a category, and a functor from a
  named opposite is a lawful functor out of its opposite. -/
namespace VastitasOracle.Constitution
open VastitasKernel VastitasKernel.Indexed VastitasKernel.ResourceSource

/-! ## The interface -/

/-- `Admissible_U`: the request is a protocol 10 wire input that decodes to
the source program `p`. Acceptance must imply it (non-vacuity). -/
def Admissible (json : Lean.Json) (p : Program) : Prop :=
  Wire.program json = .ok p

/-- The declaration environment `E` that the request's checked program resolved. -/
abbrev declarations {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) :
    Indexed.Environment :=
  req.checked.pureProgram.authority.headers.declarations.resolved.declarations.indexed

/-! ## CS_fin: checker soundness -/

/-- The applicable Domain obligations of the admitted finite declarations:
the law of each declaration kind, over the accepted environment. -/
structure DomainLaws {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) : Prop where
  category : ∀ owner schema fields, ⟨owner, .finiteCategory schema fields⟩ ∈ declarations req →
    ∃ g, FiniteCategories.graph (FiniteCategories.view (declarations req)) schema fields = some g ∧
      (∀ x ∈ g.objects, g.identityAt x = true) ∧ (∀ f ∈ g.arrows, g.units f = true) ∧
      ∀ m ∈ g.arrows, ∀ f ∈ g.arrows, g.composable m f = true → g.ends m f = true ∧
        ∀ h ∈ g.arrows, g.composable h m = true → g.assoc h m f = true
  functor : ∀ owner schema maps, ⟨owner, .finiteFunctor schema maps⟩ ∈ declarations req →
    ∃ m, FiniteFunctors.model (FiniteCategories.view (declarations req)) schema maps = some m ∧
      VastitasOracle.FiniteFunctors.Preserves m
  iso : ∀ owner schema fields, ⟨owner, .finiteIso schema fields⟩ ∈ declarations req →
    ∃ m, FiniteIso.select (FiniteCategories.view (declarations req)) schema fields = .ok m ∧
      VastitasOracle.FiniteIso.Inverses m
  natTrans : ∀ owner schema fields, ⟨owner, .finiteNatTrans schema fields⟩ ∈ declarations req →
    ∃ m, FiniteNatTrans.model (FiniteCategories.view (declarations req)) schema fields = some m ∧
      VastitasOracle.FiniteNatTrans.Natural m
  monad : ∀ owner schema fields, ⟨owner, .finiteMonad schema fields⟩ ∈ declarations req →
    ∃ m, FiniteMonads.model (FiniteCategories.view (declarations req)) schema fields = some m ∧
      VastitasOracle.FiniteMonads.Diagrams m
  numerical : ∀ id marker representation capabilities,
    ⟨id, .implementation marker representation capabilities⟩ ∈ declarations req →
      representation.Valid (declarations req) marker capabilities

/-- What acceptance must guarantee about the same source, environment and
returned Core. -/
structure CheckerSound {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) : Prop where
  /-- Non-vacuity: acceptance implies admissibility. -/
  admissible : Admissible json req.input
  /-- The returned Core is the one of the checker run on this source. -/
  checked : ResourceSource.check req.input main = .ok req.checked
  /-- The request's revision binds the checked program. -/
  revision : Wire.RevisionMatches json req.checked
  /-- The assembly events that the authority replays are those of the
  request's own root file, in order. -/
  assembly : ∃ file items trace, AssemblySource.rootFile json = .ok file ∧
    AssemblyText.parse file.text file.offset = .ok items ∧
    AssemblySource.read json = .ok items ∧ AssemblySource.expand items = .ok trace ∧
    trace.events = req.checked.pureProgram.authority.headers.assembled.prepared.core.assembly.events
  /-- Every edit source file of the request matches its physical text. -/
  files : EditSourceFiles.check json req.input = .ok ()
  /-- Every indexed definition written in a physical module of the request
  resolves to an entry of the returned Core environment. -/
  physical : ∀ pkg ∈ req.input.packages, ∀ m ∈ pkg.modules, ∀ d ∈ m.pureModule.declarations,
    ∀ action : Indexed.Source.ResolveM Indexed.Entry,
      Wire.definitionEntry? req.checked.pureProgram.compiler.input.body.index
        ⟨⟨pkg.id, m.pureModule.module.path⟩, d.name⟩ d.body = some action →
      ∃ entry ∈ req.checked.pureProgram.compiled.core.module.declarations.indexed, action.run' [] = .ok entry
  /-- Every prepared source definition has a typed Core function of its origin. -/
  definitions : ∀ definition ∈ req.checked.pureProgram.compiler.input.prepared,
    ∃ function ∈ req.checked.pureProgram.audit.lowered.module.functions, ∃ key,
      req.checked.pureProgram.audit.lowered.origins[function.id]? = some key ∧
      key.definition = definition.definition.id ∧
      Core.Typing.FunctionTyped req.checked.pureProgram.audit.lowered.module.declarations
        (Core.Typing.signatures req.checked.pureProgram.audit.lowered.module) function
  /-- Each executable dispatch call selects the optimal method of its family,
  and its callee is the function emitted for the selected definition. -/
  dispatch : ∀ call ∈ req.checked.pureProgram.executable.lowered.dispatchCalls,
    req.checked.pureProgram.executable.lowered.origins[call.emittedId]? =
      some (FunctionSource.Compiler.Key.mk call.definition []) ∧
    ∃ family, req.checked.pureProgram.compiler.input.dispatch.families[call.target.owner]? = some family ∧
      call.key ∈ family.domain ∧
      Dispatch.Selection family.nominals.hierarchy family.checked.methods call.key (some call.method) ∧
      req.checked.pureProgram.compiler.input.dispatch.definitions[(call.method, call.key)]? = some call.definition
  /-- Both returned Cores, the pure program's and the resource values', are typed. -/
  typed : Core.Typing.ModuleTyped req.checked.pureProgram.compiled.core.module ∧
    Core.Typing.ModuleTyped req.checked.values.compiled.core.module
  /-- Every function of both returned Cores returns a typed value. -/
  total : (∀ f ∈ req.checked.pureProgram.compiled.core.module.functions,
      IndexedFunctionSafety.FunctionReturns req.checked.pureProgram.compiled.core.module f) ∧
    ∀ f ∈ req.checked.values.compiled.core.module.functions,
      IndexedFunctionSafety.FunctionReturns req.checked.values.compiled.core.module f
  /-- The edit authority replays as an exclusive trace with no open loans. -/
  authority :
    Authority.Trace req.input.pureProgram.source.headers.indexed
      req.checked.pureProgram.authority.headers.assembled.prepared {}
      req.checked.pureProgram.authority.headers.assembled.prepared.core.assembly.events
      req.checked.pureProgram.authority.headers.assembled.state ∧
    Authority.Exclusive req.checked.pureProgram.authority.headers.assembled.state ∧
    req.checked.pureProgram.authority.headers.assembled.state.loans = []
  /-- Every resource body has a checked storage plan. -/
  ownership : ∀ function ∈ req.checked.lowered.functions,
    ∃ result ∈ req.checked.library.bodies, result.function = function.id ∧
      Storage.checkPlan result.statements = .ok result.resources
  /-- The admitted finite declaration kinds satisfy their laws. -/
  laws : DomainLaws req

/-- **CS_fin.** Every request accepted by the public check satisfies
`CheckerSound` over its own source, environment and returned Core. -/
def CSFin : Prop :=
  ∀ (json : Lean.Json) (main : Bool) (req : Wire.CheckedInput json main),
    Wire.check json main = .ok req → CheckerSound req

/-- Every request accepted by the public check is checker sound. -/
theorem checker_sound {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) :
    CheckerSound req where
  admissible := req.decoded
  checked := req.accepted
  revision := req.revisionMatches
  assembly := ⟨req.assemblySource.file, req.assemblySource.items, req.assemblySource.trace,
    req.assemblySource.supplied, req.assemblySource.lexical, req.assemblySource.decoded,
    req.assemblySource.expanded, req.assemblySource.exactEvents⟩
  files := req.editSources
  physical _ hp _ hm _ hd action selected :=
    ResourceSource.resolved_physical_definition req hp hm hd action selected
  definitions definition member := IndexedAuthority.definition_body_checked req.checked.pureProgram definition member
  dispatch call member := ⟨IndexedDispatch.dispatch_call_emitted req.checked.pureProgram.executable call member,
    (IndexedDispatch.dispatch_call_selected req.checked.pureProgram.executable call member).2.2.2⟩
  typed := ⟨req.checked.pureProgram.compiled.core.typed, req.checked.values.compiled.core.typed⟩
  total := ⟨IndexedReverseCore.compiled_functions_total req.checked.pureProgram.compiled,
    IndexedReverseCore.compiled_functions_total req.checked.values.compiled⟩
  authority := ResourceSource.original_authority req.checked
  ownership function member := by
    obtain ⟨result, inBodies, same, _, plan⟩ := ResourceSource.every_resource_body req.checked function member
    exact ⟨result, inBodies, same, plan⟩
  laws := {
    category := fun _ _ _ member =>
      FiniteCategories.checked_category req.checked.pureProgram.authority.headers.declarations member
    functor := fun _ _ _ member => (ResourceSource.public_finite_functor req member).2
    iso := fun _ _ _ member => (ResourceSource.public_finite_iso req member).2
    natTrans := fun _ _ _ member => (ResourceSource.public_finite_nat_trans req member).2
    monad := fun _ _ _ member => (ResourceSource.public_finite_monad req member).2
    numerical := fun id marker representation capabilities member =>
      ResourceSource.public_numerical_declaration req id marker representation capabilities member }

/-- **CS_fin** holds. -/
theorem cs_fin : CSFin := fun _ _ req _ => checker_sound req

/-! ## MS_fin: storage-to-value refinement -/

/-- The actions of one execution path of a plan. A branch takes either arm. -/
inductive Path : List Storage.Statement → List Storage.Action → Prop
  | nil : Path [] []
  | action {action : Storage.Action} {rest : List Storage.Statement} {actions : List Storage.Action} :
      Path rest actions → Path (.action action :: rest) (action :: actions)
  | yes {condition : Bool} {yes no rest : List Storage.Statement} {inside after : List Storage.Action} :
      Path yes inside → Path rest after → Path (.branch condition yes no :: rest) (inside ++ after)
  | no {condition : Bool} {yes no rest : List Storage.Statement} {inside after : List Storage.Action} :
      Path no inside → Path rest after → Path (.branch condition yes no :: rest) (inside ++ after)

/-- The owner that an action creates. -/
def creates : Storage.Action → List Storage.Symbol
  | .allocate owner _ _ => [owner]
  | .move _ target => [target]
  | _ => []

/-- The owner that an action ends, by moving or dropping it. -/
def ends : Storage.Action → List Storage.Symbol
  | .move source _ => [source]
  | .drop owner => [owner]
  | _ => []

/-- The owner that an action uses. -/
def uses : Storage.Action → List Storage.Symbol
  | .move source _ => [source]
  | .drop owner => [owner]
  | .borrow _ (.owner owner) _ _ => [owner]
  | _ => []

/-- Owners are linear along a path: each is created at most once, used only
after it is created and before it ends, and ends exactly as often as it is
created. So nothing is used after a move or drop, and nothing is released
twice or leaked. -/
def OwnersLinear (actions : List Storage.Action) : Prop :=
  ∀ owner : Storage.Symbol,
    (actions.flatMap creates).count owner ≤ 1 ∧
    (actions.flatMap creates).count owner = (actions.flatMap ends).count owner ∧
    ∀ (i : Nat) (action : Storage.Action), actions[i]? = some action → owner ∈ uses action →
      (∃ j < i, ∃ earlier, actions[j]? = some earlier ∧ owner ∈ creates earlier) ∧
      ∀ j < i, ∀ earlier, actions[j]? = some earlier → owner ∉ ends earlier

/-- The states that the plan checker visits from `state` with `fuel`: each
action's state, each arm's states and each join. -/
inductive Visits : Nat → Storage.State → List Storage.Statement → Storage.State → Prop
  | start {fuel : Nat} {state : Storage.State} {plan : List Storage.Statement} : Visits fuel state plan state
  | action {fuel : Nat} {state after visited : Storage.State} {action : Storage.Action}
      {rest : List Storage.Statement} :
      Storage.checkAction state action = .ok after → Visits fuel after rest visited →
      Visits (fuel + 1) state (.action action :: rest) visited
  | yes {fuel : Nat} {state visited : Storage.State} {condition : Bool} {yes no rest : List Storage.Statement} :
      Visits fuel state yes visited → Visits (fuel + 1) state (.branch condition yes no :: rest) visited
  | no {fuel : Nat} {state left visited : Storage.State} {condition : Bool}
      {yes no rest : List Storage.Statement} :
      Storage.run fuel state yes = .ok left →
      Visits fuel { state with nextAllocation := left.nextAllocation } no visited →
      Visits (fuel + 1) state (.branch condition yes no :: rest) visited
  | joined {fuel : Nat} {state left right joined visited : Storage.State} {condition : Bool}
      {yes no rest : List Storage.Statement} :
      Storage.run fuel state yes = .ok left →
      Storage.run fuel { state with nextAllocation := left.nextAllocation } no = .ok right →
      Storage.join left right = .ok joined → Visits fuel joined rest visited →
      Visits (fuel + 1) state (.branch condition yes no :: rest) visited

/-- Memory safety of one state: two active loans of one allocation with a
writer share no byte, and every byte of a live reading loan is initialized. -/
def SafeState (state : Storage.State) : Prop :=
  (∀ left ∈ state.loans, ∀ right ∈ state.loans, left.name ≠ right.name →
    left.allocation = right.allocation → ∀ allocation, state.allocation? left.allocation = some allocation →
    state.suspended left.name = false → state.suspended right.name = false →
    (left.access.writes = true ∨ right.access.writes = true) →
    ∀ byte, StorageRegions.ContainsByte left.layout allocation.scalar byte →
      ¬ StorageRegions.ContainsByte right.layout allocation.scalar byte) ∧
  ∀ loan ∈ state.loans, ∀ allocation, state.allocation? loan.allocation = some allocation →
    loan.access.reads = true → ∀ byte, StorageRegions.ContainsByte loan.layout allocation.scalar byte →
      StorageRegions.Initialized allocation.scalar byte allocation.initialization

/-- A checked plan is memory safe: every visited state is safe and owners are
linear on every path. -/
def PlanSafe (plan : List Storage.Statement) : Prop :=
  (∀ visited, Visits 4096 {} plan visited → SafeState visited) ∧
  ∀ actions, Path plan actions → OwnersLinear actions

open StageValidation (Refines parsed sourceRun modelRun sourceOf storageSource Effects) in
/-- What acceptance must guarantee about the storage of one request. The fields
after `entry` hold for each published program with a resource entry. Its entry has
storage calls or guards when `Effects` holds. -/
structure StorageSafe {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) : Prop where
  /-- Every resource body's plan is memory safe. -/
  bodies : ∀ result ∈ req.checked.library.bodies, PlanSafe result.statements
  /-- The entry's plan of the storage with constant extents is memory safe. -/
  entry : ∀ (entry : Nat) (found : req.input.entry = some entry),
    PlanSafe (req.checked.execution entry found).checked.statements
  /-- The plan of each run that the compilation checked is memory safe. It has
  the arms and the extents of the run. After a false guard, the owners that are
  left belong to the arena. -/
  runs : ∀ (header : LLVM.TargetHeader) (a : LLVM.ExactFlow.Program req header)
    (s : MidIR.StorageEntry.Checked a.linked) (fuel : Nat) (value : Option Int)
    (r : MidIR.StorageEntry.Performed s fuel value),
      (∀ visited, Visits 4096 {} r.plan visited → SafeState visited) ∧
      (value.isSome = true → ∀ actions, Path r.plan actions → OwnersLinear actions)
  /-- Under each checked assignment of the numerical inputs, transfers give a
  safe plan with the exact ordered host calls and the selected return value.
  On failure the arena is released, including after a failed extent guard. -/
  transfers : ∀ (header : LLVM.TargetHeader) (a : LLVM.ExactFlow.Program req header)
    (s : MidIR.StorageEntry.Checked a.linked), a.assembled = .entry s →
    ∀ {fuel value inputs} (r : MidIR.StorageEntry.CellReplay.Performed s fuel inputs value),
      (∀ visited, Visits 4096 {} r.plan visited → SafeState visited) ∧
      (value.isSome = true → ∀ actions, Path r.plan actions → OwnersLinear actions) ∧
      ∀ (σ : Type) (state : σ) (host : HostRun.Host σ),
        ResourceProgram.process a.model (fuel - 1) host (some state) r.log.cells =
          some (ResourceProgram.processCalls host (value.map LLVM.exitStatus) state r.calls) ∧
        (ResourceProgram.processCalls host (value.map LLVM.exitStatus) state r.calls).2.releases = true
  /-- A program without storage of run-time extents and without a loop ran within
  the limits of its compilation, so the fields about a run apply to it. -/
  ran : ∀ (header : LLVM.TargetHeader) (a : LLVM.ExactFlow.Program req header)
    (s : MidIR.StorageEntry.Checked a.linked), a.assembled = .entry s →
    Storage.Shapes.Flow.contains (MidIR.StorageEntry.context req s.entry s.selected).flow.toList = false →
    a.model.looping = false → Nonempty (LLVM.ExactFlow.Evaluated a.assembled a.model) ∨
      ∃ r : LLVM.ExactFlow.Exchanged a.assembled a.model, r.value.isSome = true
  /-- Each run of a program with storage calls that ends has released its arena,
  for any foreign responses. -/
  released : ∀ (header : LLVM.TargetHeader) (a : LLVM.ExactFlow.Program req header)
    (s : MidIR.StorageEntry.Checked a.linked), a.assembled = .entry s → Effects a.toArtifact →
    ∀ (σ : Type) (state : σ) (host : HostRun.Host σ) (depth : Nat) cells calls exit,
      ResourceProgram.process a.model depth host (some state) cells = some (calls, exit) → exit.releases = true
  /-- A program with storage calls that runs within the limits of one
  compilation ends for any foreign responses. -/
  cleanup : ∀ (header : LLVM.TargetHeader) (a : LLVM.ExactFlow.Program req header)
    (s : MidIR.StorageEntry.Checked a.linked), a.assembled = .entry s → Effects a.toArtifact →
    ∀ (run : LLVM.ExactFlow.Evaluated a.assembled a.model) (σ : Type) (state : σ) (host : HostRun.Host σ),
      ∃ calls exit, ResourceProgram.process a.model (run.fuel - 1) host (some state) = some (calls, exit) ∧
        exit.releases = true
  /-- Such a program gives the source's call trace and exit value for any foreign
  responses, with or without GEMM and diagonal calls. -/
  refines : ∀ (header : LLVM.TargetHeader) (a : LLVM.ExactFlow.Program req header)
    (s : MidIR.StorageEntry.Checked a.linked) (bytes : List UInt8), a.assembled = .entry s → Effects a.toArtifact →
    LLVM.ExactFlow.Evaluated a.assembled a.model → LLVM.ExactFlow.parse bytes = some a.model →
    ∀ (σ : Type) (state : σ) (host : HostRun.Host σ),
      Refines (sourceRun state host).Behaves
        (parsed LLVM.ExactFlow.parse (modelRun state host)).Behaves (sourceOf s) bytes
  /-- A program that stops at a false guard performs the calls of the source before
  the guard, up to the first failure. It releases its arena and exits with
  status 1. -/
  stopped : ∀ (header : LLVM.TargetHeader) (a : LLVM.ExactFlow.Program req header)
    (s : MidIR.StorageEntry.Checked a.linked), a.assembled = .entry s →
    ∀ run : LLVM.ExactFlow.Stopped a.assembled a.model, Effects a.toArtifact ∧
      ∃ calls, storageSource.Behaves (sourceOf s) (calls, none) ∧
        ∀ (σ : Type) (state : σ) (host : HostRun.Host σ), ∃ performed, performed <+: calls ∧
          ResourceProgram.process a.model (run.fuel - 1) host (some state) = some (performed, .failed)
  /-- A program without storage calls acquires no arena: the source performs no
  call, and the module returns the source's exit value. -/
  immediate : ∀ (header : LLVM.TargetHeader) (a : LLVM.ExactFlow.Program req header)
    (s : MidIR.StorageEntry.Checked a.linked), a.assembled = .entry s → ¬ Effects a.toArtifact →
    ∀ run : LLVM.ExactFlow.Evaluated a.assembled a.model,
      storageSource.Behaves (sourceOf s) ([], some run.value) ∧
      ∀ (σ : Type) (arena : Option σ) (host : HostRun.Host σ),
        ResourceProgram.process a.model (run.fuel - 1) host arena = some ([], .immediate (LLVM.exitStatus run.value))

/-- **MS_fin.** Every request accepted by the public check satisfies
`StorageSafe`. -/
def MSFin : Prop :=
  ∀ (json : Lean.Json) (main : Bool) (req : Wire.CheckedInput json main),
    Wire.check json main = .ok req → StorageSafe req

/-! ## CF_fin: contravariant correspondence -/

/-- A category, independent of any kernel table. -/
structure Category where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z

/-- The identity and associativity laws. -/
structure Category.Lawful (C : Category) : Prop where
  id_comp : ∀ {x y : C.Obj} (f : C.Hom x y), C.comp (C.id y) f = f
  comp_id : ∀ {x y : C.Obj} (f : C.Hom x y), C.comp f (C.id x) = f
  assoc : ∀ {w x y z : C.Obj} (h : C.Hom y z) (g : C.Hom x y) (f : C.Hom w x),
    C.comp h (C.comp g f) = C.comp (C.comp h g) f

/-- The opposite category reverses every morphism and every composite. -/
def Category.op (C : Category) : Category where
  Obj := C.Obj
  Hom x y := C.Hom y x
  id := C.id
  comp g f := C.comp f g

/-- The opposite composite is the reversed composite, by definition. -/
theorem Category.op_comp (C : Category) {x y z : C.Obj} (g : C.op.Hom y z) (f : C.op.Hom x y) :
    C.op.comp g f = C.comp f g := rfl

/-- The opposite of a lawful category is lawful. -/
theorem Category.Lawful.op {C : Category} (law : C.Lawful) : C.op.Lawful where
  id_comp f := law.comp_id f
  comp_id f := law.id_comp f
  assoc h g f := (law.assoc f g h).symm

/-- A functor between categories. -/
structure Functor (C D : Category) where
  obj : C.Obj → D.Obj
  map : {x y : C.Obj} → C.Hom x y → D.Hom (obj x) (obj y)

/-- A functor preserves identities and composites. -/
structure Functor.Lawful {C D : Category} (F : Functor C D) : Prop where
  map_id : ∀ x, F.map (C.id x) = D.id (F.obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y), F.map (C.comp g f) = D.comp (F.map g) (F.map f)

/-- `C` is named by the checked finite graph `g`. Objects and morphisms have
distinct table names, every table object and arrow names exactly one of
them, and the table's endpoints, identities and composites are those of `C`. -/
structure Names (g : FiniteCategories.Graph) (C : Category) where
  object : C.Obj → String
  arrow : {x y : C.Obj} → C.Hom x y → String
  object_injective : ∀ x y, object x = object y → x = y
  arrow_injective : ∀ {x y x' y' : C.Obj} (f : C.Hom x y) (f' : C.Hom x' y'),
    arrow f = arrow f' → x = x' ∧ y = y' ∧ HEq f f'
  objects : ∀ name, name ∈ g.objects ↔ ∃ x, object x = name
  arrows : ∀ name, name ∈ g.arrows ↔ ∃ (x y : C.Obj) (f : C.Hom x y), arrow f = name
  source : ∀ {x y : C.Obj} (f : C.Hom x y), g.src[[arrow f]]? = some (object x)
  target : ∀ {x y : C.Obj} (f : C.Hom x y), g.dst[[arrow f]]? = some (object y)
  identity : ∀ x, g.identity[[object x]]? = some (arrow (C.id x))
  composite : ∀ {x y z : C.Obj} (h : C.Hom y z) (f : C.Hom x y),
    g.composition[[arrow h, arrow f]]? = some (arrow (C.comp h f))

/-- A named functor from the opposite of `base` denotes a lawful functor out
of `B.op`, where `B` is the category named by the graph selected for `base`
(itself possibly an opposite) and `D` the one named by the target graph. -/
structure OppositeSound {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) : Prop where
  functor : ∀ owner schema maps categorySchema base fields g,
    ⟨owner, .finiteFunctor schema maps⟩ ∈ declarations req →
    FiniteCategories.view (declarations req) maps.source = some (.finiteOpposite categorySchema base) →
    FiniteCategories.categoryView (FiniteCategories.view (declarations req)) base = some (fields, g) →
    ∃ m, FiniteFunctors.model (FiniteCategories.view (declarations req)) schema maps = some m ∧
      ∃ (B D : Category) (nb : Names g B) (nd : Names m.target D) (F : Functor B.op D),
        B.Lawful ∧ D.Lawful ∧ F.Lawful ∧
        (∀ x, m.objects[[nb.object x]]? = some (nd.object (F.obj x))) ∧
        ∀ {x y : B.Obj} (f : B.Hom y x), m.arrows[[nb.arrow f]]? = some (nd.arrow (F.map (C := B.op) f))

/-- A library function whose Core body reads the composite of a named opposite
at its two parameters gives the opposite composite for every pair of arrows, in
its returned Core function and in the module that its bytes parse to: the row
argument is the arrow applied after, the column argument the one before. The
word of an argument is the position of its arrow in the sort of the parameter.
The word of the result is the position of the composite in the sort of the
output, at every call depth. -/
def LookupSound {json : Lean.Json} {req : Wire.CheckedInput json false} {header : LLVM.TargetHeader}
    (a : LLVM.ExactFlow.Library req header) : Prop :=
  ∀ (i id : Nat) (fn : Core.Function) (site : BinaryTable.Site), a.linked.originals[i]? = some id →
    (MidIR.PackageLink.functions req)[id]? = some fn → fn.parameters = site.params → fn.body = site.body →
  ∀ category schema base fields g,
    site.category = some category →
    FiniteCategories.view (declarations req) category = some (.finiteOpposite schema base) →
    FiniteCategories.categoryView (FiniteCategories.view (declarations req)) base = some (fields, g) →
    ∃ (B : Category) (nb : Names g B), ∀ (bytes : List UInt8), LLVM.ExactFlow.parse bytes = some a.model →
      ∀ (row col : Nat) {x y z : B.Obj} (h : B.Hom z y) (f : B.Hom y x),
      (FiniteSort.tags (declarations req) site.after).bind (·[row]?) = some (nb.arrow h) →
      (FiniteSort.tags (declarations req) site.before).bind (·[col]?) = some (nb.arrow f) →
      (∀ fuel, ((Core.Semantics.bindArguments fn.parameters
          (site.order (.finiteTag site.after (nb.arrow h)) (.finiteTag site.before (nb.arrow f)))).bind
        fun values => Core.Semantics.eval (MidIR.PackageLink.core req) (fuel + 4) values fn.body) =
        some (.finiteTag site.output (nb.arrow (B.op.comp (x := x) (y := y) (z := z) h f)))) ∧
      ∃ n, (FiniteSort.tags (declarations req) site.output).bind
          (·.idxOf? (nb.arrow (B.op.comp (x := x) (y := y) (z := z) h f))) = some n ∧
        ∀ d, FlowRefinement.invoke a.model (d + 1) i (site.order (.natural row) (.natural col)) = some (.natural n)

/-- **CF_fin.** Every accepted request's functors from named opposites are
lawful functors out of the opposite category, and every library function over
the composite of a named opposite returns the opposite composite. Non-vacuity: some
lawful category (S3 on one object) is named by a finite graph with two
endomorphisms whose composite and opposite composite differ, and the
opposite graph's table returns the opposite composite. -/
def CFFin : Prop :=
  (∀ (json : Lean.Json) (main : Bool) (req : Wire.CheckedInput json main),
    Wire.check json main = .ok req → OppositeSound req) ∧
  (∀ (json : Lean.Json) (req : Wire.CheckedInput json false) (header : LLVM.TargetHeader)
    (a : LLVM.ExactFlow.Library req header),
    Wire.check json false = .ok req → LookupSound a) ∧
  ∃ (g : FiniteCategories.Graph) (B : Category) (nb : Names g B), B.Lawful ∧
    ∃ (x : B.Obj) (h f : B.Hom x x), nb.arrow (B.comp h f) ≠ nb.arrow (B.op.comp h f) ∧
      g.opposite.composition[[nb.arrow h, nb.arrow f]]? = some (nb.arrow (B.op.comp h f))

end VastitasOracle.Constitution
