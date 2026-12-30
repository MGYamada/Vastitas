import VastitasOracle.FlowCertificate.Subject
import VastitasOracle.CompositionAcceptance
import VastitasOracle.Support
import VastitasOracle.ResourceSource
import VastitasOracle.IndexedDispatch
import VastitasOracle.IndexedReverseCore
import VastitasKernel.LLVM.Emission
import VastitasKernel.TypeChecker

set_option autoImplicit false

namespace VastitasOracle.FlowCertificate
open VastitasKernel VastitasKernel.LLVM

/-- The public result behind an artifact and its text, with the integer that
the module returns: a program that runs within the limits of one compilation,
or a library, which has no entry. -/
inductive Returned (wire : Lean.Json) (header : TargetHeader) (requireMain : Bool) :
    {main : Bool} → {req : ResourceSource.Wire.CheckedInput wire main} →
      LLVM.ExactFlow.Artifact req header → String → Option Int → Option Transfers → Type
  | program {main : Bool} {req : ResourceSource.Wire.CheckedInput wire main} (a : LLVM.ExactFlow.Program req header)
      (text : String) (parsed : LLVM.ExactFlow.parse text.toUTF8.data.toList = some a.model)
      (run : LLVM.ExactFlow.Evaluated a.assembled a.model) (ran : a.run = .evaluated run)
      (returned : Emission.check wire header requireMain = .ok (.program a text parsed)) :
      Returned wire header requireMain a.toArtifact text (some run.value) none
  | exchange {main : Bool} {req : ResourceSource.Wire.CheckedInput wire main} (a : LLVM.ExactFlow.Program req header)
      (text : String) (parsed : LLVM.ExactFlow.parse text.toUTF8.data.toList = some a.model)
      (run : LLVM.ExactFlow.Exchanged a.assembled a.model) (ran : a.run = .exchanged run)
      (n : Int) (result : run.value = some n) (closed : run.stages.log.inputs = [])
      (returned : Emission.check wire header requireMain = .ok (.program a text parsed)) :
      Returned wire header requireMain a.toArtifact text (some n) (some run.stages.log.values.toList)
  | library {req : ResourceSource.Wire.CheckedInput wire false} (a : LLVM.ExactFlow.Library req header)
      (text : String) (parsed : LLVM.ExactFlow.parse text.toUTF8.data.toList = some a.model)
      (returned : Emission.check wire header requireMain = .ok (.library a text parsed)) :
      Returned wire header requireMain a.toArtifact text none none

/-- Witnesses that this particular subject came from the exact public result:
a program that runs within the limits of one compilation, or a library. -/
structure Publication (s : Subject) (requireMain : Bool) where
  main : Bool
  req : ResourceSource.Wire.CheckedInput s.wire main
  artifact : LLVM.ExactFlow.Artifact req s.header
  text : String
  parsed : LLVM.ExactFlow.parse text.toUTF8.data.toList = some artifact.model
  returned : Returned s.wire s.header requireMain artifact text s.value s.transfers
  revision : artifact.exe.revision = s.revision
  graph : artifact.model = s.code
  /-- No certificate covers a generated reverse function. -/
  noReverse : VastitasKernel.MidIR.PackageLink.reverseSites req = []

/-- The closed certificate and the public checker recover the same package
identities, root and ordered dependency targets before method selection. -/
theorem published_packages {s : Subject} (v : Valid s) {requireMain : Bool} (p : Publication s requireMain) :
    CertificatePackages.ofProgram p.req.input = s.packages :=
  Except.ok.inj ((CertificatePackages.of_decoded p.req.decoded).symm.trans v.owners)

/-- The source and target of a capture remain available even if the
public request also carried dependency tokens. -/
structure CaptureAt (wire : Lean.Json) (header : TargetHeader) (main : Bool) where
  subject : Subject
  result : Publication subject main
  input : subject.wire = wire
  target : subject.header = header
  physical : PhysicalSources.layout subject.wire = .ok subject.sources
  owners : subject.packages = CertificatePackages.ofProgram result.req.input

/-- Capture all fields in one execution of the real public emitter. The typed
publication equation stays available to the composition theorem. -/
def captureOutput {wire : Lean.Json} {header : TargetHeader} {requireMain : Bool}
    (output : Except Diagnostic (Emission.Output wire header))
    (published : Emission.check wire header requireMain = output) :
    Option (CaptureAt wire header requireMain) :=
  let subject {main : Bool} {req : ResourceSource.Wire.CheckedInput wire main}
      (a : LLVM.ExactFlow.Artifact req header) (text : String)
      (parsed : LLVM.ExactFlow.parse text.toUTF8.data.toList = some a.model) {value : Option Int}
      {transfers : Option Transfers} (returned : Returned wire header requireMain a text value transfers) : Option (CaptureAt wire header requireMain) :=
    if plain : VastitasKernel.MidIR.PackageLink.reverseSites req = [] then
      match h : PhysicalSources.layout wire with
      | .error _ => none
      | .ok sources =>
        let s : Subject := ⟨wire, a.exe.revision, sources, CertificatePackages.ofProgram req.input, header,
          a.model, text.toUTF8.data.toList, value, transfers⟩
        some ⟨s, ⟨main, req, a, text, parsed, returned, rfl, rfl, plain⟩, rfl, rfl, h, rfl⟩
    else none
  match output with
  | .ok (.program a text parsed) =>
    match ran : a.run with
    | .evaluated run => subject a.toArtifact text parsed (.program a text parsed run ran published)
    | .exchanged run =>
      match result : run.value with
      | none => none
      | some n =>
        if closed : run.stages.log.inputs = [] then
          subject a.toArtifact text parsed (.exchange a text parsed run ran n result closed published)
        else none
    -- No certificate covers a run that stops at a guard or passes the limits.
    | .stopped _ | .exhausted _ => none
  | .ok (.library a text parsed) => subject a.toArtifact text parsed (.library a text parsed published)
  | _ => none

def captureAt (wire : Lean.Json) (header : TargetHeader) (requireMain : Bool) :
    Option (CaptureAt wire header requireMain) := do
  let checked ← (ResourceSource.Wire.typeCheck wire .proof).toOption
  match checked with
  | ⟨.direct, _, req, entry, admitted, _, _, _⟩ =>
    captureOutput (Emission.emit req header requireMain)
      (Emission.emit_eq_check admitted entry header requireMain).symm
  | _ => none

def capture (wire : Lean.Json) (header : TargetHeader) (requireMain : Bool) :
    Option ((s : Subject) × Publication s requireMain) :=
  (captureAt wire header requireMain).map fun c => ⟨c.subject, c.result⟩

/-- Reading a captured slot gives exactly the value used in both MidIR
traces and in the model of the printed module. -/
theorem read_log (log : MidIR.StorageEntry.CellReplay.Log) :
    readCell log.values.toList = log.cells := by
  funext k
  unfold readCell MidIR.StorageEntry.CellReplay.Log.cells
  cases found : log.values.toList.lookup k with
  | none =>
    have missing := List.lookup_eq_none_iff.mp found
    cases v : log.values[k]? with
    | none => rfl
    | some x =>
      have present := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr v
      simpa using missing (k,x) present
  | some x =>
    obtain ⟨l,r,h,_⟩ := List.lookup_eq_some_iff.mp found
    exact (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (by rw [h]; simp)).symm

/-- A closed resource entry either has the usual scalar run or supplies
the checked observations of its own storage, with no foreign result assumed. -/
inductive ResourceRun {wire : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput wire main}
    {linked : MidIR.PackageLink.Linked req} (c : MidIR.StorageEntry.Checked linked) (fuel : Nat) (n : Int) :
    Option Transfers → Type
  | regular (r : MidIR.StorageEntry.Performed c fuel (some n)) : ResourceRun c fuel n none
  | exchanged (r : MidIR.StorageEntry.CellReplay.Performed c fuel MidIR.StorageEntry.CellReplay.zeroInput (some n))
      (closed : r.log.inputs = []) : ResourceRun c fuel n (some r.log.values.toList)

def ResourceRun.calls {wire : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput wire main}
    {linked : MidIR.PackageLink.Linked req} {c : MidIR.StorageEntry.Checked linked} {fuel n xs} :
    ResourceRun c fuel n xs → List MidIR.StorageEffects.Call
  | .regular r => r.calls
  | .exchanged r _ => r.calls

/-- Both paths keep the source value for all larger fuel and the two
phase values. The transfer path also fixes the complete cell log. -/
def SourceRun {wire : Lean.Json} {header : TargetHeader} {main : Bool}
    {req : ResourceSource.Wire.CheckedInput wire main} (a : LLVM.ExactFlow.Artifact req header)
    (n : Int) : Option Transfers → Prop
  | none => ∃ fuel,
    (∀ k ≥ fuel, ExactFlow.sourceEntry a.assembled k = some (.integer n)) ∧
    PackageLink.entry a.opt fuel = some (.integer n) ∧
    PackageLink.entry a.exe fuel = some (.integer n) ∧
    ∀ c, a.assembled = .entry c → Nonempty (MidIR.StorageEntry.Performed c fuel (some n))
  | some xs => ∃ (c : MidIR.StorageEntry.Checked a.linked) (fuel : Nat)
      (r : MidIR.StorageEntry.CellReplay.Performed c fuel MidIR.StorageEntry.CellReplay.zeroInput (some n)),
    a.assembled = .entry c ∧ r.log.inputs = [] ∧ xs = r.log.values.toList ∧
    ∀ k ≥ fuel, MidIR.StorageEntry.CellReplay.source c k MidIR.StorageEntry.CellReplay.zeroInput =
      some (some (.integer n), r.plan, r.log)

/-- The status of a closed entry is the low byte of its checked integer.
A library has no entry. -/
def Entry {s : Subject} {requireMain : Bool} (p : Publication s requireMain) : Option Int → Prop
  | some n => SourceRun p.artifact n s.transfers ∧
    s.modelValue.map (fun n => (exitStatus n).toNat) = some ((n % 256).toNat)
  | none => s.code.entry = none

private theorem returned_entry {wire : Lean.Json} {header : TargetHeader} {requireMain main : Bool}
    {req : ResourceSource.Wire.CheckedInput wire main} {a : LLVM.ExactFlow.Artifact req header}
    {text : String} {n : Int} {xs : Option Transfers} :
    Returned wire header requireMain a text (some n) xs → SourceRun a n xs
  | .program a _ _ run _ _ => by
    obtain ⟨source, opt, exe, _⟩ := ExactFlow.correspondence a run
    exact ⟨run.fuel, source, opt, exe, fun c resource =>
      ⟨cast (congrArg (·.Stages run.fuel run.value) resource) run.stages⟩⟩
  | .exchange a _ _ run _ _ result closed _ => by
    have witness : ∀ v, (r : MidIR.StorageEntry.CellReplay.Performed run.schedule run.fuel
        MidIR.StorageEntry.CellReplay.zeroInput v) → v = some n → r.log.inputs = [] →
        SourceRun a.toArtifact n (some r.log.values.toList) := by
      rintro _ r rfl h
      exact ⟨_,_,r,run.same,h,rfl,StorageEntry.cell_stable r.ran⟩
    exact witness _ _ result closed

/-- The executable stage needs evaluation, exact printing and the layout
of its own request. A dependency replay can certify the original texts
while supplying the layout of its checked header projection here. -/
theorem corresponds_at {s : Subject} (evaluated : s.Evaluated)
    (printed : s.code.print = s.bytes) (physical : PhysicalSources.layout s.wire = .ok s.sources)
    {requireMain : Bool} (p : Publication s requireMain) :
    p.text.toUTF8.data.toList = s.bytes ∧
    LLVM.ExactFlow.parse s.bytes = some s.code ∧
    p.artifact.exe.revision = s.revision ∧
    Entry p s.value ∧
    Composition.Published p.artifact s.bytes ∧
    (∀ c, p.artifact.assembled = .entry c → Composition.Scheduled p.artifact c s.bytes) ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  have obs := ExactFlow.published p.artifact _ p.parsed
  have bytes := obs.1.trans ((congrArg LLVM.ExactFlow.Code.print p.graph).trans printed)
  refine ⟨bytes, bytes ▸ p.graph ▸ p.parsed, p.revision, ?_, bytes ▸ Composition.published p.artifact _ p.parsed,
    fun c resource => bytes ▸ Composition.scheduled p.artifact resource _ p.parsed, physical, p.revision.symm.trans obs.2.2.2.1⟩
  have returned := p.returned
  unfold Subject.Evaluated at evaluated
  cases value : s.value with
  | none => exact (by simpa only [value] using evaluated : s.code.entry = none)
  | some n =>
    simp only [value] at evaluated
    exact ⟨returned_entry (value ▸ returned), by simp [evaluated, exitStatus_exact]⟩

/-- A valid subject with a publication has the published bytes and module, and
its integer is the value of the entry. Every function of the module, called or
not, has the statements of `Composition.Published` at these bytes: it computes
its MidIR function for all arguments, a straight function computes its Core
function, and a table or forwarding function has a contract for every word of
a foreign caller. The entry of a resource program has those of
`Composition.Scheduled`: its calls are those of the checked schedule, and it
performs them up to the first failure under every storage runtime. -/
theorem corresponds {s : Subject} (valid : Valid s) {requireMain : Bool} (p : Publication s requireMain) :
    p.text.toUTF8.data.toList = s.bytes ∧
    LLVM.ExactFlow.parse s.bytes = some s.code ∧
    p.artifact.exe.revision = s.revision ∧
    Entry p s.value ∧
    Composition.Published p.artifact s.bytes ∧
    (∀ c, p.artifact.assembled = .entry c → Composition.Scheduled p.artifact c s.bytes) ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  exact corresponds_at valid.evaluated valid.printed valid.physical p

/-- For every response of the storage runtime, a run of the certified module
performs a prefix of the calls that the storage checker resolves for the run of
the source, and either exit from an acquired arena releases it. A module without
a storage call creates no arena. -/
theorem published_cleanup {s : Subject} (valid : Valid s) {requireMain : Bool} (p : Publication s requireMain)
    {n : Int} (value : s.value = some n) {c : MidIR.StorageEntry.Checked p.artifact.linked}
    (resource : p.artifact.assembled = .entry c) :
    ∃ (fuel : Nat) (r : ResourceRun c fuel n s.transfers) (f : LLVM.ExactFlow.Func),
      s.code.functions[p.artifact.linked.exe.functions.size]? = some f ∧
      ∀ {σ : Type} (host : HostRun.Host σ),
        (f.effects = false → r.calls = [] ∧
          ∀ arena, ResourceProgram.process s.code (fuel - 1) host arena (s.transfers.elim MidIR.Evaluation.noCells readCell) =
            some ([], .immediate (exitStatus n))) ∧
        (f.effects = true → ∀ state, ∃ calls exit,
          ResourceProgram.process s.code (fuel - 1) host (some state) (s.transfers.elim MidIR.Evaluation.noCells readCell) =
            some (calls, exit) ∧ calls <+: r.calls ∧ exit.releases = true) := by
  obtain ⟨-, -, -, entry, -, scheduled, -⟩ := corresponds valid p
  rw [value] at entry
  have source := entry.1
  generalize s.transfers = transfers at source ⊢
  cases transfers with
  | none =>
    obtain ⟨fuel, -, -, -, performed⟩ := source
    obtain ⟨r⟩ := performed c resource
    obtain ⟨f, -, found, -, runs⟩ := (scheduled c resource).schedule
    rw [p.graph] at found runs
    refine ⟨fuel, .regular r, f, found, fun host => ⟨fun plain => ?_, fun effects => ((runs r host).2 effects).2⟩⟩
    obtain ⟨none, _, same, ran⟩ := (runs r host).1 plain
    cases same
    exact ⟨none, ran⟩
  | some xs =>
    obtain ⟨other,fuel,r,selected,closed,rfl,_⟩ := source
    cases LLVM.ExactFlow.Assembled.entry.inj (selected.symm.trans resource)
    obtain ⟨_,f,found,effects,runs⟩ := (scheduled _ selected).cells r
    rw [p.graph] at found runs
    refine ⟨fuel, .exchanged r closed, f, found, fun host => ⟨by simp [effects], fun _ => ?_⟩⟩
    simp only [Option.elim_some,read_log]
    exact (runs host).2

/-- The physical file of each package root belongs to the source layout of
this published graph and its complete LLVM bytes. -/
theorem published_root_modules {s : Subject} (v : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) (disk : p.req.input.root ≠ flatPackageId.source) :
    ∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      (∀ pkg ∈ p.req.input.packages, FiniteSourceFiles.RootCorresponds s.sources checked.packageRoots pkg) ∧
      p.artifact.exe.revision = s.revision ∧ p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨expected, layout, checked, inputs, physical, scan, roots⟩ := ResourceSource.physical_root_modules p.req disk
  cases Except.ok.inj (physical.symm.trans v.physical)
  exact ⟨expected, checked, inputs, scan, roots, p.revision, (corresponds v p).1⟩

private theorem map_at {α β : Type} {xs : Array α} {ys : Array β}
    {f : α → Option β} (mapped : xs.mapM f = some ys) (i : Nat) :
    xs[i]?.bind f = ys[i]? := by
  have list : xs.toList.mapM f = some ys.toList := by rw [← Array.toList_mapM, mapped]; rfl
  simpa using (Support.mapM_some_index list).2 i

private theorem map_size {α β : Type} {xs : Array α} {ys : Array β} {f : α → Option β}
    (mapped : xs.mapM f = some ys) : ys.size = xs.size := by
  have h : xs.toList.mapM f = some ys.toList := by rw [← Array.toList_mapM, mapped]; rfl
  simpa using (Support.mapM_some_index h).1

private theorem linked_size {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    (linked : VastitasKernel.MidIR.PackageLink.Linked req) :
    linked.exe.functions.size = linked.originals.size := by
  have aligned := linked.lowering
  simp only [VastitasKernel.MidIR.PackageLink.aligned, Bool.and_eq_true, beq_iff_eq] at aligned
  exact (StorageEntry.linked_size linked).trans aligned.1.symm

/-- The functions of a published module are the linked functions of the request
and, for a resource program, its entry. -/
theorem published_slots {s : Subject} {requireMain : Bool} (p : Publication s requireMain) :
    s.code.functions.size = p.artifact.linked.originals.size + if p.req.input.entry.isSome then 1 else 0 := by
  obtain ⟨-, -, -, functions⟩ := FlowRefinement.translate_module p.artifact.lowered
  rw [← p.graph, map_size functions, ← linked_size]
  cases p.artifact.assembled with
  | functions pure => rw [pure]; rfl
  | entry c => rw [c.selected]; exact Array.size_push _

private theorem linked_slot {json : Lean.Json} {main : Bool} {req : ResourceSource.Wire.CheckedInput json main}
    {header : TargetHeader} (a : LLVM.ExactFlow.Artifact req header) {i : Nat} (inside : i < a.linked.originals.size)
    {f : MidIR.Function .execution} (atWhole : a.exe.functions[i]? = some f) :
    a.linked.exe.functions[i]? = some f := by
  have found := Array.getElem?_eq_getElem ((linked_size a.linked).symm ▸ inside)
  exact found.trans (((ExactFlow.assembled_functions a.assembled).2 i _ found).symm.trans atWhole)

open VastitasKernel.MidIR in
/-- Each function slot in the published graph, including an uncalled method,
comes from the same checked Core owner and specialization in both SSA phases.
Only the dense module address replaces the original Core symbol. The entry of a
resource program is the one slot after these functions (`published_slots`). -/
theorem published_function {s : Subject} (v : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) (i : Nat) (body : LLVM.ExactFlow.Func)
    (emitted : s.code.functions[i]? = some body) (inside : i < p.artifact.linked.originals.size) :
    ∃ id orig key target opt exe,
      p.artifact.linked.originals[i]? = some id ∧
      (VastitasKernel.MidIR.PackageLink.core p.req).functions.toArray[id]? = some orig ∧
      orig.id = id ∧ (VastitasKernel.MidIR.PackageLink.passes p.req).executable.lowered.origins[id]? = some key ∧
      VastitasKernel.MidIR.PackageLink.ownedBy p.req orig key = true ∧ CallTarget.ofCore orig key = some target ∧
      p.artifact.linked.opt.functions[i]? = some opt ∧ opt.target = {target with symbol := i} ∧
      p.artifact.linked.exe.functions[i]? = some exe ∧ exe.target = opt.target ∧
      LLVM.ExactFlow.translateFn p.artifact.exe.env exe
        ((LLVM.ExactFlow.Table.of p.artifact.exe).for p.artifact.exe p.artifact.linked.outputs exe)
        (LLVM.ExactFlow.exportNames p.req p.artifact.exe)[exe.coreId]?.join = some body ∧
      p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
      p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨-, -, -, hf⟩ := FlowRefinement.translate_module p.artifact.lowered
  rw [← p.graph] at emitted
  obtain ⟨exe, atWhole, lowered⟩ := Option.bind_eq_some_iff.mp ((map_at hf i).trans emitted)
  have atExe := linked_slot p.artifact inside atWhole
  obtain ⟨-, sameRevision, -⟩ := ExactFlow.assembled_identity p.artifact.assembled
  obtain ⟨id, orig, key, target, opt, original, found, same, origin, valid, signature, atOpt, relocated, targetEq⟩ :=
    PackageLink.executed_origin ⟨p.artifact.linked, p.noReverse⟩ atExe
  exact ⟨id, orig, key, target, opt, exe, original, found, same, origin, valid, signature,
    atOpt, relocated, atExe, targetEq, lowered,
    sameRevision.trans p.revision, p.revision, (corresponds v p).1⟩

open VastitasKernel.MidIR in
/-- Read every direct invocation from the parsed LLVM caller. Both SSA phases
preserve the instruction order. Remapping the local addresses recovers precisely
the multiset of call occurrences in the final Core body. -/
theorem published_calls {s : Subject} (v : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) {i : Nat} {body : LLVM.ExactFlow.Func}
    (emitted : s.code.functions[i]? = some body) (inside : i < p.artifact.linked.originals.size) :
    ∃ (id : Nat) (orig : Indexed.Core.Function) (opt : Function .optimization) (exe : Function .execution) (called : List Nat),
      p.artifact.linked.originals[i]? = some id ∧
      (VastitasKernel.MidIR.PackageLink.core p.req).functions.toArray[id]? = some orig ∧
      p.artifact.linked.opt.functions[i]? = some opt ∧ p.artifact.linked.exe.functions[i]? = some exe ∧
      VastitasKernel.MidIR.PackageLink.callIds opt = VastitasKernel.MidIR.PackageLink.callIds exe ∧
      VastitasKernel.MidIR.PackageLink.callIds exe = ExactFlow.callIds body ∧
      (ExactFlow.callIds body).mapM (p.artifact.linked.originals[·]?) = some called ∧
      called.Perm orig.body.callIds ∧ p.artifact.exe.revision = s.revision ∧
      LLVM.ExactFlow.parse s.bytes = some s.code := by
  obtain ⟨_, _, _, _, opt, exe, _, _, _, _, _, _, atOpt, _, atExe, _, lowered, _, rev, _⟩ :=
    published_function v p i body emitted inside
  obtain ⟨id, orig, called, atId, found, mapped, counts⟩ :=
    VastitasKernel.MidIR.PackageLink.aligned_calls p.noReverse p.artifact.linked.lowering atOpt
  have executed := p.artifact.linked.executed
  simp only [Module.execute, bind, Option.bind_eq_some_iff] at executed
  obtain ⟨_, _, _, translated, final⟩ := executed
  rw [← Option.some.inj final] at atExe
  have step := (map_at translated i).trans atExe
  rw [atOpt] at step
  have same := ExactFlow.execute_calls step
  have llvm := ExactFlow.translate_calls lowered
  exact ⟨id, orig, opt, exe, called, atId, found, atOpt, Option.some.inj final ▸ atExe,
    same, llvm, (by rwa [← llvm, ← same]), counts, rev, (corresponds v p).2.1⟩

open VastitasKernel.MidIR Indexed.FunctionSource.Compiler in
/-- The method that a dispatched call selects is an applied instance. Its body is
the one of an ordinary method of the source, or of a contribution that the
assembly applied with its authority. -/
theorem dispatch_provenance {json main} (req : PackageLink.Request json main) (call : DispatchCall)
    (recorded : call ∈ (PackageLink.passes req).executable.lowered.dispatchCalls) :
    let authority := req.checked.pureProgram.authority
    ∃ entry ∈ authority.applied, entry.method = call.method ∧ entry.key = call.key ∧
      ∃ source, authority.headers.methods[call.method]? = some source ∧
        entry.owner = source.method.target.owner ∧ entry.scope = source.method.scope ∧
        ((∃ ordinal, source.origin = .ordinary ordinal) ∨
          ∃ application ∈ authority.headers.assembled.state.applied,
            VastitasKernel.Authority.AppliedAuthorized authority.headers.assembled.prepared
              authority.headers.assembled.state application ∧
            ∃ ordinal, source.origin = .contribution application.contribution.id ordinal) := by
  obtain ⟨_, _, _, _, definition⟩ :=
    (IndexedDispatch.dispatch_call_selected (PackageLink.passes req).executable call recorded).2.2.2
  rw [IndexedFunctions.prepared_dispatch (PackageLink.passes req).prepareFrom] at definition
  exact IndexedAuthority.definition_provenance req.checked.pureProgram definition

open VastitasKernel.MidIR Indexed.FunctionSource.Compiler in
/-- A retained dispatch callee has the method and specialization selected by
assembly in the revision of these published bytes. -/
theorem published_dispatch_method {s : Subject} (v : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) (call : DispatchCall)
    (recorded : call ∈ (VastitasKernel.MidIR.PackageLink.passes p.req).executable.lowered.dispatchCalls)
    (i : Nat) (body : LLVM.ExactFlow.Func) (emitted : s.code.functions[i]? = some body)
    (relocated : p.artifact.linked.originals[i]? = some call.emittedId) :
    ∃ family orig opt exe,
      (VastitasKernel.MidIR.PackageLink.passes p.req).compiler.input.dispatch.families[call.target.owner]? = some family ∧
      call.key ∈ family.domain ∧
      Dispatch.Selection family.nominals.hierarchy family.checked.methods call.key (some call.method) ∧
      (VastitasKernel.MidIR.PackageLink.passes p.req).compiler.input.dispatch.definitions[(call.method, call.key)]? = some call.definition ∧
      (VastitasKernel.MidIR.PackageLink.core p.req).functions.toArray[call.emittedId]? = some orig ∧
      p.artifact.linked.opt.functions[i]? = some opt ∧ p.artifact.linked.exe.functions[i]? = some exe ∧
      exe.target = opt.target ∧ exe.target.family = ⟨orig.definition⟩ ∧ exe.target.symbol = i ∧
      exe.target.key = Key.mk call.definition [] ∧ LLVM.ExactFlow.translateFn p.artifact.exe.env exe
        ((LLVM.ExactFlow.Table.of p.artifact.exe).for p.artifact.exe p.artifact.linked.outputs exe)
        (LLVM.ExactFlow.exportNames p.req p.artifact.exe)[exe.coreId]?.join = some body ∧
      p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
      p.text.toUTF8.data.toList = s.bytes := by
  let src := (VastitasKernel.MidIR.PackageLink.passes p.req).executable
  obtain ⟨fam, family, domain, chosen, definition⟩ :=
    (IndexedDispatch.dispatch_call_selected src call recorded).2.2.2
  obtain ⟨id, orig, key, target, opt, exe, atId, found, _, origin, _, signature, atOpt,
    remap, atExe, same, lowered, optRev, exeRev, bytes⟩ :=
    published_function v p i body emitted (Array.getElem?_eq_some_iff.mp relocated).1
  cases Option.some.inj (atId.symm.trans relocated)
  have keyEq := Option.some.inj (origin.symm.trans (IndexedDispatch.dispatch_call_emitted src call recorded))
  simp only [CallTarget.ofCore, bind, Option.bind_eq_some_iff] at signature
  obtain ⟨_, _, _, _, result⟩ := signature
  cases Option.some.inj result
  exact ⟨fam, orig, opt, exe, family, domain, chosen, definition, found, atOpt, atExe, same,
    by rw [same, remap], by rw [same, remap], by simpa [same, remap] using keyEq,
    lowered, optRev, exeRev, bytes⟩

open VastitasKernel.MidIR Indexed.FunctionSource.Compiler in
/-- An actual direct LLVM invocation whose remapped target belongs to a dispatch
definition has a recorded call from this Core caller. Assembly selects its printed
callee at the same revision. The witness and callee are recovered from the graph. -/
theorem published_dispatch_call {s : Subject} (v : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) {i slot : Nat} {body : LLVM.ExactFlow.Func}
    (printed : s.code.functions[i]? = some body) (inside : i < p.artifact.linked.originals.size)
    (invoked : slot ∈ ExactFlow.callIds body)
    (generic : (p.artifact.linked.originals[slot]?).any (dispatchTarget
      (dispatchDefinitions (VastitasKernel.MidIR.PackageLink.passes p.req).compiler.input)
      (VastitasKernel.MidIR.PackageLink.passes p.req).executable.lowered) = true) :
    ∃ callerId caller call family callee opt exe,
      p.artifact.linked.originals[i]? = some callerId ∧
      (VastitasKernel.MidIR.PackageLink.core p.req).functions.toArray[callerId]? = some caller ∧
      call ∈ (VastitasKernel.MidIR.PackageLink.passes p.req).executable.lowered.dispatchCalls ∧
      (VastitasKernel.MidIR.PackageLink.passes p.req).executable.lowered.origins[caller.id]? = some call.caller ∧
      p.artifact.linked.originals[slot]? = some call.emittedId ∧
      call.emittedId ∈ caller.body.callIds ∧
      (Namespace.resolve (VastitasKernel.MidIR.PackageLink.passes p.req).compiler.input.body.index
        call.scope call.path.path call.path.span).toOption = some call.target ∧
      (VastitasKernel.MidIR.PackageLink.passes p.req).compiler.input.dispatch.families[call.target.owner]? = some family ∧
      Dispatch.Selection family.nominals.hierarchy family.checked.methods call.key (some call.method) ∧
      (VastitasKernel.MidIR.PackageLink.passes p.req).compiler.input.dispatch.definitions[(call.method, call.key)]? = some call.definition ∧
      s.code.functions[slot]? = some callee ∧ p.artifact.linked.opt.functions[slot]? = some opt ∧
      p.artifact.linked.exe.functions[slot]? = some exe ∧ exe.target = opt.target ∧
      exe.target.key = Key.mk call.definition [] ∧ exe.target.symbol = slot ∧
      LLVM.ExactFlow.translateFn p.artifact.exe.env exe
        ((LLVM.ExactFlow.Table.of p.artifact.exe).for p.artifact.exe p.artifact.linked.outputs exe)
        (LLVM.ExactFlow.exportNames p.req p.artifact.exe)[exe.coreId]?.join = some callee ∧
      p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
      p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨callerId, caller, _, _, _, atCaller, found, _, _, _, _, mapped, perm, _, _⟩ :=
    published_calls v p printed inside
  obtain ⟨index, atIndex⟩ := List.getElem?_of_mem invoked
  obtain ⟨id, atId, remap⟩ := Support.mapM_some_getElem? mapped atIndex
  have called := perm.mem_iff.mp (List.mem_of_getElem? atId)
  let src := VastitasKernel.MidIR.PackageLink.passes p.req
  have valid := src.compiled.validated
  rw [show src.compiled.entries = [] from p.noReverse] at valid
  have unchanged := (IndexedReverseCore.validate_no_entries valid).trans src.executable.coreInput
  have present : caller ∈ src.executable.lowered.module.functions := by
    rw [← unchanged]
    exact List.mem_of_getElem? (by simpa using found)
  obtain ⟨call, recorded, origin, same⟩ := IndexedDispatch.core_dispatch_call_recorded src.executable
    caller present id called (by simpa [remap] using generic)
  have relocated := remap.trans (congrArg some same.symm)
  have bound : slot < s.code.functions.size := by
    rw [published_slots p]
    exact Nat.lt_add_right _ (Array.getElem?_eq_some_iff.mp remap).1
  have atCallee := Array.getElem?_eq_getElem (xs := s.code.functions) bound
  obtain ⟨family, _, opt, exe, fam, _, selection, defn, _, atOpt, atExe, target,
    _, symbol, key, translated, revOpt, revExe, bytes⟩ :=
    published_dispatch_method v p call recorded slot _ atCallee relocated
  exact ⟨callerId, caller, call, family, _, opt, exe, atCaller, found, recorded, origin,
    relocated, same ▸ called, (IndexedDispatch.dispatch_call_selected src.executable call recorded).2.2.1,
    fam, selection, defn, atCallee, atOpt, atExe, target, key, symbol, translated, revOpt, revExe, bytes⟩

end VastitasOracle.FlowCertificate
