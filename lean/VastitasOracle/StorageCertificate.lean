import VastitasOracle.StorageCertificate.Subject
import VastitasOracle.StorageProgram
import VastitasOracle.ResourceSource
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The certificate of a storage LLVM program. A certificate proves `Valid` of
a concrete subject. Together with the publication of the public emitter, the
subject's bytes, module, revision and integer are those of the checked
program. The module's steps are the checked physical schedule, its Core entry
evaluates to the integer, and every run of the module performs a prefix of the
selected calls and releases an acquired arena. The hosted runtime's execution
of each call is external. -/
namespace VastitasOracle.StorageCertificate
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open StorageModule MidIR.StorageEffects

/-- Witnesses that this particular subject came from the exact public result. -/
structure Publication (s : Subject) (requireMain : Bool) where
  main : Bool
  req : ResourceSource.Wire.CheckedInput s.wire main
  artifact : LLVM.StorageProgram.Artifact req s.header
  text : String
  parsed : StorageModule.parse text.toUTF8.data.toList = some artifact.model
  returned : Emission.check s.wire s.header requireMain = .ok (.storage artifact text parsed)
  revision : artifact.revision = s.revision
  graph : artifact.model = s.code
  value : artifact.result = s.value

/-- The closed certificate and the public checker recover the same package
identities, root and ordered dependency targets. -/
theorem published_packages {s : Subject} (v : Valid s) {requireMain : Bool} (p : Publication s requireMain) :
    CertificatePackages.ofProgram p.req.input = s.packages :=
  Except.ok.inj ((CertificatePackages.of_decoded p.req.decoded).symm.trans v.owners)

/-- Capture all fields in one execution of the real public emitter. The typed
publication equation stays available to the composition theorem. -/
def capture (wire : Lean.Json) (header : TargetHeader) (requireMain : Bool) :
    Option ((s : Subject) × Publication s requireMain) :=
  match h : Emission.check wire header requireMain with
  | .ok (.storage (main := m) (req := req) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.revision, sources, CertificatePackages.ofProgram req.input,
        header, a.model, text.toUTF8.data.toList, a.result⟩
      ⟨s, ⟨m, req, a, text, parsed, h, rfl, rfl, rfl⟩⟩
  | _ => none

/-- A valid subject with a publication has the published bytes and module.
Its steps resolve the checked physical schedule of the entry, and the selected
path is the checked call trace. Its integer is the value of the original Core
entry, and its exit status is that integer modulo 256. -/
theorem corresponds {s : Subject} (valid : Valid s) {requireMain : Bool} (p : Publication s requireMain) :
    p.text.toUTF8.data.toList = s.bytes ∧
    StorageModule.parse s.bytes = some p.artifact.model ∧
    p.artifact.revision = s.revision ∧
    s.code.header = s.header ∧
    (p.req.checked.execution p.artifact.entry p.artifact.selected).checked.statements =
      operations p.artifact.effects.opt ∧
    resolveGraph p.artifact.effects.checked.instructions = some s.code.steps ∧
    path s.code.steps.toArray = some p.artifact.effects.checked.trace ∧
    (∃ bound, ∀ fuel ≥ bound, Core.Semantics.eval p.req.checked.values.compiled.core.module fuel
      (fun _ => none) p.artifact.core.body = some (.integer s.value)) ∧
    s.code.status.toNat = (s.value % 256).toNat ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  obtain ⟨bytes, _, revision, statements, _, _, _, graph, _, _, selected, evaluates, _⟩ :=
    StorageProgram.correspondence p.artifact _ p.parsed
  have printed : p.text.toUTF8.data.toList = s.bytes :=
    bytes.trans ((congrArg StorageModule.Code.print p.graph).trans valid.printed)
  refine ⟨printed, printed ▸ p.parsed, p.revision, valid.target, statements, p.graph ▸ graph,
    p.graph ▸ selected, p.value ▸ evaluates, ?_, valid.physical, p.revision.symm.trans revision⟩
  rw [valid.status]
  exact ExitMain.statusOf_exact s.value

/-- For every response of the foreign runtime, a run of the certified module
performs a prefix of the checked call trace, and either exit from an acquired
arena releases it. -/
theorem published_cleanup {s : Subject} {requireMain : Bool} (p : Publication s requireMain)
    (nonempty : s.code.steps.isEmpty = false) {σ : Type} (state : σ) (invoke : σ → Call → σ × Bool) :
    (s.code.run (some state) invoke).1 <+: p.artifact.effects.checked.trace ∧
    (s.code.run (some state) invoke).2.releases = true := by
  rw [← p.graph] at nonempty ⊢
  exact StorageProgram.selected_cleanup p.artifact nonempty state invoke

/-- The physical file of each package root belongs to the source layout of
this published module and its complete LLVM bytes. -/
theorem published_root_modules {s : Subject} (v : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) (disk : p.req.input.root ≠ flatPackageId.source) :
    ∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      (∀ pkg ∈ p.req.input.packages, FiniteSourceFiles.RootCorresponds s.sources checked.packageRoots pkg) ∧
      p.artifact.revision = s.revision ∧ p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨expected, layout, checked, inputs, physical, scan, roots⟩ := ResourceSource.physical_root_modules p.req disk
  cases Except.ok.inj (physical.symm.trans v.physical)
  exact ⟨expected, checked, inputs, scan, roots, p.revision, (corresponds v p).1⟩

end VastitasOracle.StorageCertificate
