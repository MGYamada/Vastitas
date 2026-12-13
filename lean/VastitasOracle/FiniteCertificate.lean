import VastitasOracle.FiniteCertificate.Subject
import VastitasOracle.FiniteProgram
import VastitasOracle.ResourceSource
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The certificate of a finite LLVM program. A certificate proves `Valid` of
a concrete subject. Together with the publication of the public emitter, the
subject's bytes, module, revision and integer are those of the checked
program, and its Core entry and both MidIR phases evaluate to that integer. -/
namespace VastitasOracle.FiniteCertificate
open VastitasKernel VastitasKernel.LLVM

/-- Witnesses that this particular subject came from the exact public result. -/
structure Publication (s : Subject) (requireMain : Bool) where
  main : Bool
  req : ResourceSource.Wire.CheckedInput s.wire main
  artifact : LLVM.FiniteProgram.Artifact req s.header
  text : String
  parsed : FiniteModule.parse text.toUTF8.data.toList = some artifact.model
  returned : Emission.check s.wire s.header requireMain = .ok (.finite artifact text parsed)
  revision : artifact.linked.exe.revision = s.revision
  graph : artifact.model.code = s.code
  value : artifact.observed.value = s.value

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
  | .ok (.finite (main := m) (req := req) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.linked.exe.revision, sources, CertificatePackages.ofProgram req.input,
        header, a.model.code, text.toUTF8.data.toList, a.observed.value⟩
      ⟨s, ⟨m, req, a, text, parsed, h, rfl, rfl, rfl⟩⟩
  | _ => none

/-- A valid subject with a publication has the published bytes and module.
Its integer is the value of the original Core entry and of both MidIR
phases, and its exit status is that of the parsed module. -/
theorem corresponds {s : Subject} (valid : Valid s) {requireMain : Bool} (p : Publication s requireMain) :
    p.text.toUTF8.data.toList = s.bytes ∧
    FiniteModule.parse s.bytes = some p.artifact.model ∧
    p.artifact.linked.exe.revision = s.revision ∧
    (∀ n ≥ p.artifact.observed.fuel,
      FiniteCost.coreEntry (VastitasKernel.MidIR.PackageLink.core p.req) n = some (.integer s.value)) ∧
    PackageLink.entry p.artifact.linked.opt p.artifact.observed.fuel = some (.integer s.value) ∧
    PackageLink.entry p.artifact.linked.exe p.artifact.observed.fuel = some (.integer s.value) ∧
    FiniteModule.lower p.artifact.linked.exe s.header = some p.artifact.model ∧
    s.code.entryStatus = some (ExitMain.statusOf s.value).toUInt32 ∧
    (ExitMain.statusOf s.value).toNat = (s.value % 256).toNat ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  obtain ⟨bytes, _, revision, core, opt, exe, lowered, _⟩ :=
    FiniteProgram.correspondence p.artifact _ p.parsed
  have printed : p.text.toUTF8.data.toList = s.bytes :=
    bytes.trans ((congrArg FiniteModule.Code.print p.graph).trans valid.printed)
  refine ⟨printed, printed ▸ p.parsed, p.revision, ?_, ?_, ?_, lowered, valid.evaluated,
    ExitMain.statusOf_exact s.value, valid.physical, p.revision.symm.trans revision⟩
  · exact p.value ▸ core
  · exact p.value ▸ opt
  · exact p.value ▸ exe

/-- The physical file of each package root belongs to the source layout of
this published module and its complete LLVM bytes. -/
theorem published_root_modules {s : Subject} (v : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) (disk : p.req.input.root ≠ flatPackageId.source) :
    ∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      (∀ pkg ∈ p.req.input.packages, FiniteSourceFiles.RootCorresponds s.sources checked.packageRoots pkg) ∧
      p.artifact.linked.exe.revision = s.revision ∧ p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨expected, layout, checked, inputs, physical, scan, roots⟩ := ResourceSource.physical_root_modules p.req disk
  cases Except.ok.inj (physical.symm.trans v.physical)
  exact ⟨expected, checked, inputs, scan, roots, p.revision, (corresponds v p).1⟩

end VastitasOracle.FiniteCertificate
