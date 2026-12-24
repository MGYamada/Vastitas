import VastitasOracle.EntryCertificate.Subject
import VastitasOracle.ExitFunction
import VastitasOracle.ResourceSource
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The certificate of an entry whose LLVM module returns one constant exit
status: a literal entry or a folded exact expression. A certificate proves
`Valid` of a concrete subject. Together with the publication of the public
emitter, the subject's bytes, module, revision and integer are those of the
checked program, and its Core entry and both MidIR phases evaluate to that
integer. -/
namespace VastitasOracle.EntryCertificate
open VastitasKernel VastitasKernel.LLVM

/-- Witnesses that this particular subject came from the exact public result,
for either form of entry that prints an exit-status module. -/
inductive Publication (s : Subject) (requireMain : Bool) : Type where
  | literal {main : Bool} (req : ResourceSource.Wire.CheckedInput s.wire main)
      (artifact : LLVM.ExitFunction.Artifact req s.header) (text : String)
      (parsed : ExitMain.parse text.toUTF8.data.toList = some artifact.toModule)
      (returned : Emission.check s.wire s.header requireMain = .ok (.executable artifact text parsed))
      (revision : artifact.linked.exe.revision = s.revision)
      (module : artifact.toModule = s.code)
      (value : artifact.literal.value = s.value)
  | folded {main : Bool} (req : ResourceSource.Wire.CheckedInput s.wire main)
      (artifact : LLVM.ExitFunction.FoldArtifact req s.header) (text : String)
      (parsed : ExitMain.parse text.toUTF8.data.toList = some artifact.toModule)
      (returned : Emission.check s.wire s.header requireMain = .ok (.folded artifact text parsed))
      (revision : artifact.linked.exe.revision = s.revision)
      (module : artifact.toModule = s.code)
      (value : artifact.literal.value = s.value)

namespace Publication
variable {s : Subject} {requireMain : Bool}

def main : Publication s requireMain → Bool
  | .literal (main := m) .. | .folded (main := m) .. => m

def req : (p : Publication s requireMain) → ResourceSource.Wire.CheckedInput s.wire p.main
  | .literal req .. | .folded req .. => req

def text : Publication s requireMain → String
  | .literal _ _ text .. | .folded _ _ text .. => text

def opt : Publication s requireMain → VastitasKernel.MidIR.Module .optimization
  | .literal _ a .. => a.linked.opt
  | .folded _ a .. => a.linked.opt

def exe : Publication s requireMain → VastitasKernel.MidIR.Module .execution
  | .literal _ a .. => a.linked.exe
  | .folded _ a .. => a.linked.exe

end Publication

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
  | .ok (.executable (req := req) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.linked.exe.revision, sources, CertificatePackages.ofProgram req.input,
        header, a.toModule, text.toUTF8.data.toList, a.literal.value⟩
      ⟨s, .literal req a text parsed h rfl rfl rfl⟩
  | .ok (.folded (req := req) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.linked.exe.revision, sources, CertificatePackages.ofProgram req.input,
        header, a.toModule, text.toUTF8.data.toList, a.literal.value⟩
      ⟨s, .folded req a text parsed h rfl rfl rfl⟩
  | _ => none

/-- The exit status of a valid subject is its value modulo 256. -/
theorem status {s : Subject} (valid : Valid s) :
    (ExitMain.evaluate s.code).toNat = (s.value % 256).toNat := by
  simpa [ExitMain.evaluate, valid.evaluated] using ExitMain.statusOf_exact s.value

/-- A valid subject with a publication has the published bytes and module.
Its integer is the value of the original Core entry and of both MidIR
phases, and its exit status is that of the parsed module. -/
theorem corresponds {s : Subject} (valid : Valid s) {requireMain : Bool} (p : Publication s requireMain) :
    p.text.toUTF8.data.toList = s.bytes ∧
    ExitMain.parse s.bytes = some s.code ∧
    p.exe.revision = s.revision ∧
    (∃ bound, ∀ fuel ≥ bound,
      ExitFunction.coreEntry (LLVM.ExitFunction.core p.req) fuel = some (.integer s.value)) ∧
    ExitFunction.midEntry p.opt = some (.integer s.value) ∧
    ExitFunction.midEntry p.exe = some (.integer s.value) ∧
    (ExitMain.evaluate s.code).toNat = (s.value % 256).toNat ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  cases p with
  | literal req a text parsed _ revision module value =>
    obtain ⟨bytes, _, opt, exe, _⟩ := ExitFunction.correspondence a _ parsed 0
    have printed : text.toUTF8.data.toList = s.bytes :=
      bytes.trans ((congrArg ExitMain.print module).trans valid.printed)
    refine ⟨printed, printed ▸ module ▸ parsed, revision, ⟨3, fun fuel enough => ?_⟩,
      value ▸ opt, value ▸ exe, status valid, valid.physical, revision.symm.trans a.linked.executedRevision⟩
    have core := (ExitFunction.correspondence a _ parsed (fuel - 3)).2.1
    rw [Nat.sub_add_cancel enough] at core
    exact value ▸ core
  | folded req a text parsed _ revision module value =>
    obtain ⟨bytes, core, opt, exe, _, _, _, artifact⟩ := ExitFunction.fold_correspondence a _ parsed
    have printed : text.toUTF8.data.toList = s.bytes :=
      bytes.trans ((congrArg ExitMain.print module).trans valid.printed)
    refine ⟨printed, printed ▸ module ▸ parsed, revision, value ▸ core, value ▸ opt, value ▸ exe,
      status valid, valid.physical, revision.symm.trans artifact⟩

end VastitasOracle.EntryCertificate
