import VastitasOracle.DispatchCertificate.Subject
import VastitasOracle.DispatchFunction
import VastitasOracle.ResourceSource
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The certificate of an entry that calls one statically selected Bool
method and branches on its result. A certificate proves `Valid` of a concrete
subject. Together with the publication of the public emitter, the subject's
bytes, module, revision and integer are those of the checked program, its
Core entry and both MidIR phases evaluate to that integer, and the selected
method is the winner of its family. -/
namespace VastitasOracle.DispatchCertificate
open VastitasKernel VastitasKernel.LLVM

/-- Witnesses that this particular subject came from the exact public result. -/
structure Publication (s : Subject) (requireMain : Bool) where
  main : Bool
  req : ResourceSource.Wire.CheckedInput s.wire main
  artifact : LLVM.DispatchFunction.Artifact req
  text : String
  parsed : DispatchBool.parse text.toUTF8.data.toList = some (artifact.toModule s.header)
  returned : Emission.check s.wire s.header requireMain = .ok (.dispatch artifact text parsed)
  revision : artifact.linked.exe.revision = s.revision
  module : artifact.toModule s.header = s.code
  value : DispatchFunction.value artifact.selection = s.value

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
  | .ok (.dispatch (main := m) (req := req) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.linked.exe.revision, sources, CertificatePackages.ofProgram req.input,
        header, a.toModule header, text.toUTF8.data.toList, DispatchFunction.value a.selection⟩
      ⟨s, ⟨m, req, a, text, parsed, h, rfl, rfl, rfl⟩⟩
  | _ => none

/-- The exit status of a valid subject is its value modulo 256. -/
theorem status {s : Subject} (valid : Valid s) :
    (DispatchBool.evaluate s.code).toNat = (s.value % 256).toNat := by
  simpa [valid.evaluated] using ExitMain.statusOf_exact s.value

/-- A valid subject with a publication has the published bytes and module.
Its integer is the value of the original Core entry and of the caller in both
MidIR phases, and its exit status is that of the parsed module. The call
selects the winning method of its family. -/
theorem corresponds {s : Subject} (valid : Valid s) {requireMain : Bool} (p : Publication s requireMain) :
    p.text.toUTF8.data.toList = s.bytes ∧
    DispatchBool.parse s.bytes = some s.code ∧
    p.artifact.linked.exe.revision = s.revision ∧
    (∀ fuel, ExitFunction.coreEntry (LLVM.ExitFunction.core p.req) (fuel + 8) = some (.integer s.value)) ∧
    VastitasOracle.MidIR.invoke p.artifact.linked.opt 2 p.artifact.optStage.caller.target [] =
      some (.integer s.value) ∧
    VastitasOracle.MidIR.invoke p.artifact.linked.exe 2 p.artifact.exeStage.caller.target [] =
      some (.integer s.value) ∧
    (DispatchBool.evaluate s.code).toNat = (s.value % 256).toNat ∧
    p.artifact.selection.family.checked.winner p.artifact.selection.call.key =
      some p.artifact.selection.call.method ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  obtain ⟨bytes, _, opt, exe, _, winner, _, artifact⟩ := DispatchFunction.correspondence p.artifact _ _ p.parsed 0
  have printed : p.text.toUTF8.data.toList = s.bytes :=
    bytes.trans ((congrArg DispatchBool.print p.module).trans valid.printed)
  refine ⟨printed, printed ▸ p.module ▸ p.parsed, p.revision, fun fuel => ?_, p.value ▸ opt,
    p.value ▸ exe, status valid, winner, valid.physical, p.revision.symm.trans artifact⟩
  exact p.value ▸ (DispatchFunction.correspondence p.artifact _ _ p.parsed fuel).2.1

end VastitasOracle.DispatchCertificate
