import VastitasOracle.LibraryCertificate.Subject
import VastitasOracle.ExactLibrary
import VastitasOracle.ResourceSource
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The certificate of a library of one boxed exact function and no `main`.
A certificate proves `Valid` of a concrete subject. Together with the
publication of the public emitter, the subject's bytes, module and revision
are those of the checked library, and for every argument list both MidIR
phases return what the parsed module returns under exact foreign calls. -/
namespace VastitasOracle.LibraryCertificate
open VastitasKernel VastitasKernel.LLVM

/-- Witnesses that this particular subject came from the exact public result
of `check`. A library has no entry, so `build` rejects it before any output. -/
structure Publication (s : Subject) where
  req : ResourceSource.Wire.CheckedInput s.wire false
  artifact : LLVM.ExactFunction.Artifact req s.header
  text : String
  parsed : VastitasKernel.LLVM.ExactLibrary.parse text.toUTF8.data.toList = some artifact.model
  returned : Emission.check s.wire s.header false = .ok (.exactLibrary artifact text parsed)
  revision : artifact.linked.exe.revision = s.revision
  module : artifact.model = s.code

/-- The closed certificate and the public checker recover the same package
identities, root and ordered dependency targets. -/
theorem published_packages {s : Subject} (v : Valid s) (p : Publication s) :
    CertificatePackages.ofProgram p.req.input = s.packages :=
  Except.ok.inj ((CertificatePackages.of_decoded p.req.decoded).symm.trans v.owners)

/-- Capture all fields in one execution of the real public emitter. The typed
publication equation stays available to the composition theorem. -/
def capture (wire : Lean.Json) (header : TargetHeader) : Option ((s : Subject) × Publication s) :=
  match h : Emission.check wire header false with
  | .ok (.exactLibrary (req := req) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.linked.exe.revision, sources, CertificatePackages.ofProgram req.input,
        header, a.model, text.toUTF8.data.toList⟩
      ⟨s, ⟨req, a, text, parsed, h, rfl, rfl⟩⟩
  | _ => none

/-- A valid subject with a publication has the published bytes and module.
The module passes the library checker, and for every argument list both MidIR
phases of the checked function return what the parsed module returns under a
runtime with exact foreign calls. -/
theorem corresponds {s : Subject} (valid : Valid s) (p : Publication s) :
    p.text.toUTF8.data.toList = s.bytes ∧
    VastitasKernel.LLVM.ExactLibrary.parse s.bytes = some s.code ∧
    p.artifact.linked.exe.revision = s.revision ∧
    s.code.valid = true ∧
    (∀ (rt : VastitasOracle.ExactLibrary.Runtime), rt.Exact → ∀ args,
      VastitasOracle.MidIR.run p.artifact.linked.opt.env p.artifact.optFn args =
        VastitasOracle.ExactLibrary.run rt s.code args ∧
      VastitasOracle.MidIR.run p.artifact.linked.exe.env p.artifact.exeFn args =
        VastitasOracle.ExactLibrary.run rt s.code args) ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  have sound := VastitasKernel.LLVM.ExactLibrary.parse_sound p.parsed
  have printed : p.text.toUTF8.data.toList = s.bytes :=
    sound.2.trans ((congrArg VastitasKernel.LLVM.ExactLibrary.Code.print p.module).trans valid.printed)
  refine ⟨printed, printed ▸ p.module ▸ p.parsed, p.revision, p.module ▸ sound.1, fun rt law args => ?_,
    valid.physical, p.revision.symm.trans p.artifact.linked.executedRevision⟩
  have h := VastitasOracle.ExactLibrary.bytes_correspondence p.artifact _ p.parsed rt law args
  exact p.module ▸ ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

end VastitasOracle.LibraryCertificate
