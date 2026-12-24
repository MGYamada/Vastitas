import VastitasOracle.LookupCertificate.Subject
import VastitasOracle.UnaryFunction
import VastitasOracle.ResourceSource
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The certificate of a library without `main` whose one function is a unary
table lookup. A certificate proves `Valid` of a concrete subject. Together with
the publication of the public emitter, the subject's bytes, module and
revision are those of the checked library. For every key of the input carrier,
the function's Core body, both MidIR phases and the parsed module return the
same output tag; any other word returns the sentinel. -/
namespace VastitasOracle.LookupCertificate
open VastitasKernel VastitasKernel.LLVM

/-- Witnesses that this particular subject came from the exact public result
of `check`. A library has no entry, so `build` rejects it before any output. -/
structure Publication (s : Subject) where
  req : ResourceSource.Wire.CheckedInput s.wire false
  owner : Namespace.FunctionId
  artifact : LLVM.UnaryFunction.Artifact req owner s.header
  text : String
  parsed : TableSwitch.parse text.toUTF8.data.toList = some artifact.image.toModule
  returned : Emission.check s.wire s.header false = .ok (.lookup artifact text parsed)
  revision : artifact.linked.exe.revision = s.revision
  module : artifact.image.toModule = s.code

/-- The closed certificate and the public checker recover the same package
identities, root and ordered dependency targets. -/
theorem published_packages {s : Subject} (v : Valid s) (p : Publication s) :
    CertificatePackages.ofProgram p.req.input = s.packages :=
  Except.ok.inj ((CertificatePackages.of_decoded p.req.decoded).symm.trans v.owners)

/-- Capture all fields in one execution of the real public emitter. The typed
publication equation stays available to the composition theorem. -/
def capture (wire : Lean.Json) (header : TargetHeader) : Option ((s : Subject) × Publication s) :=
  match h : Emission.check wire header false with
  | .ok (.lookup (req := req) (owner := o) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.linked.exe.revision, sources, CertificatePackages.ofProgram req.input,
        header, a.image.toModule, text.toUTF8.data.toList⟩
      ⟨s, ⟨req, o, a, text, parsed, h, rfl, rfl⟩⟩
  | _ => none

/-- A valid subject with a publication has the published bytes and module.
For every key of the input carrier, the function's Core body, both MidIR
phases and the parsed module return the same output tag, and any word outside
the carrier returns the sentinel. -/
theorem corresponds {s : Subject} (valid : Valid s) (p : Publication s) :
    p.text.toUTF8.data.toList = s.bytes ∧
    TableSwitch.parse s.bytes = some s.code ∧
    p.artifact.linked.exe.revision = s.revision ∧
    (∀ (word : UInt32) (key : String), p.artifact.image.domain[word.toNat]? = some key → ∀ fuel,
      ∃ (tag : TableSwitch.Tag) (name : String),
        p.artifact.image.range[tag.val]? = some name ∧
        TableSwitch.evaluate s.code word = tag.val.toUInt32 ∧
        Indexed.Core.Semantics.eval (VastitasKernel.LLVM.UnaryFunction.checkedCore p.req) (fuel + 3)
          (Indexed.Core.Semantics.bindValue (fun _ => none) p.artifact.view.param
            (.finiteTag (.carrier p.artifact.view.lookup.input) key))
          p.artifact.source.body = some (.finiteTag (.carrier p.artifact.view.lookup.output) name) ∧
        VastitasOracle.MidIR.run p.artifact.linked.opt.env p.artifact.optFn
          [.finiteTag (.carrier p.artifact.view.lookup.input) key] =
          some (.finiteTag (.carrier p.artifact.view.lookup.output) name) ∧
        VastitasOracle.MidIR.run p.artifact.linked.exe.env p.artifact.exeFn
          [.finiteTag (.carrier p.artifact.view.lookup.input) key] =
          some (.finiteTag (.carrier p.artifact.view.lookup.output) name)) ∧
    (∀ word : UInt32, p.artifact.image.domain[word.toNat]? = none →
      TableSwitch.evaluate s.code word = 0xFFFFFFFF) ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  have printed : p.text.toUTF8.data.toList = s.bytes :=
    ((TableSwitch.parse_iff _ _).mp p.parsed).trans
      ((congrArg TableSwitch.print p.module).trans valid.printed)
  refine ⟨printed, printed ▸ p.module ▸ p.parsed, p.revision, fun word key atIndex fuel => ?_,
    fun word miss => ?_, valid.physical, p.revision.symm.trans p.artifact.linked.executedRevision⟩
  · exact p.module ▸ (VastitasOracle.UnaryFunction.correspondence p.artifact _ p.parsed word key atIndex fuel).2
  · exact p.module ▸ (VastitasOracle.UnaryFunction.foreign_miss p.artifact _ p.parsed word miss).2

end VastitasOracle.LookupCertificate
