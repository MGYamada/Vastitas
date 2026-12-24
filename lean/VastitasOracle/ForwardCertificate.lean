import VastitasOracle.ForwardCertificate.Subject
import VastitasOracle.CallFunction
import VastitasOracle.ResourceSource
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The certificate of a library without `main` whose caller forwards its
argument to a unary table lookup through one static call. A certificate proves
`Valid` of a concrete subject. Together with the publication of the public
emitter, the subject's bytes, module and revision are those of the checked
library. For every key of the input carrier, the caller's Core body, both
MidIR phases and the parsed module return the same output tag; any other word
returns the sentinel. -/
namespace VastitasOracle.ForwardCertificate
open VastitasKernel VastitasKernel.LLVM

/-- Witnesses that this particular subject came from the exact public result
of `check`. A library has no entry, so `build` rejects it before any output. -/
structure Publication (s : Subject) where
  req : ResourceSource.Wire.CheckedInput s.wire false
  leaf : Namespace.FunctionId
  caller : Namespace.FunctionId
  artifact : LLVM.CallFunction.Artifact req leaf caller s.header
  text : String
  parsed : ForwardCall.parse text.toUTF8.data.toList = some ⟨artifact.image.toModule⟩
  returned : Emission.check s.wire s.header false = .ok (.forwarding artifact text parsed)
  revision : artifact.linked.exe.revision = s.revision
  module : (⟨artifact.image.toModule⟩ : ForwardCall.Module) = s.code

/-- The closed certificate and the public checker recover the same package
identities, root and ordered dependency targets. -/
theorem published_packages {s : Subject} (v : Valid s) (p : Publication s) :
    CertificatePackages.ofProgram p.req.input = s.packages :=
  Except.ok.inj ((CertificatePackages.of_decoded p.req.decoded).symm.trans v.owners)

/-- Capture all fields in one execution of the real public emitter. The typed
publication equation stays available to the composition theorem. -/
def capture (wire : Lean.Json) (header : TargetHeader) : Option ((s : Subject) × Publication s) :=
  match h : Emission.check wire header false with
  | .ok (.forwarding (req := req) (leaf := l) (caller := c) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.linked.exe.revision, sources, CertificatePackages.ofProgram req.input,
        header, ⟨a.image.toModule⟩, text.toUTF8.data.toList⟩
      ⟨s, ⟨req, l, c, a, text, parsed, h, rfl, rfl⟩⟩
  | _ => none

/-- A valid subject with a publication has the published bytes and module.
For every key of the input carrier, the caller's Core body, both MidIR phases
and the forwarding symbol of the parsed module return the same output tag,
and any word outside the carrier returns the sentinel. -/
theorem corresponds {s : Subject} (valid : Valid s) (p : Publication s) :
    p.text.toUTF8.data.toList = s.bytes ∧
    ForwardCall.parse s.bytes = some s.code ∧
    p.artifact.linked.exe.revision = s.revision ∧
    (∀ (word : UInt32) (key : String), p.artifact.image.domain[word.toNat]? = some key → ∀ fuel,
      ∃ (tag : TableSwitch.Tag) (name : String),
        p.artifact.image.range[tag.val]? = some name ∧
        ForwardCall.evaluate s.code .forward word = tag.val.toUInt32 ∧
        Indexed.Core.Semantics.eval (VastitasKernel.LLVM.UnaryFunction.checkedCore p.req) (fuel + 6)
          (Indexed.Core.Semantics.bindValue (fun _ => none) p.artifact.forward.param
            (.finiteTag (.carrier p.artifact.leaf.lookup.input) key))
          p.artifact.caller.body = some (.finiteTag (.carrier p.artifact.leaf.lookup.output) name) ∧
        VastitasOracle.MidIR.invoke p.artifact.linked.opt 2 p.artifact.optStage.forward.target
          [.finiteTag (.carrier p.artifact.leaf.lookup.input) key] =
          some (.finiteTag (.carrier p.artifact.leaf.lookup.output) name) ∧
        VastitasOracle.MidIR.invoke p.artifact.linked.exe 2 p.artifact.exeStage.forward.target
          [.finiteTag (.carrier p.artifact.leaf.lookup.input) key] =
          some (.finiteTag (.carrier p.artifact.leaf.lookup.output) name)) ∧
    (∀ word : UInt32, p.artifact.image.domain[word.toNat]? = none →
      ForwardCall.evaluate s.code .forward word = 0xFFFFFFFF) ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  have printed : p.text.toUTF8.data.toList = s.bytes :=
    ((ForwardCall.parse_iff _ _).mp p.parsed).trans
      ((congrArg ForwardCall.print p.module).trans valid.printed)
  refine ⟨printed, printed ▸ p.module ▸ p.parsed, p.revision, fun word key atIndex fuel => ?_,
    fun word miss => ?_, valid.physical, p.revision.symm.trans p.artifact.linked.executedRevision⟩
  · exact p.module ▸ (VastitasOracle.CallFunction.correspondence p.artifact _ p.parsed word key atIndex fuel).2
  · exact p.module ▸ VastitasOracle.CallFunction.foreign_miss p.artifact word miss

end VastitasOracle.ForwardCertificate
