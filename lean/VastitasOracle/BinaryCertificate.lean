import VastitasOracle.BinaryCertificate.Subject
import VastitasOracle.BinaryFunction
import VastitasOracle.ResourceSource
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! The certificate of a library without `main` whose one function is a binary
table lookup. A certificate proves `Valid` of a concrete subject. Together with
the publication of the public emitter, the subject's bytes, module and
revision are those of the checked library. For every pair of named ordinals,
the returned Core function, both MidIR phases and the parsed module select the
same result; a word outside either axis returns the sentinel. -/
namespace VastitasOracle.BinaryCertificate
open VastitasKernel VastitasKernel.LLVM

/-- Witnesses that this particular subject came from the exact public result
of `check`. A library has no entry, so `build` rejects it before any output. -/
structure Publication (s : Subject) where
  req : ResourceSource.Wire.CheckedInput s.wire false
  owner : Namespace.FunctionId
  artifact : LLVM.BinaryFunction.Artifact req owner s.header
  text : String
  parsed : BinaryTable.parse text.toUTF8.data.toList = some artifact.image.code
  returned : Emission.check s.wire s.header false = .ok (.binary artifact text parsed)
  revision : artifact.linked.exe.revision = s.revision
  module : artifact.image.code = s.code

/-- The closed certificate and the public checker recover the same package
identities, root and ordered dependency targets. -/
theorem published_packages {s : Subject} (v : Valid s) (p : Publication s) :
    CertificatePackages.ofProgram p.req.input = s.packages :=
  Except.ok.inj ((CertificatePackages.of_decoded p.req.decoded).symm.trans v.owners)

/-- Capture all fields in one execution of the real public emitter. The typed
publication equation stays available to the composition theorem. -/
def capture (wire : Lean.Json) (header : TargetHeader) : Option ((s : Subject) × Publication s) :=
  match h : Emission.check wire header false with
  | .ok (.binary (req := req) (owner := o) a text parsed) =>
    (PhysicalSources.layout wire).toOption.map fun sources =>
      let s : Subject := ⟨wire, a.linked.exe.revision, sources, CertificatePackages.ofProgram req.input,
        header, a.image.code, text.toUTF8.data.toList⟩
      ⟨s, ⟨req, o, a, text, parsed, h, rfl, rfl⟩⟩
  | _ => none

/-- A valid subject with a publication has the published bytes and module.
For every pair of named ordinals, the returned Core function, both MidIR
phases and the parsed module select the same result, and a word outside either
axis returns the sentinel. -/
theorem corresponds {s : Subject} (valid : Valid s) (p : Publication s) :
    p.text.toUTF8.data.toList = s.bytes ∧
    BinaryTable.parse s.bytes = some s.code ∧
    p.artifact.linked.exe.revision = s.revision ∧
    (∀ (row col : UInt32) (x y : String), p.artifact.image.rows[row.toNat]? = some x →
      p.artifact.image.cols[col.toNat]? = some y → ∀ fuel,
      ∃ tag ∈ p.artifact.plan.range, p.artifact.plan.atKey [x,y] = some tag ∧
        BinaryTable.evaluate s.code (VastitasOracle.BinaryFunction.foreignArgs p.artifact.site row col).1
          (VastitasOracle.BinaryFunction.foreignArgs p.artifact.site row col).2 =
          ((p.artifact.plan.range.idxOf? tag).map Nat.toUInt32).getD 0xFFFFFFFF ∧
        ((Indexed.Core.Semantics.bindArguments p.artifact.source.parameters
            (p.artifact.site.order (.finiteTag p.artifact.site.after x) (.finiteTag p.artifact.site.before y))).bind
          fun values => Indexed.Core.Semantics.eval (VastitasKernel.LLVM.UnaryFunction.checkedCore p.req)
            (fuel + 4) values p.artifact.source.body) =
          some (.finiteTag p.artifact.site.output tag) ∧
        VastitasOracle.MidIR.run p.artifact.linked.opt.env p.artifact.optFn
          (p.artifact.site.order (.finiteTag p.artifact.site.after x) (.finiteTag p.artifact.site.before y)) =
          some (.finiteTag p.artifact.site.output tag) ∧
        VastitasOracle.MidIR.run p.artifact.linked.exe.env p.artifact.exeFn
          (p.artifact.site.order (.finiteTag p.artifact.site.after x) (.finiteTag p.artifact.site.before y)) =
          some (.finiteTag p.artifact.site.output tag)) ∧
    (∀ row col : UInt32, p.artifact.image.rows[row.toNat]? = none ∨ p.artifact.image.cols[col.toNat]? = none →
      BinaryTable.evaluate s.code (VastitasOracle.BinaryFunction.foreignArgs p.artifact.site row col).1
        (VastitasOracle.BinaryFunction.foreignArgs p.artifact.site row col).2 = 0xFFFFFFFF) ∧
    PhysicalSources.layout s.wire = .ok s.sources ∧
    s.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput s.wire) p.req.checked := by
  have printed : p.text.toUTF8.data.toList = s.bytes :=
    ((BinaryTable.parse_iff _ _).mp p.parsed).trans
      ((congrArg BinaryTable.print p.module).trans valid.printed)
  refine ⟨printed, printed ▸ p.module ▸ p.parsed, p.revision, fun row col x y hx hy fuel => ?_,
    fun row col outside => ?_, valid.physical, p.revision.symm.trans p.artifact.linked.executedRevision⟩
  · exact p.module ▸
      (VastitasOracle.BinaryFunction.correspondence p.artifact _ p.parsed row col x y hx hy fuel).2
  · exact p.module ▸ VastitasOracle.BinaryFunction.foreign_miss p.artifact.image row col outside

end VastitasOracle.BinaryCertificate
