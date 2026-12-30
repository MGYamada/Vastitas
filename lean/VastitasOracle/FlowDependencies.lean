import VastitasOracle.FlowCertificate
import VastitasKernel.TypeChecker

set_option autoImplicit false

/-! The public wire of an indexed entry can include token-bearing
dependencies. The certificate binds their original bytes. Capture checks
all those bodies again, then emits from the exact module headers that this
same check returned. A token-bearing entry cannot supply this witness. -/
namespace VastitasOracle.FlowCertificate
open VastitasKernel VastitasKernel.LLVM

structure DependencyCapture (original : Lean.Json) (target : TargetHeader) (main : Bool) where
  source : ResourceSource.Wire.DependencySource original
  layout : PhysicalSources.Layout
  physical : PhysicalSources.layout source.wire = .ok layout
  stage : CaptureAt source.checked.source.projection target main

namespace DependencyCapture

variable {j : Lean.Json} {header : TargetHeader} {main : Bool}

/-- The public revision retains even the redundant token table. -/
def revision (d : DependencyCapture j header main) : Lean.Json :=
  ResourceSource.FunctionRevision.artifact j d.stage.result.req.checked

/-- The source certificate uses every original file. Its revision differs
from the public revision only in the absence of the replayed token table. -/
def subject (d : DependencyCapture j header main) : Subject :=
  { d.stage.subject with
    wire := d.source.wire
    revision := ResourceSource.FunctionRevision.artifact d.source.wire d.stage.result.req.checked
    sources := d.layout }

/-- Link the stage proven on the original texts to the emitter that ran
after dependency checking. In particular the projected layout cannot be
substituted for the original physical inputs in the certificate. -/
theorem corresponds (d : DependencyCapture j header main) (valid : Valid d.subject) :
    ResourceSource.Wire.without j "effects" = .ok d.subject.wire ∧
    ResourceSource.Wire.program d.subject.wire = .ok d.source.raw ∧
    PhysicalSources.layout d.subject.wire = .ok d.subject.sources ∧
    d.stage.subject.wire = d.source.checked.source.projection ∧
    d.subject.packages = CertificatePackages.ofProgram d.stage.result.req.input ∧
    d.subject.header = header ∧
    d.stage.result.text.toUTF8.data.toList = d.subject.bytes ∧
    ExactFlow.parse d.subject.bytes = some d.subject.code ∧
    Entry d.stage.result d.subject.value ∧
    Composition.Published d.stage.result.artifact d.subject.bytes ∧
    (∀ c, d.stage.result.artifact.assembled = .entry c →
      Composition.Scheduled d.stage.result.artifact c d.subject.bytes) := by
  have h := corresponds_at (s := d.stage.subject) valid.evaluated valid.printed
    d.stage.physical d.stage.result
  obtain ⟨bytes, parsed, _, entry, published, scheduled, _⟩ := h
  exact ⟨d.source.original, d.source.decoded, valid.physical, d.stage.input, d.stage.owners,
    d.stage.target, bytes, parsed, entry, published, scheduled⟩

def capture (original : Lean.Json) (target : TargetHeader) (main : Bool) :
    Option (DependencyCapture original target main) := do
  let checked ← (ResourceSource.Wire.typeCheck original .proof).toOption
  let source ← (ResourceSource.Wire.dependencySource checked).toOption
  match h : PhysicalSources.layout source.wire with
  | .error _ => none
  | .ok files =>
    let stage ← captureOutput (Emission.emit source.checked.request target main)
      (Emission.emit_eq_check source.checked.admitted source.entryRule target main).symm
    return ⟨source, files, h, stage⟩

end DependencyCapture
end VastitasOracle.FlowCertificate
