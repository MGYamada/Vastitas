import VastitasOracle.ExitFunction
import VastitasKernel.LLVM.Emission

set_option autoImplicit false

/-! Per-input certificate target for the public executable preview. The
frontend supplies a wire value and a proposed artifact. These are data,
including the exact nominal identities and every byte of the proposed file. -/
namespace VastitasQualification.OfficialExit
open Lean VastitasKernel VastitasKernel.LLVM

/-- Inspect the returned source decoder's real function declarations. This
auxiliary stage checks only the literal spelling and its nominal owner. -/
def decodedLiteral (wire : Json) : Option (Namespace.Owner × Int) := do
  let p ← (ResourceSource.Wire.program wire).toOption
  let [(owner, f)] := p.packages.flatMap (fun pkg => pkg.modules.flatMap fun m =>
    m.pureModule.functions.map fun f => (Namespace.Owner.mk ⟨pkg.id, m.pureModule.module.path⟩ f.name, f))
    | none
  guard (owner.scope.package.source == p.root && owner.scope.path.isEmpty && owner.name == "main" &&
    f.params.isEmpty && f.finiteBinders.isEmpty)
  let .data (.pure .int) := f.result | none
  let .mk [] expr _ := f.body | none
  let (negate, digits, span) ← match expr with
    | .integer digits span => some (false, digits, span)
    | .unary "-" (.integer digits span) _ => some (true, digits, span)
    | _ => none
  let (.integer v, _) ← ((Indexed.Source.Bodies.integerLiteral digits span (some (.pure .int))).run {}).toOption
    | none
  return (owner, if negate then -v else v)

structure Current (wire : Json) (target : TargetHeader) (bytes : List UInt8) where
  mode : Bool
  request : ResourceSource.Wire.CheckedInput wire mode
  artifact : ExitFunction.Artifact request target
  text : String
  parsed : ExitMain.parse text.toUTF8.data.toList = some artifact.toModule
  returned : Emission.check wire target true = .ok (.executable artifact text parsed)
  complete : text.toUTF8.data.toList = bytes

def witness (wire : Json) (target : TargetHeader) (bytes : List UInt8) :
    Option (Current wire target bytes) :=
  match returned : Emission.check wire target true with
  | .ok (.executable (main := mode) (req := request) artifact text parsed) =>
    if same : text.toUTF8.data.toList = bytes then
      some ⟨mode, request, artifact, text, parsed, returned, same⟩
    else none
  | _ => none

/-- This statement names the exact successful public operation as well as its
returned Core, both module observations, artifact revision and saved bytes. -/
def Observes (wire : Json) (target : TargetHeader) (bytes : List UInt8) (v : Int) : Prop :=
  ∃ c : Current wire target bytes,
    c.artifact.literal.value = v ∧
    c.artifact.linked.exe.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput wire) c.request.checked ∧
    bytes = ExitMain.print c.artifact.toModule ∧
    (∀ fuel, VastitasOracle.ExitFunction.coreEntry (ExitFunction.core c.request) (fuel + 3) =
      some (.integer v)) ∧
    VastitasOracle.ExitFunction.midEntry c.artifact.linked.opt = some (.integer v) ∧
    VastitasOracle.ExitFunction.midEntry c.artifact.linked.exe = some (.integer v) ∧
    (ExitMain.evaluate c.artifact.toModule).toNat = (v % 256).toNat

theorem of_current {wire : Json} {target : TargetHeader} {bytes : List UInt8}
    (c : Current wire target bytes) : Observes wire target bytes c.artifact.literal.value := by
  have parsed := c.complete ▸ c.parsed
  have all := VastitasOracle.ExitFunction.correspondence c.artifact bytes parsed
  obtain ⟨printed, _, opt, exe, status, _⟩ := all 0
  exact ⟨c, rfl, c.artifact.linked.executedRevision, printed, fun fuel => (all fuel).2.1, opt, exe, status⟩

def validate (wire : Json) (target : TargetHeader) (bytes : List UInt8) (v : Int) : Bool :=
  (witness wire target bytes).any fun c => c.artifact.literal.value == v

theorem of_validate {wire : Json} {target : TargetHeader} {bytes : List UInt8} {v : Int}
    (h : validate wire target bytes v = true) : Observes wire target bytes v := by
  cases found : witness wire target bytes with
  | none => simp [validate,found] at h
  | some c =>
    have value : c.artifact.literal.value = v := by simpa [validate,found] using h
    subst v
    exact of_current c

end VastitasQualification.OfficialExit
