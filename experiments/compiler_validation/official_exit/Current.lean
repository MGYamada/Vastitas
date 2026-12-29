import VastitasOracle.ExactFlow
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
  artifact : ExactFlow.Program request target
  run : ExactFlow.Evaluated artifact.assembled artifact.model
  text : String
  parsed : ExactFlow.parse text.toUTF8.data.toList = some artifact.model
  returned : Emission.check wire target true = .ok (.program artifact text parsed)
  ran : artifact.run = .evaluated run
  /-- The program has no resource entry. -/
  pure : request.input.entry = none
  /-- The scope, the sign and the digits of the literal body. -/
  shallow : run.fuel ≤ 3
  complete : text.toUTF8.data.toList = bytes

def witness (wire : Json) (target : TargetHeader) (bytes : List UInt8) :
    Option (Current wire target bytes) :=
  match returned : Emission.check wire target true with
  | .ok (.program (main := mode) (req := request) artifact text parsed) =>
    match ran : artifact.run with
    | .evaluated run =>
      if same : request.input.entry = none ∧ run.fuel ≤ 3 ∧ text.toUTF8.data.toList = bytes then
        some ⟨mode, request, artifact, run, text, parsed, returned, ran, same.1, same.2.1, same.2.2⟩
      else none
    | .stopped _ | .exhausted _ | .exchanged _ => none
  | _ => none

/-- This statement names the exact successful public operation as well as its
returned Core, both module observations, artifact revision and saved bytes. -/
def Observes (wire : Json) (target : TargetHeader) (bytes : List UInt8) (v : Int) : Prop :=
  ∃ c : Current wire target bytes,
    c.run.value = v ∧
    c.artifact.linked.exe.revision = ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput wire) c.request.checked ∧
    bytes = c.artifact.model.print ∧
    (∀ fuel, FiniteCost.coreEntry (MidIR.PackageLink.core c.request) (fuel + 3) = some (.integer v)) ∧
    VastitasOracle.PackageLink.entry c.artifact.linked.opt c.run.fuel = some (.integer v) ∧
    VastitasOracle.PackageLink.entry c.artifact.linked.exe c.run.fuel = some (.integer v) ∧
    c.artifact.model.entryValue.map (fun n => (exitStatus n).toNat) = some (v % 256).toNat

theorem of_current {wire : Json} {target : TargetHeader} {bytes : List UInt8}
    (c : Current wire target bytes) : Observes wire target bytes c.run.value := by
  have parsed : ExactFlow.parse bytes = some c.artifact.model :=
    (congrArg ExactFlow.parse c.complete).symm.trans c.parsed
  have status := (VastitasOracle.ExactFlow.correspondence c.artifact c.run).2.2.2.2
  have same : ∀ assembled : ExactFlow.Assembled c.artifact.linked, ∀ fuel value, assembled.Stages fuel value →
      ExactFlow.Returned c.artifact.linked fuel value := by
    intro assembled fuel value stages
    cases assembled with
    | functions => exact stages.down
    | entry checked => cases c.pure.symm.trans checked.selected
  obtain ⟨core, opt, exe⟩ := same _ _ _ c.run.stages
  have entry {p : MidIR.Phase} (m : MidIR.Module p) (depth : Nat) :
      VastitasOracle.PackageLink.entry m depth = MidIR.PackageLink.runEntry m depth := by
    simp only [VastitasOracle.PackageLink.entry, MidIR.PackageLink.runEntry, VastitasOracle.MidIR.checked_invoke]
  exact ⟨c, rfl, c.artifact.linked.executedRevision, (ExactFlow.parse_sound parsed).2,
    fun fuel => VastitasOracle.FiniteEntryEvaluation.entry_stable _ core _ (by have := c.shallow; omega),
    (entry _ _).trans opt, (entry _ _).trans exe, status⟩

def validate (wire : Json) (target : TargetHeader) (bytes : List UInt8) (v : Int) : Bool :=
  (witness wire target bytes).any fun c => c.run.value == v

theorem of_validate {wire : Json} {target : TargetHeader} {bytes : List UInt8} {v : Int}
    (h : validate wire target bytes v = true) : Observes wire target bytes v := by
  cases found : witness wire target bytes with
  | none => simp [validate,found] at h
  | some c =>
    have value : c.run.value = v := by simpa [validate,found] using h
    subst v
    exact of_current c

end VastitasQualification.OfficialExit
