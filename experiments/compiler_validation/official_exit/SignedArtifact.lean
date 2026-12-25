import LinkedMid
import Printed

/-! Recover the complete signed-executable program of the checked request. -/
namespace VastitasQualification.ExitAdmission
open VastitasKernel Indexed MidIR LLVM VastitasQualification.ExitFixture
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
attribute [local cbv_opaque] accumulated idx geometry revision ResourceSource.FunctionRevision.artifact PackageLink.link
attribute [local cbv_opaque] guard
attribute [local cbv_eval] link guardOption Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.getElem?_insert_self

def executable (a receipt) : PackageLink.Executable (request a receipt) := {
  toLinked := linked a receipt, sourceEntry := 0, entry := 0
  originalEntry := rfl, entryMap := rfl, optEntry := rfl }

theorem actualExecutable (a receipt) :
    PackageLink.executable (request a receipt) true = some (executable a receipt) := by
  unfold PackageLink.executable
  rw [link]
  rfl

/-- The sign of the literal calls the integer method of the protected negation. -/
def negation : ExactOperators.Selection :=
  ⟨⟨⟨⟨"vastitas:compat:operators","std","2026.0.0"⟩,["operator"]⟩,"neg"⟩,[.pure .int]⟩

def negationSite : OperatorSites.Site := ⟨0,negation,⟨0,.pure .int,by cbv⟩⟩

def sites (a receipt) : OperatorSites.CheckedSites (request a receipt) :=
  ⟨⟨[negationSite], by cbv, by cbv⟩⟩

theorem noPrimitives : ExactFlow.usedPrimitives (middle .execution) = [] := by
  change (middle .execution).primitives.filter
    (fun named => (∅ : Std.HashSet Indexed.DeclId).contains named.id) = []
  simp

theorem lowered : ExactFlow.translate (middle .execution) target #[] = some model := by
  unfold ExactFlow.translate ExactFlow.Table.of
  rw [noPrimitives]
  cbv

def levels (a receipt) : StraightLine.Levels (PackageLink.functions (request a receipt))
    (ExactFlow.observedEntry (request a receipt)) #[0] (middle .optimization) :=
  ⟨#[1], by cbv⟩

theorem actualLevels (a receipt) : StraightLine.Levels.compute (PackageLink.functions (request a receipt))
    (ExactFlow.observedEntry (request a receipt)) #[0] (middle .optimization) = some (levels a receipt) := by
  have found : StraightLine.levels (PackageLink.functions (request a receipt))
      (ExactFlow.observedEntry (request a receipt)) #[0] = #[1] := by cbv
  unfold StraightLine.Levels.compute
  simp only [found]
  exact dite_eq_left (levels a receipt).checked

def evaluated (a receipt) : ExactFlow.Evaluated (executable a receipt) model := {
  fuel := 3, cost := by cbv, value, modeled := by rfl, core := by cbv, opt := by cbv, exe := by cbv }

def actualArtifact (a receipt) : ExactFlow.Program (request a receipt) target := {
  toCheckedSites := sites a receipt, linked := executable a receipt, straight := levels a receipt
  model, lowered, target := rfl, run := .evaluated (evaluated a receipt) }

theorem actualExit (a receipt) : ExactFlow.compile (request a receipt) target = some (actualArtifact a receipt) := by
  apply ExactFlow.compile_complete _ (evaluated a receipt) rfl (actualExecutable a receipt)
  exact actualLevels a receipt
end VastitasQualification.ExitAdmission
#print axioms VastitasQualification.ExitAdmission.actualExit
