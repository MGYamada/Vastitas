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

/-- The linked functions are the whole module, since no resource entry joins them. -/
def wholeModule (a receipt) : ExactFlow.Assembled (linked a receipt) := .functions (pure a receipt)

def evaluated (a receipt) : ExactFlow.Evaluated (wholeModule a receipt) model := {
  fuel := 3, cost := by cbv, value, modeled := by rfl
  stages := ⟨⟨by cbv, by cbv, by cbv⟩⟩ }

def actualArtifact (a receipt) : ExactFlow.Program (request a receipt) target := {
  toCheckedSites := sites a receipt, linked := linked a receipt, straight := levels a receipt
  assembled := wholeModule a receipt, model, lowered, target := rfl, run := .evaluated (evaluated a receipt) }

theorem actualExit (a receipt) : ExactFlow.compile (request a receipt) target = some (actualArtifact a receipt) := by
  apply ExactFlow.compile_complete _ (evaluated a receipt) rfl (pure a receipt) (link a receipt)
  exact actualLevels a receipt
end VastitasQualification.ExitAdmission
#print axioms VastitasQualification.ExitAdmission.actualExit
