import SignedArtifact

/-! Identify every UTF-8 byte of the printer and parser output. -/
namespace VastitasQualification.ExitAdmission
open VastitasKernel LLVM VastitasQualification.ExitFixture
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def llvmText : String := (String.fromUTF8? ⟨bytes.toArray⟩).getD ""

theorem completeText : llvmText.toUTF8.data.toList = bytes := by
  -- Each byte of this ASCII fixture encodes one character. Supply the exact
  -- witness so the kernel need not unfold the recursive UTF-8 validator.
  have valid : ByteArray.IsValidUTF8 ⟨bytes.toArray⟩ :=
    ⟨bytes.map (fun b => Char.ofNat b.toNat), rfl⟩
  simp [llvmText, String.fromUTF8?, valid]
  rfl

theorem returnedParse (a receipt) :
    ExactFlow.parse llvmText.toUTF8.data.toList = some (actualArtifact a receipt).model := by
  rw [completeText]
  exact printed

end VastitasQualification.ExitAdmission
#print axioms VastitasQualification.ExitAdmission.completeText
