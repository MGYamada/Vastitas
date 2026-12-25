import SignedArtifact

/-! Identify every UTF-8 byte of the printer and parser output. -/
namespace VastitasQualification.ExitAdmission
open VastitasKernel LLVM VastitasQualification.ExitFixture
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem asciiByte (b : UInt8) (h : b < 128) : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  have all : ∀ n : Fin 128, String.utf8EncodeChar (Char.ofNat n.val) = [UInt8.ofNat n.val] := by decide
  simpa using all ⟨b.toNat, h⟩

/-- A text of ASCII characters has one byte for each of them. -/
private theorem asciiBytes (data : List UInt8) (h : data.all (· < 128) = true) :
    (String.ofList (data.map fun b => Char.ofNat b.toNat)).toUTF8.data.toList = data := by
  induction data with
  | nil => rfl
  | cons b rest step =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := step h.2
    simp only [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.map_cons] at tail ⊢
    rw [List.utf8Encode_cons]
    simp [List.utf8Encode_singleton, asciiByte b h.1, tail]

def llvmText : String := .ofList (bytes.map fun b => Char.ofNat b.toNat)

/-- The kernel checks the range of each byte and not the UTF-8 validator. -/
theorem completeText : llvmText.toUTF8.data.toList = bytes := asciiBytes bytes (by decide)

theorem returnedParse (a receipt) :
    ExactFlow.parse llvmText.toUTF8.data.toList = some (actualArtifact a receipt).model := by
  rw [completeText]
  exact printed

end VastitasQualification.ExitAdmission
#print axioms VastitasQualification.ExitAdmission.completeText
