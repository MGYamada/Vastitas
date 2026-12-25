import Inputs

/-! Read the function of the retained module. The proof has a module of its own,
so no worker holds it together with the proof of the whole text. -/
open VastitasKernel VastitasKernel.LLVM VastitasQualification.ExitFixture
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 20000000

/-- The entry returns the exit status of its literal and calls no runtime. -/
def model : ExactFlow.Code :=
  ⟨target, #[⟨.status, #[⟨[], [.status value], .ret 0⟩], none⟩], some 0, #[], #[], #[], #[]⟩

def entryText : String := "Status\ndefine internal i32 @vq_f0() {\n; block ()\nb0:\n  %b0v0 = sub i32 255, 0 ; status -340282366920938463463374607431768211457\n  ret i32 %b0v0\n}\n"

private theorem guardOption (p : Prop) [inst : Decidable p] :
    guard (f := Option) p = (match decide p with | true => some () | false => none) := by
  cases inst <;> rfl
attribute [local cbv_opaque] guard
attribute [local cbv_eval] guardOption

/-- Each split of the text has a theorem of its own, so the evaluation of the
reader does not hold them all at once. -/
private theorem sections : entryText.splitOn "; block (" =
    ["Status\ndefine internal i32 @vq_f0() {\n",
      ")\nb0:\n  %b0v0 = sub i32 255, 0 ; status -340282366920938463463374607431768211457\n  ret i32 %b0v0\n}\n"] := by cbv

private theorem lines :
    ")\nb0:\n  %b0v0 = sub i32 255, 0 ; status -340282366920938463463374607431768211457\n  ret i32 %b0v0\n}\n".splitOn "\n" =
      [")", "b0:", "  %b0v0 = sub i32 255, 0 ; status -340282366920938463463374607431768211457", "  ret i32 %b0v0", "}", ""] := by
  cbv

attribute [local cbv_opaque] entryText
attribute [local cbv_eval] sections lines

theorem functionRead : ExactFlow.readFunction entryText 0 = some ⟨.status, #[⟨[], [.status value], .ret 0⟩], none⟩ := by cbv

#print axioms functionRead
