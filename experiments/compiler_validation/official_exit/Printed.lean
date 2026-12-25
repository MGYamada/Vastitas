import Inputs

/-! Read the retained module. The body of its function has a proof of its own,
so each evaluation of the reader stays small. -/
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

theorem functionRead : ExactFlow.readFunction entryText 0 = some ⟨.status, #[⟨[], [.status value], .ret 0⟩], none⟩ := by cbv

private theorem functionBytes (s : String) (same : s.toByteArray = entryText.toByteArray) :
    ExactFlow.readFunction s 0 = some ⟨.status, #[⟨[], [.status value], .ret 0⟩], none⟩ := by
  rw [String.toByteArray_inj.mp same]
  exact functionRead

attribute [local cbv_opaque] ExactFlow.readFunction

theorem moduleRead : ExactFlow.readModule bytes = some model := by
  cbv
  rw [functionBytes _ (by rfl)]
  cbv

theorem printed : ExactFlow.parse bytes = some model := by
  have valid : model.valid = true := by cbv
  have same : bytes = model.print := by cbv
  unfold ExactFlow.parse
  rw [moduleRead]
  exact ite_eq_left ⟨valid, same⟩

#print axioms printed
