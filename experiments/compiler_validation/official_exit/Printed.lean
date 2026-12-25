import EntryRead

/-! Read the retained module. `EntryRead` holds the proof about the body of its
function, so each evaluation of the reader stays small. -/
open VastitasKernel VastitasKernel.LLVM VastitasQualification.ExitFixture
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 20000000

private theorem guardOption (p : Prop) [inst : Decidable p] :
    guard (f := Option) p = (match decide p with | true => some () | false => none) := by
  cases inst <;> rfl
attribute [local cbv_opaque] guard
attribute [local cbv_eval] guardOption

attribute [local cbv_opaque] entryText

private theorem functionBytes (s : String) (same : s.toByteArray = entryText.toByteArray) :
    ExactFlow.readFunction s 0 = some ⟨.status, #[⟨[], [.status value], .ret 0⟩], none⟩ := by
  rw [String.toByteArray_inj.mp same]
  exact functionRead

attribute [local cbv_opaque] ExactFlow.readFunction

theorem moduleRead : ExactFlow.readModule bytes = some model := by
  cbv
  rw [functionBytes _ (by rfl)]
  cbv

private theorem valid : model.valid = true := by cbv

private theorem same : bytes = model.print := by cbv

theorem printed : ExactFlow.parse bytes = some model := by
  unfold ExactFlow.parse
  rw [moduleRead]
  exact ite_eq_left ⟨valid, same⟩

#print axioms printed
