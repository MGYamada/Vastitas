import PureProgram
import Lexical

/-! Close the public wire checker on the complete protected signed-literal source. -/
namespace VastitasQualification.ExitAdmission
open VastitasKernel VastitasQualification.ExitFixture
set_option maxRecDepth 30000

/-- The actual compiled entry of the signed literal has no output. -/
theorem noOutputs : ResourceSource.checkObservations candidate pureChecked = .ok [] := by
  cbv

theorem wireAccepted : (ResourceSource.Wire.check wire true).isOk = true := by
  apply wire_of_pass
  unfold passReady
  simp only [show Indexed.AuthoritySource.checkProgram candidate.pureProgram true = .ok pureChecked from actualPureProgram,
    noOutputs]
  rfl

end VastitasQualification.ExitAdmission
#print axioms VastitasQualification.ExitAdmission.wireAccepted
