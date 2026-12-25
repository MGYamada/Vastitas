set_option autoImplicit false

/-! The status that a hosted entry returns for the `Int` of a source entry. -/
namespace VastitasKernel.LLVM

/-- The low eight bits: the Euclidean remainder modulo 256. -/
def exitStatus (n : Int) : UInt8 := ((n % 256).toNat).toUInt8

theorem exitStatus_exact (n : Int) : (exitStatus n).toNat = (n % 256).toNat := by
  have low := Int.emod_nonneg n (by decide : (256 : Int) ≠ 0)
  have high := Int.emod_lt_of_pos n (by decide : (0 : Int) < 256)
  have bound : (n % 256).toNat < 256 := by omega
  simp [exitStatus, Nat.mod_eq_of_lt bound]

end VastitasKernel.LLVM
