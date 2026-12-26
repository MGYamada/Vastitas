import VastitasKernel.Storage

/-! The operand encodings that the storage and numerical runtimes read
(`lean-kernel/native/storage.h`, `lean-kernel/numerical/gemm.h`). -/
namespace VastitasKernel.Storage.NativeText

/-- ABI tags shared with VStorageScalar. -/
def scalar : Scalar → Nat
  | .f64 => 0 | .complexF64 => 1 | .f32 => 2 | .complexF32 => 3

/-- The mode code of a GEMM: 0 overwrites the output, 1 accumulates into it. -/
def gemmMode : GemmMode → Nat | .overwrite => 0 | .accumulate => 1

end VastitasKernel.Storage.NativeText
