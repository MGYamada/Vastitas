import VastitasOracle.FlowData

set_option autoImplicit false
namespace VastitasOracle.FlowLimits
open VastitasKernel LLVM ExactFlow Framing ExactLibrary

private def target : TargetHeader := ⟨⟨[65],by decide⟩,⟨[65],by decide⟩⟩

/-- A single status function with an error exit has storage effects. It
therefore prints its constant vector, even without an operation reading it. -/
def vector (xs : List UInt64) : Code :=
  { header := target
    functions := #[⟨.status,#[⟨[],[],.fail none⟩],none⟩]
    entry := some 0
    outputs := #[]
    diagonals := #[xs] }

theorem vector_valid (xs : List UInt64) (h : 24 * xs.length ≤ maxBytes) :
    (vector xs).valid = true := by
  have check : (vector xs).validStorage = true := by
    change (decide (24 * (0 + xs.length) ≤ maxBytes) && true) = true
    simp [h]
  simp only [Code.valid,Code.validFrame,check]
  rfl

private def tailText :=
  String.intercalate "\n" (((vector []).bodyLines.map Line.text).tail)

private theorem body (xs : List UInt64) :
    String.intercalate "\n" ((vector xs).bodyLines.map Line.text) =
      DiagonalConstant.line 0 xs ++ "\n" ++ tailText := by
  have lines : (vector xs).bodyLines = [DiagonalConstant.line 0 xs] ::
      ["declare ptr @vq_storage_new(i64)"] :: (vector []).bodyLines.drop 2 := by rfl
  rw [lines, List.map_cons, List.map_cons, String.intercalate_cons_cons]
  rfl

theorem vector_size (xs : List UInt64) (h : xs.length ≤ 8192) :
    (vector xs).print.length ≤ maxBytes := by
  have tail : tailText.utf8ByteSize ≤ 1000 := by decide +kernel
  have header : (vector xs).header.print.length = 48 := by
    change target.print.length = 48
    decide +kernel
  have short := FlowData.decimal_small (show 8 * xs.length < 100000 by omega)
  have payload : (FlowData.escapeText (xs.flatMap FlowData.wordData)).utf8ByteSize = 3 * (8 * xs.length) := by
    rw [← FlowData.wordData_length]
    exact FlowData.escapeText_size _
  rw [Code.print,assemble,List.length_append,header,body,FlowData.line_eq]
  simp only [Array.length_toList,ByteArray.size_data]
  change 48 + String.utf8ByteSize _ ≤ maxBytes
  simp only [String.utf8ByteSize_append,payload]
  simp only [show (DiagonalConstant.name 0).utf8ByteSize = 9 from rfl,
    show " = private constant [".utf8ByteSize = 21 from rfl,
    show " x i8] c\"".utf8ByteSize = 9 from rfl, show "\n".utf8ByteSize = 1 from rfl,
    show "\"".utf8ByteSize = 1 from rfl,maxBytes]
  omega

theorem vector_rejected (xs : List UInt64) (long : 4096 < xs.length) :
    readModule (vector xs).print ≠ some (vector xs) ∧
    ∀ bytes, parse bytes ≠ some (vector xs) := by
  constructor
  · intro read
    obtain ⟨_,_,_,_,_,_,_,_,_,_,prelude⟩ := (readModule_iff_components _).mp read
    exact Nat.not_le.mpr long (FlowData.prelude_diagonal_bound prelude xs (by simp [vector]))
  · intro bytes parsed
    exact Nat.not_le.mpr long (FlowData.parsed_diagonal_bound parsed xs (by simp [vector]))

theorem vector_counterexample (xs : List UInt64) (long : 4096 < xs.length) (short : xs.length ≤ 8192) :
    (vector xs).valid = true ∧ (vector xs).print.length ≤ maxBytes ∧
    readModule (vector xs).print ≠ some (vector xs) ∧ parse (vector xs).print ≠ some (vector xs) :=
  ⟨vector_valid xs (by unfold maxBytes; omega),vector_size xs short,
    (vector_rejected xs long).1,(vector_rejected xs long).2 _⟩

theorem vector_4097 :
    ∃ c : Code, c.valid = true ∧ c.print.length ≤ maxBytes ∧
      readModule c.print ≠ some c ∧ parse c.print ≠ some c :=
  ⟨vector (List.replicate 4097 0),vector_counterexample _ (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; decide)⟩
end VastitasOracle.FlowLimits
