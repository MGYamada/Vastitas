import VastitasKernel.LLVM.Bytes
import VastitasKernel.StorageDiagonalData

set_option autoImplicit false

namespace VastitasKernel.LLVM.DiagonalConstant

def name (index : Nat) := "@vq_diag" ++ toString index

private def escapeWord (word : UInt64) : String :=
  let bytes := (List.range 8).map fun i => (word >>> (8*i).toUInt64).toUInt8
  String.fromUTF8! ⟨(Bytes.escape bytes).toArray⟩

def line (index : Nat) (entries : List UInt64) : String :=
  name index ++ s!" = private constant [{8 * entries.length} x i8] c\"" ++
    String.join (entries.map escapeWord) ++ "\""

/-- The operands of the table `index`, which has `words` words. -/
def operands (index words : Nat) (uniform : Bool) : List String :=
  ["ptr " ++ name index, "i64 " ++ toString (8 * words), "i64 " ++ toString uniform.toNat]

/-- Read at most 4096 words. Each word is eight little-endian bytes encoded
as uppercase LLVM byte escapes; the host endianness is irrelevant. -/
def readLine (index : Nat) (line : String) : Option (List UInt64) := do
  let rest ← line.dropPrefix? (name index ++ " = private constant [")
  let [size, quoted] := rest.toString.splitOn " x i8] c\"" | none
  guard (size.utf8ByteSize ≤ 5)
  let size ← size.toNat?
  let payload ← quoted.dropSuffix? "\""
  let data := payload.toString.toUTF8
  guard (size ≤ 8 * 4096 && size % 8 == 0 && data.size == 3 * size)
  let mut words := []
  for i in [:size / 8] do
    let mut word : UInt64 := 0
    for j in [:8] do
      let p := 24*i + 3*j
      guard (data[p]? == some 92)
      let byte ← Bytes.parseByte (← data[p+1]?) (← data[p+2]?)
      word := word ||| (byte.toUInt64 <<< (8*j).toUInt64)
    words := word :: words
  return words.reverse

/-- Read the index and the uniform flag of a table operand. The canonical text
of the module decides its length. -/
def readOperand (pointer uniform : String) : Option (Nat × Bool) := do
  let id ← pointer.dropPrefix? "ptr @vq_diag"
  guard (id.toString.utf8ByteSize ≤ 8)
  let uniform ← match uniform with
    | "i64 0" => some false | "i64 1" => some true | _ => none
  return (← id.toString.toNat?, uniform)

end VastitasKernel.LLVM.DiagonalConstant
