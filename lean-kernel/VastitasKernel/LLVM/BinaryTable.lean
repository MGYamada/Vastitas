import VastitasKernel.LLVM.TableSwitch

set_option autoImplicit false

/-! Two independent foreign ordinals select a row in product order. Each axis
has its own unsigned bounds check before address arithmetic. This also covers
empty products and differently sized nominal Hom fibers. -/
namespace VastitasKernel.LLVM.BinaryTable
open TableSwitch (Tag ascii digits readDigits readDigits_append)

abbrev Width := Fin 4097

structure Module where
  header : TargetHeader
  height : Width
  width : Width
  outputs : List Tag
  rectangular : outputs.length = height.val * width.val
  bounded : outputs.length ≤ 4096
  swapped : Bool := false
  deriving DecidableEq

def atRowCol (m : Module) (row col : UInt32) : UInt32 :=
  if row < m.height.val.toUInt32 && col < m.width.val.toUInt32 then
    let i := row * m.width.val.toUInt32 + col
    ((m.outputs[i.toNat]?).map (fun t => t.val.toUInt32)).getD 0xFFFFFFFF
  else 0xFFFFFFFF

def evaluate (m : Module) (a b : UInt32) : UInt32 :=
  if m.swapped then atRowCol m b a else atRowCol m a b

private def start := ascii "\ndefine i32 @vq_lookup2(i32 %"
private def names : Bool → List UInt8
  | false => ascii "row, i32 %col"
  | true => ascii "col, i32 %row"
private def readNames (xs : List UInt8) : Option (Bool × List UInt8) := do
  let swapped := xs.head? == some 99
  return (swapped, ← Bytes.consume (names swapped) xs)

private theorem readNames_append (swapped : Bool) (rest : List UInt8) :
    readNames (names swapped ++ rest) = some (swapped, rest) := by
  have first : ((names swapped ++ rest).head? == some 99) = swapped := by cases swapped <;> rfl
  simp only [readNames, first, Bytes.consume_append]
  rfl

private def entry := ascii ") {\nentry:\n  %r = icmp ult i32 %row, u0x"
private def second := ascii "\n  %c = icmp ult i32 %col, u0x"
private def guardBlock := ascii
  "\n  %ok = and i1 %r, %c\n  br i1 %ok, label %lookup, label %miss\nlookup:\n  %base = mul i32 %row, u0x"
private def load := ascii
  "\n  %index = add i32 %base, %col\n  %cell = getelementptr i32, ptr @vq_table, i32 %index\n  %value = load i32, ptr %cell, align 4\n  ret i32 %value\nmiss:\n  ret i32 -1\n}\n\n@vq_table = private constant ["

-- LLVM array types use a decimal length. The row bound fits four digits.
private def arrayLength (n : Nat) : List UInt8 :=
  [48 + (n / 1000).toUInt8, 48 + ((n / 100) % 10).toUInt8,
   48 + ((n / 10) % 10).toUInt8, 48 + (n % 10).toUInt8]

private def arrayStart := ascii " x i32] ["
private def cellType := ascii "i32 u0x"
private def comma := ascii ", "
private def finish := ascii "], align 4\n"

private def cells (separator : List UInt8) : List Tag → List UInt8
  | [] => []
  | t :: ts => separator ++ cellType ++ digits t.val ++ cells comma ts

private def readCells (separator : List UInt8) : Nat → List UInt8 → Option (List Tag × List UInt8)
  | 0, xs => some ([], xs)
  | n+1, xs => do
    let xs ← Bytes.consume separator xs
    let xs ← Bytes.consume cellType xs
    let (v, xs) ← readDigits xs
    if valid : v < 4096 then
      let (ts, rest) ← readCells comma n xs
      return (⟨v, valid⟩ :: ts, rest)
    else none

private theorem readCells_append (ts : List Tag) (separator suffix : List UInt8) :
    readCells separator ts.length (cells separator ts ++ suffix) = some (ts, suffix) := by
  induction ts generalizing separator with
  | nil => rfl
  | cons t ts ih =>
    have small := t.isLt
    simp [cells, readCells, List.append_assoc, Bytes.consume_append,
      readDigits_append _ (by omega : t.val < 65536), small, ih]

/-- On both qualified layouts an address-space-zero pointer has a 64-bit
index and each i32 cell occupies four aligned bytes. Other preview layouts
retain the pointer-free switch, including targets with a narrow GEP index. -/
private def useArray (header : TargetHeader) : Bool :=
  header.dataLayout.bytes == ascii "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32" ||
  header.dataLayout.bytes == ascii "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

private def switchStart := ascii "\n  %index = add i32 %base, %col\n  switch i32 %index, label %miss [\n"

private def lookup (array : Bool) (ts : List Tag) : List UInt8 :=
  if array then load ++ arrayLength ts.length ++ arrayStart ++ cells [] ts ++ finish
  else switchStart ++ TableSwitch.printCases ts

private def readLookup (array : Bool) (count : Nat) (xs : List UInt8) : Option (List Tag) := do
  if array then
    let xs ← Bytes.consume load xs
    let xs ← Bytes.consume (arrayLength count) xs
    let xs ← Bytes.consume arrayStart xs
    let (ts, rest) ← readCells [] count xs
    guard (rest == finish)
    return ts
  else
    TableSwitch.readCases count (← Bytes.consume switchStart xs)

private theorem readLookup_print (array : Bool) (ts : List Tag) (bound : ts.length ≤ 4096) :
    readLookup array ts.length (lookup array ts) = some ts := by
  cases array <;> simp [readLookup, lookup, List.append_assoc, Bytes.consume_append,
    readCells_append, TableSwitch.readCases_print _ bound, guard]

private def assemble (header fn params entry height second width guards lookup : List UInt8) :=
  header ++ fn ++ params ++ entry ++ height ++ second ++ width ++ guards ++ width ++ lookup

def print (m : Module) : List UInt8 :=
  assemble m.header.print start (names m.swapped) entry (digits m.height.val) second (digits m.width.val)
    guardBlock (lookup (useArray m.header) m.outputs)

private def lookupLimit := max (load.length + 4 + arrayStart.length + 13 * 4096 + finish.length)
  (switchStart.length + (4096 * 55 + 25))

def maxBytes := TargetHeader.maxBytes + start.length + 13 + entry.length + 4 + second.length + 4 +
  guardBlock.length + 4 + lookupLimit

private theorem cells_bound (ts : List Tag) (sep : List UInt8) (short : sep.length ≤ 2) :
    (cells sep ts).length ≤ 13 * ts.length := by
  induction ts generalizing sep with
  | nil => simp [cells]
  | cons t ts ih =>
    have tail := ih comma (by decide)
    have size : cellType.length = 7 := by decide
    have hexSize : (digits t.val).length = 4 := rfl
    simp only [cells, List.length_append, size, hexSize, List.length_cons]
    omega

private theorem lookup_bound (array : Bool) (ts : List Tag) (bound : ts.length ≤ 4096) :
    (lookup array ts).length ≤ lookupLimit := by
  cases array
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    simp only [lookup, Bool.false_eq_true, ite_false, List.length_append, TableSwitch.printCases_length]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _) _
  · apply Nat.le_trans _ (Nat.le_max_left _ _)
    have count : (arrayLength ts.length).length = 4 := rfl
    simp only [lookup, ite_true, List.length_append, count]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans (cells_bound ts [] (by decide))
      (Nat.mul_le_mul_left 13 bound)) _) _

private theorem assembled_bound (header fn params entry height second width guards tail : List UInt8)
    (maximum tailMax : Nat) (headerBound : header.length ≤ maximum) (paramsSize : params.length = 13)
    (heightSize : height.length = 4) (widthSize : width.length = 4) (tailBound : tail.length ≤ tailMax) :
    (assemble header fn params entry height second width guards tail).length ≤
      maximum + fn.length + 13 + entry.length + 4 + second.length + 4 + guards.length + 4 + tailMax := by
  simp only [assemble, List.length_append, paramsSize, heightSize, widthSize]
  omega

theorem print_length_le (m : Module) : (print m).length ≤ maxBytes :=
  assembled_bound _ _ _ _ _ _ _ _ _ _ _ (TargetHeader.print_length_le m.header)
    (by cases m.swapped <;> rfl) rfl rfl (lookup_bound _ _ m.bounded)

private def decode (xs : List UInt8) : Option Module := do
  let (header, xs) ← TargetHeader.readPrefix xs
  let xs ← Bytes.consume start xs
  let (swapped,xs) ← readNames xs
  let xs ← Bytes.consume entry xs
  let (h, xs) ← readDigits xs
  let xs ← Bytes.consume second xs
  let (w, xs) ← readDigits xs
  if limits : h < 4097 ∧ w < 4097 ∧ h * w ≤ 4096 then
    let xs ← Bytes.consume guardBlock xs
    let xs ← Bytes.consume (digits w) xs
    let outputs ← readLookup (useArray header) (h * w) xs
    if rect : outputs.length = h * w then
      return ⟨header, ⟨h, limits.1⟩, ⟨w, limits.2.1⟩, outputs, rect, rect ▸ limits.2.2, swapped⟩
    else none
  else none

private theorem decode_print (m : Module) : decode (print m) = some m := by
  have h := m.height.isLt
  have w := m.width.isLt
  have bound := m.bounded
  have rect := m.rectangular
  simp [decode, print, assemble, List.append_assoc, TargetHeader.readPrefix_append, Bytes.consume_append, readNames_append,
    readDigits_append _ (by omega : m.height.val < 65536),
    readDigits_append _ (by omega : m.width.val < 65536), h, w, ← rect, bound,
    readLookup_print _ _ bound]

/-- Only the exact spelling of this module is admitted, including both
comparisons, the stride, private constant, alignment and ordered output cells. -/
def parse (xs : List UInt8) : Option Module := do
  guard (xs.length ≤ maxBytes)
  let m ← decode xs
  if xs == print m then return m else none

theorem parse_iff (xs : List UInt8) (m : Module) : parse xs = some m ↔ xs = print m := by
  constructor
  · intro ok
    by_cases small : xs.length ≤ maxBytes
    · cases model : decode xs with
      | none => simp [parse, small, model, guard] at ok
      | some n =>
        have ⟨same, eq⟩ : xs = print n ∧ n = m := by simpa [parse, small, model, guard] using ok
        exact eq ▸ same
    · simp [parse, small, guard, failure] at ok
  · rintro rfl
    simp [parse, print_length_le, decode_print, guard]

end VastitasKernel.LLVM.BinaryTable
