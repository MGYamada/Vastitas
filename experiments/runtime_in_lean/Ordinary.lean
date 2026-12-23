/-! Runtime operations as ordinary Lean functions.

A region is a Lean array object. The compiler updates it in place while its
reference count is one. Lean compiles this file to C, because the pinned
toolchain has no LLVM backend of its own. An exported function owns every
object that it receives, because Lean accepts no borrowed parameter in an
export. -/
namespace Ordinary

/-! Copies into an existing region -/

/-- Copy `n` consecutive elements. The proofs remove every bounds check. The
check of the reference count remains in each `uset`. -/
def run (source : FloatArray) (size : Nat) (s t n : USize) (hs : s.toNat + n.toNat ≤ source.size)
    (ht : t.toNat + n.toNat ≤ size) (i : USize) (target : {a : FloatArray // a.size = size}) :
    {a : FloatArray // a.size = size} :=
  if h : i < n then
    have hi := USize.lt_iff_toNat_lt.mp h
    have read : (s + i).toNat < source.size := by
      rw [USize.toNat_add]
      exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
    have write : (t + i).toNat < target.1.size := by
      rw [USize.toNat_add, target.2]
      exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
    run source size s t n hs ht (i + 1)
      ⟨target.1.uset (t + i) (source.uget (s + i) read) write, by
        simpa [FloatArray.uset, FloatArray.size, Array.uset] using target.2⟩
  else target
termination_by n.toNat - i.toNat
decreasing_by
  have bound := n.toNat_lt_two_pow_numBits
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Copy the columns of a view one element at a time. -/
def columns (source : FloatArray) (rows count sourceLeading targetLeading : USize) (j : USize)
    (target : FloatArray) : FloatArray :=
  if j < count then
    let s := j * sourceLeading
    let t := j * targetLeading
    if hs : s.toNat + rows.toNat ≤ source.size then
      if ht : t.toNat + rows.toNat ≤ target.size then
        columns source rows count sourceLeading targetLeading (j + 1)
          (run source target.size s t rows hs ht 0 ⟨target, rfl⟩).1
      else target
    else target
  else target
partial_fixpoint

@[export ordinary_copy] def copy (source target : FloatArray)
    (rows count sourceLeading targetLeading : USize) : FloatArray :=
  if sourceLeading == rows && targetLeading == rows then
    columns source (rows * count) 1 0 0 0 target
  else columns source rows count sourceLeading targetLeading 0 target

/-- One column of a transposed view. Each element has its own bounds check. -/
def crossRun (source : FloatArray) (rows sourceLeading t j i : USize) (target : FloatArray) : FloatArray :=
  if i < rows then
    let s := j + i * sourceLeading
    if hs : s.toNat < source.size then
      if ht : (t + i).toNat < target.size then
        crossRun source rows sourceLeading t j (i + 1) (target.uset (t + i) (source.uget s hs) ht)
      else target
    else target
  else target
partial_fixpoint

def cross (source : FloatArray) (rows count sourceLeading targetLeading j : USize) (target : FloatArray) :
    FloatArray :=
  if j < count then
    cross source rows count sourceLeading targetLeading (j + 1)
      (crossRun source rows sourceLeading (j * targetLeading) j 0 target)
  else target
partial_fixpoint

@[export ordinary_transpose] def transpose (source target : FloatArray)
    (rows count sourceLeading targetLeading : USize) : FloatArray :=
  cross source rows count sourceLeading targetLeading 0 target

/-- The same copy with the block operation of the standard library, which only
`ByteArray` has. -/
@[export ordinary_blocks] def blocks (source target : ByteArray)
    (rows count sourceLeading targetLeading : USize) : ByteArray :=
  if sourceLeading == rows && targetLeading == rows then
    source.copySlice 0 target 0 (rows.toNat * count.toNat * 8)
  else
    count.toNat.fold (init := target) fun j _ target =>
      source.copySlice (j * sourceLeading.toNat * 8) target (j * targetLeading.toNat * 8) (rows.toNat * 8)

/-! A matrix product through OpenBLAS

The C function returns nothing. A Lean declaration must name a result, so this
one reads a register that the callee never writes. The address of the elements
is the address of the object plus the 24 bytes of its header. -/

@[extern "cblas_dgemm"] opaque dgemm (order left right : UInt32) (m n k : UInt32) (alpha : Float) (a : USize)
  (lda : UInt32) (b : USize) (ldb : UInt32) (beta : Float) (c : USize) (ldc : UInt32) : BaseIO UInt32

@[inline] unsafe def elements (a : @& FloatArray) : USize := ptrAddrUnsafe a + 24

/-- The borrowed parameters keep the operands alive during the call, as long as
this function is not inlined. -/
@[noinline] unsafe def gemm (a b c : @& FloatArray) (n : UInt32) : BaseIO UInt32 :=
  dgemm 102 111 111 n n n 1 (elements a) n (elements b) n 0 (elements c) n

/-- `output := transpose(left) * right`, with the transposed operand packed in
`scratch`. The result holds both regions, so it is an object of its own. -/
@[export ordinary_product] unsafe def product (left right scratch output : FloatArray) (n : USize) :
    BaseIO (FloatArray × FloatArray) := do
  let scratch := transpose left scratch n n n n
  let _ ← gemm scratch right output n.toUInt32
  return (scratch, output)

/-- The obvious form of the call. Lean releases `a` and `b` after it has read
their addresses and before it calls OpenBLAS. No caller uses this function. -/
@[export ordinary_unsafe_product] unsafe def unsafeProduct (a b c : FloatArray) (n : UInt32) :
    BaseIO FloatArray := do
  let _ ← dgemm 102 111 111 n n n 1 (elements a) n (elements b) n 0 (elements c) n
  return c

/-! The checks of a view, on machine words -/

/-- The status of `vstorage_prepare_dense` for elements of eight bytes: 0 for a
valid view, 4 for a bad layout and 5 for an overflow. -/
@[export ordinary_view] def view (capacity offset rows columns leading : UInt64) : UInt32 :=
  let narrow : UInt64 := 0x7fffffff
  let limit : UInt64 := 0x7fffffffffffffff
  if rows > narrow || columns > narrow || leading > narrow || leading < 1 || leading < rows || offset > capacity then 4
  else if columns != 0 && rows > limit / 8 / columns then 5
  else if rows == 0 || columns == 0 then 0
  else if offset % 8 != 0 then 4
  else
    let last := columns - 1
    let stride := leading * 8
    if last != 0 && stride > limit / last then 5
    else
      let column := rows * 8
      let body := last * stride
      if offset > limit - column || body > limit - column - offset then 5
      else if offset + column + body > capacity then 4 else 0

/-! Unbounded integers -/

@[export ordinary_nat_add] def natAdd (a b : Nat) : Nat := a + b

end Ordinary
