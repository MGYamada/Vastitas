import cli.Runtime.Emit

/-! Storage ABI. All fields have fixed byte offsets on the two supported
64-bit ABIs. The arena owns the table and the nonempty allocations. The
numerical adapter and the generated kernels share the same descriptors. -/
namespace Vastitas.Runtime.Storage
open IR

def ok := n32 0
def allocation := n32 1
def handle := n32 2
def scalarError := n32 3
def layoutError := n32 4
def overflow := n32 5
def bounds := n32 6
def aliasError := n32 7
def mismatch := n32 8
def shapeError := n32 10
def operation := n32 11

def maxInt : E := 9223372036854775807
def maxWord : E := 18446744073709551615
def maxDim : E := 2147483647
def maxId : E := 4294967295

/-- Scalar codes agree with VStorageScalar. Validate the code first. -/
def single (s : E) := s.ge 2
def complex (s : E) := (s &&& 1).ne 0
def component (s : E) := E.mux (single s) 4 8
def width (s : E) := (component s) <<< (s &&& 1)

def requireOK (status : E) : M Unit := do
  let code ← save status
  reject (code.ne ok) code

def errors := [
  "ok", "E_NATIVE_ALLOCATION: allocation or live-byte budget failed",
  "E_NATIVE_HANDLE: allocation is absent, closed or already issued",
  "E_NATIVE_SCALAR: scalar representation mismatch",
  "E_NATIVE_LAYOUT: invalid layout, bounds, alignment or narrowing",
  "E_NATIVE_OVERFLOW: native size or accounting overflow",
  "E_NATIVE_BOUNDS: cell index is outside the view",
  "E_NATIVE_ALIAS: accessed regions may overlap",
  "E_NATIVE_EXPECT: stored bit pattern differs",
  "E_NATIVE_ABI: unsupported numerical backend version, ABI or threading",
  "E_NATIVE_SHAPE: numerical operand dimensions differ",
  "E_NATIVE_OPERATION: unsupported numerical operation or layout"]

private def errorName := fn "vstorage_error" [.i32] ro do
  for message in errors, i in [:errors.length] do
    reject ((p 0).eq (n32 i)) (.string message)
  ret (.string "E_NATIVE_STATUS: unknown status")

/-- Arena layout: table, count, closed, budget, followed by the eight
VStorageStats counters. A slot has data, capacity, scalar, issued and live. -/
private def create := fn "vstorage_new" [.i64] arenaPtr do
  reject ((p 0).gt maxInt) (.null arenaPtr)
  let arena ← save (.call "calloc" [1,88])
  reject arena.isNull (.null arenaPtr)
  set64 arena 16 (p 0)
  set64 arena 72 1
  set64 arena 80 88
  ret arena

private def slot (a id : E) := E.tableSlot (a.getPtr tablePtr) id

private def lookup := helper "vs_slot" [arenaPtr,.i32] bufferPtr do
  let arena := p 0
  let id := (p 1).word
  reject arena.isNull (.null bufferPtr)
  reject ((arena.get8 12).ne 0 ||| id.ge (arena.get32 8)) (.null bufferPtr)
  let b ← save (slot arena id)
  reject ((b.get8 18).eq 0) (.null bufferPtr)
  ret b

private def drop := fn "vstorage_drop" [arenaPtr,.i32] .i32 do
  let a := p 0
  let b ← save (.call "vs_slot" [a,p 1])
  reject b.isNull handle
  let data ← save (b.getPtr allocationPtr)
  whenE data.isNull.negated do
    invoke "free" [data]
    set64 a 32 (a.get 32 + 1)
  set64 a 40 (a.get 40 - b.get 8)
  put b (.null allocationPtr)
  put (b.atByte 18) (n8 0)
  ret ok

private def close := fn "vstorage_close" [arenaPtr] .void do
  let a := p 0
  whenE a.isNull done
  whenE ((a.get8 12).ne 0) done
  each (a.get32 8) fun id => do
    whenE (((slot a id).get8 18).ne 0) do
      discard <| save (.call "vstorage_drop" [a,id.low])
  put (a.atByte 12) (n8 1)
  done

private def delete := fn "vstorage_delete" [arenaPtr] .void do
  whenE (p 0).isNull done
  invoke "vstorage_close" [p 0]
  invoke "free" [(p 0).getPtr tablePtr]
  invoke "free" [p 0]
  done

private def stats := fn "vstorage_stats" [.stats,.record .read .arena] .void do
  branch (p 1).isNull (clear (p 0) 64) (memcpy (p 0) ((p 1).atByte 24) 64)
  done

/-- At most ten sizes from eight to 4096. Only the table, never an existing
payload, moves. An unsuccessful realloc leaves all the old slots live. -/
private def reserve := helper "vs_reserve" [arenaPtr,.i64] .i32 do
  let a := p 0
  let id := p 1
  let old ← save (a.get32 8)
  reject (id.lt old) ok
  let count ← save (.stack 8)
  put count 8
  whileE ((count.get 0).le id) (put count (count.get 0 * 2))
  let size ← save (count.get 0 * 24)
  let buffers ← save (.call "realloc" [a.getPtr tablePtr,size])
  reject buffers.isNull allocation
  clear (.addr buffers (old * 24)) (size - old * 24)
  put a buffers
  put (a.atByte 8) (count.get 0).low
  set64 a 72 (a.get 72 + 1)
  set64 a 80 (88 + size)
  ret ok

private def allocate := fn "vstorage_allocate" [arenaPtr,.i32,.i8,.i64] .i32 do
  let a := p 0
  let id ← save (p 1).word
  let scalar ← save (p 2).word
  reject a.isNull handle
  reject ((a.get8 12).ne 0 ||| id.ge 4096) handle
  whenE (id.lt (a.get32 8)) do
    reject (((slot a id).get8 17).ne 0) handle
  reject (scalar.gt 3) scalarError
  let w ← save (width scalar)
  reject ((p 3).gt (maxInt / w)) overflow
  let bytes ← save (p 3 * w)
  let live ← save (a.get 40)
  reject (bytes.gt (a.get 16 - live)) allocation
  requireOK (.call "vs_reserve" [a,id])
  let b ← save (slot a id)
  branch (bytes.eq 0) (put b (.null allocationPtr)) do
    let data ← save (.call "malloc" [bytes])
    reject data.isNull allocation
    put b data
    set64 a 24 (a.get 24 + 1)
  set64 b 8 bytes
  put (b.atByte 16) (p 2)
  put (b.atByte 17) (n8 1)
  put (b.atByte 18) (n8 1)
  let used ← save (live + bytes)
  set64 a 40 used
  whenE (used.gt (a.get 48)) (set64 a 48 used)
  ret ok

def dense : Ty := .record .modify .dense
def inputDense : Ty := .record .read .dense

/-- Byte offsets in VStorageDense. Dimensions are logical. The leading
dimension and transpose bit still describe the original physical view. -/
structure View where
  data : E
  start : E
  stop : E
  rows : E
  cols : E
  ld : E
  bytes : E
  id : E
  scalar : E
  trans : E

def View.read (d : E) (readOnly := false) : M View := do
  return ⟨← save (d.getPtr (if readOnly then ro else rw)), ← save (d.get 8),
    ← save (d.get 16), ← save (d.get 24), ← save (d.get 32), ← save (d.get 40),
    ← save (d.get 48), ← save (d.get32 56), ← save (d.get8 60), ← save (d.get8 61)⟩

def View.rowStep (v : View) := E.mux (v.trans.eq 0) 1 v.ld
def View.colStep (v : View) := E.mux (v.trans.eq 0) v.ld 1
def View.address (v : View) (i j : E) :=
  E.addr v.data (Memory.cellOffset i j v.rowStep v.colStep (width v.scalar))

def View.overlap (a b : View) :=
  a.id.eq b.id &&& a.start.lt a.stop &&& b.start.lt b.stop &&& a.start.lt b.stop &&& b.start.lt a.stop

/-- Rows, columns and leading dimension fit 31 bits before any product.
For nonempty rectangles (columns - 1) * leading + rows fits 62 bits.
Check multiplication by the width and addition to the offset together. -/
private def prepare := fn "vstorage_prepare_dense" [arenaPtr,.i32,.layout,dense] .i32 do
  let out := p 3
  reject out.isNull operation
  let b ← save (.call "vs_slot" [p 0,p 1])
  reject b.isNull handle
  let off ← save ((p 2).get 0)
  let rows ← save ((p 2).get 8)
  let cols ← save ((p 2).get 16)
  let ld ← save ((p 2).get 24)
  let tr ← save ((p 2).get8 32)
  let cap ← save (b.get 8)
  reject (tr.gt 1 ||| rows.gt maxDim ||| cols.gt maxDim ||| ld.gt maxDim |||
    ld.eq 0 ||| ld.lt rows ||| off.gt cap) layoutError
  let scalar ← save (b.get8 16)
  let w ← save (width scalar)
  let cells ← save (rows * cols)
  reject (cells.gt (maxInt / w)) overflow
  branch (cells.eq 0) (do
    put out (.null rw)
    set64 out 16 off) do
      reject ((off % w).ne 0) layoutError
      let last ← save (Memory.endCell rows cols ld)
      reject (last.gt ((maxInt - off) / w)) overflow
      let stop ← save (off + last * w)
      let data ← save b.getPtr
      reject (stop.gt cap ||| data.isNull ||| stop.gt (maxWord - data.bits) |||
        ((data.bits + off) % component scalar).ne 0) layoutError
      put out (.addr data off)
      set64 out 16 stop
  set64 out 8 off
  set64 out 24 (.mux (tr.eq 0) rows cols)
  set64 out 32 (.mux (tr.eq 0) cols rows)
  set64 out 40 ld
  set64 out 48 (cells * w)
  put (out.atByte 56) (p 1)
  put (out.atByte 60) scalar.byte
  put (out.atByte 61) tr.byte
  ret ok

def prepareView (a id layout : E) : M E := do
  let d ← save (.stack 64 .dense)
  requireOK (.call "vstorage_prepare_dense" [a,id,layout,d])
  return d

def checkedView (a id layout : E) : M View := do
  View.read (← prepareView a id layout)

private def prepareWrite := fn "vstorage_prepare_write" [arenaPtr,.i64] .i32 do
  reject (p 0).isNull handle
  reject (((p 0).get8 12).ne 0) handle
  reject ((p 1).gt (maxWord - (p 0).get 56)) overflow
  ret ok

private def recordWrite := fn "vstorage_record_write" [arenaPtr,.i64] .void do
  set64 (p 0) 56 ((p 0).get 56 + p 1)
  done

def writeBudget (a bytes : E) (copy := false) : M Unit := do
  requireOK (.call "vstorage_prepare_write" [a,bytes])
  if copy then reject (bytes.gt (maxWord - a.get 64)) overflow

def written (a bytes : E) (copy := false) : M Unit := do
  invoke "vstorage_record_write" [a,bytes]
  if copy then set64 a 64 (a.get 64 + bytes)
  ret ok

def arenaFunctions := [errorName,create,lookup,drop,close,delete,stats,reserve,allocate,prepare,
  prepareWrite,recordWrite]

end Vastitas.Runtime.Storage
