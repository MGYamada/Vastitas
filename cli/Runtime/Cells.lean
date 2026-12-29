import cli.Runtime.Arena

/-! The transfer kernels operate on bytes. In particular a copy never
evaluates a signaling NaN, and padding stays outside every run. -/
namespace Vastitas.Runtime.Storage
open IR

def fillImports (host : Host) : List Sig :=
  if host == .linux then [] else
    [4,8,16].map fun w => foreignFn s!"memset_pattern{w}" [wo,.ptr .read w,.i64] .void

/-- Execute the selected block once outside the element loops. -/
def byWidth (w : E) (body : Nat → M Unit) : M Unit := do
  branch (w.eq 4) (body 4) (branch (w.eq 8) (body 8) (body 16))

private def fillRun (w : Nat) := helper s!"vs_fill_{w}" [rw,.ptr .read w,.i64] .void do
  let dst := p 0
  let bytes := p 2
  if (← targetHost) == .darwin then
    invoke s!"memset_pattern{w}" [dst,p 1,bytes]
  else
    let first ← save (.mux (bytes.lt 4096) bytes 4096)
    let ty := if w == 4 then Ty.i32 else if w == 8 then Ty.i64 else Ty.i128
    let bits ← save (.load ty (p 1))
    each (first / n w) fun i => put (.addr dst (i * n w)) bits
    -- The rest of the run reads only the initialized first block.
    each ((bytes - 1) / 4096) fun i => do
      let off ← save ((i + 1) * 4096)
      let left ← save (bytes - off)
      memcpy (.addr dst off) dst (.mux (left.lt 4096) left 4096)
  done

private def payload (scalar real imag : E) : M E := do
  let buf ← save (.stack 16)
  branch (single scalar) (do
    put buf real.low
    put (buf.atByte 4) imag.low)
    (do put buf real; set64 buf 8 imag)
  return buf

private def typed (scalar real imag : E) (cell : Bool) : M View := do
  let v ← checkedView (p 0) (p 1) (p 2)
  reject (v.scalar.ne scalar) scalarError
  if cell then reject ((p 3).ge v.rows ||| (p 4).ge v.cols) bounds
  reject (single scalar &&& (real.gt maxId ||| (complex scalar &&& imag.gt maxId))) scalarError
  return v

private def fillView (v : View) (buffer : M E) : M Unit := do
  writeBudget (p 0) v.bytes
  reject (v.bytes.eq 0) ok
  let buf ← buffer
  let rows ← save ((p 2).get 8)
  let runs ← save (.mux (rows.eq v.ld) 1 ((p 2).get 16))
  let w ← save (width v.scalar)
  let bytes ← save (.mux (rows.eq v.ld) v.bytes (rows * w))
  let stride ← save (v.ld * w)
  byWidth w fun size =>
    each runs fun j => invoke s!"vs_fill_{size}" [.addr v.data (j * stride),buf,bytes]
  written (p 0) v.bytes

private def fill := fn "vstorage_fill" [arenaPtr,.i32,.layout,.i8,.i64,.i64] .i32 do
  let v ← typed (p 3).word (p 4) (p 5) false
  fillView v (payload v.scalar (p 4) (p 5))

private def cellArgs : List Ty := [arenaPtr,.i32,.layout,.i64,.i64,.i8,.i64,.i64]

private def storeCell (v : View) (buffer : M E) : M Unit := do
  let w ← save (width v.scalar)
  writeBudget (p 0) w
  let buf ← buffer
  let dst ← save (v.address (p 3) (p 4))
  byWidth w fun size => memcpy dst buf (n size)
  written (p 0) w

private def store := fn "vstorage_store" cellArgs .i32 do
  let v ← typed (p 5).word (p 6) (p 7) true
  storeCell v (payload v.scalar (p 6) (p 7))

/-- One private 16-byte stack slot per resource entry. Only the bytes
of this representation cross the boundary, in real, imaginary order.
Check the full view and logical indices before touching either buffer. -/
private def exchange := helper "vs_exchange" [arenaPtr,.i32,.layout,.i64,.i64,.i8,.i8,.ptr .modify 16] .i32 do
  let buf := p 7
  reject buf.isNull operation
  let v ← checkedView (p 0) (p 1) (p 2)
  reject (v.scalar.ne (p 5).word) scalarError
  whenE ((p 6).word.eq 0) (fillView v (pure buf))
  reject ((p 3).ge v.rows ||| (p 4).ge v.cols) bounds
  whenE ((p 6).word.eq 1) (storeCell v (pure buf))
  let src ← save (v.address (p 3) (p 4))
  byWidth (width v.scalar) fun size => memcpy buf src (n size)
  ret ok

private def expectObserved := fn "vstorage_expect_observed" (cellArgs ++ [.ptr .write 16]) .i32 do
  let v ← typed (p 5).word (p 6) (p 7) true
  let src ← save (v.address (p 3) (p 4))
  let other ← save (.stack 8)
  put other 0
  let compare := fun (size : Nat) => do
    let read := fun (addr : E) => if size == 4 then addr.get32 0 else addr.get 0
    let actual ← save (read src)
    whenE (complex v.scalar) (put other (read (src.atByte size)))
    let imag ← save (other.get 0)
    reject (actual.eq (p 6) &&& ((complex v.scalar).negated ||| imag.eq (p 7))) ok
    whenE (p 8).isNull.negated do
      put (p 8) actual
      set64 (p 8) 8 imag
    ret mismatch
  branch (single v.scalar) (compare 4) (compare 8)

private def expectCell := fn "vstorage_expect" cellArgs .i32 do
  ret (.call "vstorage_expect_observed" ((List.range 8).map p ++ [.null (.ptr .write 16)]))

/-- Consecutive columns reduce to one copy. For short padded columns
select a constant length once so LLVM can inline the whole transfer. -/
private def columns := helper "vs_columns" [ro,wo,.i64,.i64,.i64,.i64] .void do
  let transfer := fun len => each (p 2) fun j =>
    memcpy (.addr (p 1) (j*p 4)) (.addr (p 0) (j*p 3)) len
  for size in [4,8,16,32,64] do
    whenE ((p 5).eq (n size)) do
      transfer (n size)
      done
  transfer (p 5)
  done

private def copy := fn "vstorage_copy" [arenaPtr,.i32,.layout,.i32,.layout] .i32 do
  let a ← checkedView (p 0) (p 1) (p 2)
  let b ← checkedView (p 0) (p 3) (p 4)
  reject (a.scalar.ne b.scalar) scalarError
  reject (a.rows.ne b.rows ||| a.cols.ne b.cols) layoutError
  reject (a.bytes.eq 0) ok
  let srcRow ← save a.rowStep
  let dstRow ← save b.rowStep
  let srcCol ← save a.colStep
  let dstCol ← save b.colStep
  reject (a.id.eq b.id &&& a.start.eq b.start &&& srcRow.eq dstRow &&& srcCol.eq dstCol) ok
  reject (a.overlap b) aliasError
  writeBudget (p 0) b.bytes true
  let w ← save (width a.scalar)
  branch (srcRow.eq 1 &&& dstRow.eq 1) (do
    let consecutive ← save (srcCol.eq a.rows &&& dstCol.eq b.rows)
    let size ← save (.mux consecutive a.bytes (a.rows * w))
    invoke "vs_columns" [a.data,b.data,.mux consecutive 1 a.cols,srcCol * w,dstCol * w,size]) do
    byWidth w fun size =>
      each a.cols fun j => each a.rows fun i =>
        memcpy (.addr b.data ((j * dstCol + i * dstRow) * n size))
          (.addr a.data ((j * srcCol + i * srcRow) * n size)) (n size)
  written (p 0) b.bytes true

def cellFunctions := [fillRun 4,fillRun 8,fillRun 16,fill,store,exchange,expectObserved,expectCell,columns,copy]

end Vastitas.Runtime.Storage
