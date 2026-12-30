import cli.Runtime.FileHandle

/-! File operations share the same short-transfer primitives. Retrying is
a property of a compound operation, not of read or write. -/
namespace Vastitas.Runtime.Streams.Files
open IR Exact

def fill (f : E) := E.call "vs_file_fill" [f]

private def refill := helper "vs_file_fill" [filePtr] .i64 do
  let f := p 0
  reject ((unread f).ne 0) (unread f)
  let count ← save (raw true f (data f) (capacity f))
  reject (failed count) count
  set64 f 24 0
  set64 f 32 count
  ret count

def read (f dst size : E) := E.call "vs_file_read" [f,dst,size]
def write (f src size : E) := E.call "vs_file_write" [f,src,size]

private def readSome := helper "vs_file_read" [filePtr,wo,.i64] .i64 do
  let f := p 0
  let size := p 2
  reject (reader f).negated (raw true f (p 1) size)
  whenE ((unread f).eq 0 &&& size.ge (capacity f)) do
    -- A direct read advances the descriptor past the old buffer. Even
    -- its consumed prefix can no longer satisfy a backwards relative seek.
    set64 f 24 0
    set64 f 32 0
    ret (raw true f (p 1) size)
  let available ← save (fill f)
  reject (failed available) available
  let count ← save (.mux (size.lt available) size available)
  let start ← save (cursor f)
  memcpy (p 1) (.addr (data f) start) count
  set64 f 24 (start+count)
  ret count

private def writeSome := helper "vs_file_write" [filePtr,ro,.i64] .i64 do
  let f := p 0
  let size := p 2
  reject (writer f).negated (raw false f (p 1) size)
  whenE (size.gt (capacity f - cursor f)) do
    let code ← save (flush f)
    reject (failed code) code
  reject (size.ge (capacity f)) (raw false f (p 1) size)
  let start ← save (cursor f)
  memcpy (.addr (data f) start) (p 1) size
  set64 f 24 (start+size)
  ret size

def complete (reading : Bool) (f buf size : E) :=
  E.call (if reading then "vs_file_read_exact" else "vs_file_write_all") [f,buf,size]

private def transferAll (reading : Bool) :=
  let transfer := if reading then read else write
  let stalled := if reading then Kind.unexpectedEof else Kind.writeZero
  let name := if reading then "vs_file_read_exact" else "vs_file_write_all"
  helper name [filePtr,if reading then wo else ro,.i64] .i64 do
    let done ← save (.stack 8)
    put done 0
    whileE ((done.get 0).lt (p 2)) do
      let pos ← save (done.get 0)
      let result ← save (transfer (p 0) (.addr (p 1) pos) (p 2-pos))
      whenE (result.ne interrupted) do
        reject (failed result) result
        reject (result.eq 0) (failure stalled)
        put done (pos+result)
    ret 0

private def transfer (reading all : Bool) :=
  let name := if reading then (if all then "read_exact" else "read")
              else if all then "write_all" else "write"
  fn (api name) [obj,obj] obj do
    let w ← window (p 1)
    let go := if all then complete reading else if reading then read else write
    let result ← save (go (state (p 0)) w.data w.size)
    rejectError result
    ret (ok (.box result))

/-- A slice retains the packed allocation. The checker invalidates all
views on the next exclusive access, including seek and consume. -/
private def view (refill : Bool) :=
  fn (api (if refill then "fill_buf" else "buffer")) [obj] obj do
    let f ← save (state (p 0))
    if refill then
      let size ← save (fill f)
      rejectError size
    let slice ← small 32 (n8 0) 1
    let buf ← save (storage f)
    keep buf
    poke (.refSlot slice) buf
    put (.payload .slice slice) (.mux (reader f) (cursor f) 0)
    set64 (.payload .slice slice) 8 (.mux (reader f) (unread f) (cursor f))
    ret (if refill then ok slice else slice)

private def consume := fn (api "consume") [obj,obj] obj do
  let f ← save (state (p 0))
  let size ← save (unbox (p 1))
  let count := E.mux (scalar (p 1) &&& size.le (unread f)) size (unread f)
  set64 f 24 (cursor f + count)
  ret unit

/-- A fixed scratch buffer bounds memory independently of the length
of the input and the capacities of both optional adapters. -/
private def copyLoop := helper "vs_file_copy" [filePtr,filePtr,rw,.i64] obj do
  let count ← save (.stack 8)
  put count 0
  whileE (.const .bit 1) do
    let size ← save (read (p 0) (p 2) (p 3))
    whenE (size.ne interrupted) do
      rejectError size
      whenE (size.eq 0) do
        let n ← save (count.get 0)
        reject (n.le (IR.n Exact.maxImmediate)) (ok (.box n))
        ret (ok (.call "lean_big_usize_to_nat" [n]))
      let code ← save (complete false (p 1) (p 2) size)
      rejectError code
      put count (count.get 0 + size)
  ret (ok unit)

private def copy := fn (api "copy") [obj,obj] obj do
  let src ← save (state (p 0))
  let dst ← save (state (p 1))
  -- With no unread data, reads of at least the capacity go straight
  -- to the descriptor. Reuse that allocation as the transfer buffer.
  let reusable := reader src &&& (unread src).eq 0 &&& (capacity src).ge 65536
  reject reusable (.call "vs_file_copy" [src,dst,data src,capacity src])
  let scratch ← save (.call "malloc" [65536])
  reject scratch.isNull (error (ioError Kind.outOfMemory))
  let result ← save (.call "vs_file_copy" [src,dst,scratch,65536])
  invoke "free" [scratch]
  ret result

def transferFunctions := [
  refill,readSome,writeSome,transferAll true,transferAll false,transfer true false,
  transfer false false,transfer true true,transfer false true,view true,view false,
  fn (api "capacity") [obj] obj do ret (.box (capacity (state (p 0)))),
  consume,copyLoop,copy]

end Vastitas.Runtime.Streams.Files
