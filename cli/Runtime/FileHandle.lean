import cli.Runtime.IOError

/-! A File owns one descriptor. Moving it into a reader or writer changes
the mode of the same state. The external object owns the state and one
packed buffer. A byte view keeps the allocation alive independently,
without extending the lifetime of the descriptor. -/
namespace Vastitas.Runtime.Streams.Files
open IR Exact

def api (name : String) := entry ("file_" ++ name)
def state (x : E) := E.fileState x
def storage (f : E) := f.getPtr obj
def data (f : E) := items (storage f)
def fd (f : E) := (f.get 8).low
def capacity (f : E) := f.get 16
def cursor (f : E) := f.get 24
def filled (f : E) := f.get 32
def mode (f : E) := f.get 40
def reader (f : E) := (mode f).eq 1
def writer (f : E) := (mode f).eq 2
def unread (f : E) := filled f - cursor f
def failed (x : E) := E.bin .slt x 0
def interrupted : E := 0 - 4

/-- Inner loops use a signed byte count. Negative OS codes and library
kinds occupy disjoint ranges. Only public operations allocate Results. -/
def failure (kind : Nat) : E := 0 - n (2^32 + kind)
def toError (code : E) := E.call "vs_file_error" [code]
def rejectError (code : E) := reject (failed code) (error (toError code))

private def buildError := helper "vs_file_error" [.i64] obj do
  let cause ← save (0 - p 0)
  reject (cause.ge 4294967296) (wrap 7 (.box (cause - 4294967296)))
  ret (osError cause)

/-- Pass a mode argument through the variadic ABI on both targets.
An OS failure is captured before releasing any temporary path storage. -/
private def openFd := helper "vs_open_fd" [ro,.i32] .i64 do
  let host ← targetHost
  whileE (.const .bit 1) do
    let result ← save (.call "open" [p 0,p 1,n32 438])
    reject (result.ne (n32 0xffffffff)) result.word
    let err ← save (errnoCode host)
    reject (err.ne 4) (0-err)
  ret (0-5)

private def openFile := helper "vs_file_open" [obj,.i64] obj do
  let darwin := (← targetHost) == .darwin
  let option := fun bit => ((p 1) &&& n bit).ne 0
  let read ← save (option 1)
  let append ← save (option 4)
  let write ← save (option 2 ||| append)
  let truncate ← save (option 8)
  let create ← save (option 16)
  let exclusive ← save (option 32)
  let invalidMode := (write.negated &&& (read.negated ||| create ||| exclusive ||| truncate)) |||
    (append &&& truncate &&& exclusive.negated)
  let w ← window (p 0)
  reject (E.call "memchr" [w.data,n32 0,w.size]).isNull.negated (error (ioError Kind.invalidInput))
  reject invalidMode (error (osError 22))
  let bits := fun (test : E) (apple linux : Nat) => E.mux test (n (if darwin then apple else linux)) 0
  let access := E.mux write (.mux read 2 1) 0
  let flags ← save (access ||| bits append 8 1024 ||| bits (create ||| exclusive) 512 64 |||
    bits (truncate &&& exclusive.negated) 1024 512 ||| bits exclusive 2048 128 |||
    n (if darwin then 0x1000000 else 0x80000))
  let desc ← save (.stack 8)
  -- Whole strings and packed vectors already reserve a trailing zero.
  -- A view may end on a nonzero byte or at the very end of a native buffer.
  branch ((E.tag (p 0)).eq (n8 0))
    (do
      let path ← save (.call "malloc" [w.size+1])
      reject path.isNull (error (ioError Kind.outOfMemory))
      memcpy path w.data w.size
      put (.addr path w.size) (n8 0)
      put desc (.call "vs_open_fd" [path,flags.low])
      invoke "free" [path])
    (put desc (.call "vs_open_fd" [w.data,flags.low]))
  let handle ← save (desc.get 0)
  rejectError handle
  let f ← save .fileAlloc
  whenE f.isNull do
    discard <| save (.call "close" [handle.low])
    ret (error (ioError Kind.outOfMemory))
  put f unit
  set64 f 8 handle
  for offset in [16,24,32,40] do set64 f offset 0
  ret (ok (.fileObject f))

def raw (reading : Bool) (f ptr len : E) :=
  E.call (if reading then "vs_file_raw_read" else "vs_file_raw_write") [f,ptr,len]

private def rawTransfer (reading : Bool) :=
  let name := if reading then "read" else "write"
  helper ("vs_file_raw_" ++ name) [filePtr,if reading then wo else ro,.i64] .i64 do
    let host ← targetHost
    let size ← save (Output.transferSize host (p 2))
    let result ← save (.call name [fd (p 0),p 1,size])
    reject (failed result) (0 - errnoCode host)
    ret result

def flush (f : E) := E.call "vs_file_flush" [f]

/-- Commit only the delivered prefix. A failed flush leaves exactly the
unwritten suffix available for retry or IntoInnerError recovery. -/
private def drain := helper "vs_file_flush" [filePtr] .i64 do
  let f := p 0
  reject (writer f).negated 0
  let len ← save (cursor f)
  let off ← save (.stack 8)
  put off 0
  whileE ((off.get 0).lt len) do
    let start ← save (off.get 0)
    let remaining := len - start
    let sent ← save (raw false f (.addr (data f) start) remaining)
    whenE (sent.ne interrupted) do
      whenE (failed sent ||| sent.eq 0) do
        whenE (start.ne 0) do
          invoke "llvm.memmove.p0.p0.i64" [data f,.addr (data f) start,remaining,.const .bit 0]
        set64 f 24 remaining
        ret (.mux (sent.eq 0) (failure Kind.writeZero) sent)
      put off (start+sent)
  set64 f 24 0
  ret 0

private def finalize := helper "vs_file_finalize" [filePtr] .void do
  let f := p 0
  discard <| save (flush f)
  -- A failed close can already have released the descriptor number.
  discard <| save (.call "close" [fd f])
  drop (storage f)
  invoke "free" [f]
  done

private def setFlag := fn (api "option") [obj,obj,obj] obj do
  let current ← save (unbox (.field (p 0) false))
  let bit := unbox (p 1)
  let flags := E.mux ((p 2).eq unit) (current &&& (bit ^^^ invalid)) (current ||| bit)
  poke (.refSlot (p 0)) (.box flags)
  keep (p 0)
  ret (p 0)

private def buffer (reading : Bool) :=
  fn (api (if reading then "reader" else "writer")) [obj,obj] obj do
    let f ← save (state (p 1))
    whenE (scalar (p 0)).negated stopSize
    let cap ← save (unbox (p 0))
    put f (byteVector cap)
    set64 f 16 cap
    set64 f 40 (if reading then 1 else 2)
    keep (p 1)
    ret (p 1)

private def unwrap (reading : Bool) :=
  fn (api (if reading then "inner_reader" else "inner_writer")) [obj] obj do
    let f ← save (state (p 0))
    keep (p 0)
    unless reading do
      let code ← save (flush f)
      reject (failed code) (error (.pair (p 0) (toError code)))
    drop (storage f)
    put f unit
    for offset in [16,24,32,40] do set64 f offset 0
    ret (if reading then p 0 else ok (p 0))

def handleFunctions := [
  buildError,openFd,openFile,rawTransfer true,rawTransfer false,drain,finalize,
  helper "vs_file_visit" [filePtr,obj] .void do
    let buf ← save (storage (p 0))
    whenE (scalar buf).negated do
      keep (p 1)
      keep buf
      let result ← save (.call "lean_apply_1" [p 1,buf])
      drop result
    done,
  fn (api "options") [obj] obj do ret (wrap 0 (p 0)),
  setFlag,
  fn (api "open") [obj,obj] obj do
    ret (.call "vs_file_open" [p 1,unbox (.field (p 0) false)]),
  buffer true,buffer false,unwrap true,unwrap false,
  fn (api "inner_error") [obj] obj do
    let detail ← save (.field (p 0) true)
    keep detail
    ret detail,
  fn (api "recover_writer") [obj] obj do
    let file ← save (.field (p 0) false)
    keep file
    ret file,
  fn (entry "inner_failure") [obj] obj do
    ret (error (.call (api "inner_error") [.field (p 0) false])),
  fn (api "flush") [obj] obj do
    let code ← save (flush (state (p 0)))
    rejectError code
    ret (ok unit)]

def imports : List Sig := [
  ⟨"open", .i32, [ro,.i32], true⟩,
  foreignFn "close" [.i32] .i32,
  foreignFn "lean_apply_1" [obj,obj] obj,
  foreignFn "fstat" [.i32,.ptr .write 144] .i32,
  foreignFn "lseek" [.i32,.i64,.i32] .i64,
  foreignFn "memchr" [ro,.i32,.i64] ro]

end Vastitas.Runtime.Streams.Files
