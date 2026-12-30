import cli.Runtime.FileTransfer

/-! Whole-file and append operations. The destination cell always owns
the allocation. Its previous length survives UTF-8 validation failure.
Use the buffered cursor for line and delimiter reads. -/
namespace Vastitas.Runtime.Streams.Files
open IR Exact

private def readChunk := helper "vs_file_chunk" [filePtr,wo,.i64,.i64] .i64 do
  let f := p 0
  let delimiter := p 3
  reject (delimiter.gt 255) (read f (p 1) (p 2))
  let available ← save (fill f)
  reject (failed available ||| available.eq 0) available
  let size ← save (.mux (available.lt (p 2)) available (p 2))
  let start ← save (cursor f)
  let src ← save (.addr (data f) start)
  let found ← save (.call "memchr" [src,delimiter.low,size])
  let n ← save (.mux found.isNull size (found.bits-src.bits+1))
  memcpy (p 1) src n
  set64 f 24 (start+n)
  ret n

private def extendFile (text : Bool) :=
  let address := if text then bytes else items
  let lengthOf := fun x => if text then stringSize x-1 else (arrayHeader x).get 0
  let room := fun x => if text then Streams.capacity x-1 else (arrayHeader x).get 8
  helper (if text then "vs_file_text" else "vs_file_bytes") [filePtr,obj,.i64] obj do
    let dst := E.refSlot (p 1)
    let original ← save (.peek dst)
    let first ← save (lengthOf original)
    let chars ← if text then save (length original) else pure 0
    let size ← save (.stack 8)
    let code ← save (.stack 8)
    put size first
    put code 1
    whileE ((code.get 0).eq 1) do
      let offset ← save (size.get 0)
      let old ← save (.peek dst)
      whenE ((room old).le offset ||| (E.rc old).ne (n32 1)) do
        whenE (offset.ge limit) Output.terminate
        let cap ← save (.mux (offset.lt 4096) 8192 (.mux (offset.lt (limit/2)) (2*offset) limit))
        let fresh ← if text then string (cap+1) else save (byteVector cap)
        memcpy (address fresh) (address old) offset
        poke dst fresh
        drop old
      let out ← save (.peek dst)
      let start ← save (.addr (address out) offset)
      let n ← save (.call "vs_file_chunk" [p 0,start,room out-offset,p 2])
      whenE (n.ne interrupted) do
        branch (failed n ||| n.eq 0)
          (put code n)
          (do
            put size (offset+n)
            whenE ((p 2).le 255 &&& ((E.addr start (n-1)).get8 0).eq (p 2)) (put code 0))
    let dest ← save (.peek dst)
    let total ← save (size.get 0)
    let added := total-first
    if text then
      let checked ← save (.call "vs_validate_bytes" [.addr (bytes dest) first,added])
      let bad ← save ((E.tag checked).ne (n8 0))
      let count ← save (unbox (.field checked false))
      drop checked
      whenE bad do
        finishText dest first chars
        rejectError (code.get 0)
        ret (error (ioError Kind.invalidData))
      finishText dest total (chars+count)
    else finishVector dest total
    rejectError (code.get 0)
    ret (ok (.box added))

/-- A nonempty regular file can usually be read into a single allocation.
Reserve one extra byte for the EOF probe. A size is never a stopping
condition. A failed or stale hint leaves the streaming path intact. -/
private def initialSize := helper "vs_file_hint" [filePtr] .i64 do
  let apple := (← targetHost) == .darwin
  let info ← save (.stack 144)
  reject (flag (.call "fstat" [fd (p 0),info])) 8192
  let kind := info.get32 (if apple then 4 else 24) &&& 0xf000
  reject (kind.ne 0x8000) 8192
  let size ← save (info.get (if apple then 96 else 48))
  reject (size.eq 0 ||| size.gt 134217728) 8192
  ret (size+1)

private def readFile (text : Bool) :=
  fn (api (if text then "fs_read_to_string" else "fs_read")) [obj] obj do
    let opened ← save (.call "vs_file_open" [p 0,1])
    reject ((E.tag opened).ne (n8 0)) opened
    let file := E.field opened false
    let hint ← save (.call "vs_file_hint" [state file])
    let initial ← if text then string (hint+1) else save (byteVector hint)
    let dst ← save (wrap 0 initial)
    let result ← save (.call (if text then "vs_file_text" else "vs_file_bytes") [state file,dst,256])
    drop opened
    whenE ((E.tag result).ne (n8 0)) do
      drop dst
      ret result
    drop result
    -- The destination cell is already a single-field constructor tagged Ok.
    ret dst

private def writeFile := fn (api "fs_write") [obj,obj] obj do
  let opened ← save (.call "vs_file_open" [p 0,26])
  reject ((E.tag opened).ne (n8 0)) opened
  let result ← save (.call (api "write_all") [.field opened false,p 1])
  drop opened
  ret result

def readFunctions := [
  initialSize,readChunk,extendFile true,extendFile false,readFile true,readFile false,writeFile,
  fn (api "read_to_end") [obj,obj] obj do
    ret (.call "vs_file_bytes" [state (p 0),p 1,256]),
  fn (api "read_to_string") [obj,obj] obj do
    ret (.call "vs_file_text" [state (p 0),p 1,256]),
  fn (api "read_line") [obj,obj] obj do
    ret (.call "vs_file_text" [state (p 0),p 1,10]),
  fn (api "read_until") [obj,obj,obj] obj do
    ret (.call "vs_file_bytes" [state (p 0),p 2,unbox (p 1)])]

end Vastitas.Runtime.Streams.Files
