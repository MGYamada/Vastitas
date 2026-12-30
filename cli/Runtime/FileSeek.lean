import cli.Runtime.FileHandle

namespace Vastitas.Runtime.Streams.Files
open IR Exact

private def signedOffset := helper "vs_seek_signed" [obj] .i64 do
  reject (scalar (p 0)) (signed (p 0))
  ret (.call "lean_int64_of_big_int" [p 0])

/-- SeekFrom tags are Start, End, Current. POSIX uses SET, CUR, END.
A reader's logical cursor trails its OS descriptor by the unread suffix. -/
private def reposition := helper "vs_seek" [filePtr,.i64,.i64,.bit] obj do
  let f := p 0
  let pos := p 1
  let origin := p 2
  let query := p 3
  let code ← save (flush f)
  rejectError code
  let rest ← save (.mux (reader f) (unread f) 0)
  let correction ← save (.mux (origin.eq 2 &&& query.negated) rest 0)
  -- Detect signed subtraction below i64::MIN without wrapping into a
  -- positive displacement that could accidentally extend the file.
  reject ((pos+9223372036854775808).lt correction) (error (osError 22))
  let whence := E.mux (origin.eq 0) 0 (.mux (origin.eq 2) 1 2)
  let offset ← save (.call "lseek" [fd f,pos-correction,whence.low])
  reject (failed offset) (error (osError (errnoCode (← targetHost))))
  whenE query do
    reject (offset.lt rest) (error (ioError Kind.invalidInput))
    ret (ok (.box (offset-rest)))
  set64 f 24 0
  set64 f 32 0
  ret (ok (.box offset))

private def seek := fn (api "seek") [obj,obj] obj do
  let f ← save (state (p 0))
  let origin ← save (.tag (p 1))
  let pos ← save (.field (p 1) false)
  whenE (origin.eq (n8 0)) do
    whenE (scalar pos).negated do
      -- The writer must deliver its prefix before any attempted seek,
      -- including one outside the range of the signed host offset.
      let code ← save (flush f)
      rejectError code
      ret (error (osError 22))
    ret (.call "vs_seek" [f,unbox pos,0,.const .bit 0])
  ret (.call "vs_seek" [f,.call "vs_seek_signed" [pos],origin.word,.const .bit 0])

private def move (relative : Bool) :=
  fn (api (if relative then "seek_relative" else "rewind")) (if relative then [obj,obj] else [obj]) obj do
    let f ← save (state (p 0))
    let offset ← save (if relative then .call "vs_seek_signed" [p 1] else 0)
    if relative then
      let pos ← save (cursor f+offset)
      whenE (reader f &&& pos.le (filled f)) do
        set64 f 24 pos
        ret (ok unit)
    let result ← save (.call "vs_seek" [f,offset,if relative then 2 else 0,.const .bit 0])
    reject ((E.tag result).ne (n8 0)) result
    drop result
    ret (ok unit)

def seekFunctions := [
  signedOffset,reposition,seek,move false,move true,
  fn (api "position") [obj] obj do
    ret (.call "vs_seek" [state (p 0),0,2,.const .bit 1])]

end Vastitas.Runtime.Streams.Files
