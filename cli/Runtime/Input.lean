import cli.Runtime.Text

/-! Buffered single-threaded input. A partial scalar survives short reads.
A read error is sticky. A malformed token consumes through its next
separator before a subsequent operation can commit another token. -/
namespace Vastitas.Runtime.Streams
open IR Exact

private def input := E.stream .input
private def cursor := E.stream .cursor
private def available := E.stream .available
private def position := E.stream .position
private def ended := E.stream .ended
private def readError := E.stream .readError
private def skipping := E.stream .skipping
def token := E.peek (.stream .token)
private def atInput (i : E) := (E.addr input i).get8 0
private def look (n : E) := E.call "vs_look" [n]
private def eof := error unit

private def refill := helper "vs_look" [.i64] .bit do
  let err := Output.errno (← targetHost)
  whileE ((available.get 0 - cursor.get 0).lt (p 0)) do
    reject ((ended.get 0 ||| readError.get 0).ne 0) (.const .bit 0)
    let rest ← save (available.get 0 - cursor.get 0)
    whenE (rest.ne 0) do
      invoke "llvm.memmove.p0.p0.i64" [input,.addr input (cursor.get 0),rest,.const .bit 0]
    put cursor 0
    put available rest
    let got ← save (.call "read" [n32 0,.addr input rest,65536-rest])
    branch (.bin .slt got 0) (do
      let code ← save ((E.call err []).get32 0)
      whenE (code.ne 4) (put readError code)) do
        whenE (got.eq 0) (put ended 1)
        put available (rest+got)
  ret (.const .bit 1)

private def asciiSpace (c : E) := between c 9 13 ||| c.eq 32
private def white (c : E) :=
  [0x85,0xa0,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000].foldl
    (fun acc code => acc ||| c.eq code) (asciiSpace c ||| between c 0x2000 0x200a)

/-- High word is the width. A zero width leaves every continuation byte
available to the scanner, including a possible separator. -/
private def decode := helper "vs_decode" [] .i64 do
  let lead ← save (atInput (cursor.get 0))
  let size ← save (width lead)
  reject (size.le 1) ((size <<< 32) ||| lead)
  let code ← save (.stack 8)
  put code (lead &&& (127 >>> size))
  each (size-1) fun i => do
    reject (look (i+2)).negated 0
    let b ← save (atInput (cursor.get 0+i+1))
    reject (continuation lead (i+1) b).negated 0
    put code ((code.get 0 <<< 6) ||| (b &&& 63))
  ret ((size <<< 32) ||| code.get 0)

private def reserve := helper "vs_reserve_token" [.i64,.i64] .void do
  let used := p 0
  whenE (used.gt (invalid - 33 - p 1)) Output.terminate
  let needed ← save (used+p 1+1)
  let old ← save token
  whenE old.isNull.negated do
    whenE ((E.rc old).eq (n32 1) &&& needed.le (capacity old)) done
  let cap ← save (.stack 8)
  put cap 64
  whileE ((cap.get 0).lt needed &&& (cap.get 0).le (invalid/2)) (put cap (cap.get 0*2))
  let result ← string (.mux ((cap.get 0).lt needed) needed (cap.get 0))
  whenE (used.ne 0) (memcpy (bytes result) (bytes old) used)
  whenE old.isNull.negated (drop old)
  poke (.stream .token) result
  done

private def next := helper "vs_next" [.ptr .write 8] obj do
  let size ← save (.stack 8)
  let chars ← save (.stack 8)
  put size 0
  put chars 0
  put (p 0) 0
  let commit : M Unit := do
    finishText token (size.get 0) (chars.get 0)
    put (p 0) 1
    ret unit
  whileE (look 1) do
    let info ← save (.call "vs_decode" [])
    reject ((readError.get 0).ne 0) (fault 4 (readError.get 0))
    let n ← save (info >>> 32)
    let start ← save (cursor.get 0)
    let pos ← save (position.get 0)
    branch (n.eq 0) (do
      put cursor (start+1)
      put position (pos+1)
      whenE ((skipping.get 0).eq 0) do
        put skipping 1
        ret (error (wrap 1 (.call "vs_nat" [pos])))) do
      put cursor (start+n)
      put position (pos+n)
      branch (white info.low.word) (do
        put skipping 0
        whenE ((size.get 0).ne 0) commit) do
          whenE ((skipping.get 0).eq 0) do
            let used ← save (size.get 0)
            invoke "vs_reserve_token" [used,n]
            memcpy (.addr (bytes token) used) (.addr input start) n
            put size (used+n)
            put chars (chars.get 0+1)
  reject ((readError.get 0).ne 0) (fault 4 (readError.get 0))
  reject ((size.get 0).eq 0) unit
  commit

private def readToken := fn (entry "token") [.i32,obj] obj do
  let found ← save (.stack 8)
  let failure ← save (.call "vs_next" [found])
  reject (failure.ne unit) failure
  whenE ((found.get 0).eq 0) do
    branch (flag (p 0)) (ret (ok unit)) (ret eof)
  let success := fun x => branch (flag (p 0)) (ret (ok (wrap 1 x))) (ret (ok x))
  let value ← save token
  whenE (p 1).isNull do
    keep value
    success value
  let size ← save (stringSize value)
  let old ← save (.field (p 1) false)
  branch ((E.rc old).eq (n32 1) &&& (capacity old).ge size) (do
    memcpy (bytes old) (bytes value) size
    put (header old) size
    set64 (header old) 16 (length value)) do
      poke (.refSlot (p 1)) (.call "lean_mk_string_unchecked" [bytes value,size-1,length value])
      drop old
  success unit

/-- A complete ASCII decimal followed by an ASCII separator. On a miss
the Unicode scanner still sees every byte, including an invalid suffix.
The cursor never advances until the terminator has been inspected. -/
private def compact := helper "vs_compact" [.ptr .write 8] .bit do
  let miss := E.const .bit 0
  reject ((skipping.get 0 ||| readError.get 0).ne 0) miss
  whenE ((cursor.get 0).eq (available.get 0)) (reject (look 1).negated miss)
  let atPos ← save (.stack 8)
  let endPos ← save (available.get 0)
  put atPos (cursor.get 0)
  let current := atInput (atPos.get 0)
  let inRange := (atPos.get 0).lt endPos
  -- Test the bound before the load, even at the end of the 64 KiB window.
  let scanning ← save (.stack 8)
  put scanning 1
  whileE (inRange &&& (scanning.get 0).ne 0) do
    branch (asciiSpace current) (put atPos (atPos.get 0+1)) (put scanning 0)
  reject inRange.negated miss
  let minus ← save (current.eq 45)
  let start ← save (atPos.get 0+minus.word)
  put atPos start
  let magnitude ← save (.stack 8)
  put magnitude 0
  whileE inRange do
    let d ← save (current-48)
    whenE (d.gt 9) do
      let stop ← save (atPos.get 0)
      reject (stop.eq start ||| (asciiSpace current).negated) miss
      put position (position.get 0 + stop + 1 - cursor.get 0)
      put cursor (stop+1)
      put (p 0) (.mux minus (0-magnitude.get 0) (magnitude.get 0))
      ret (.const .bit 1)
    reject ((atPos.get 0-start).ge 18) miss
    put magnitude (magnitude.get 0*10+d)
    put atPos (atPos.get 0+1)
  ret miss

/-- On success the bounded path writes one word without boxing. The
unbounded path returns an owned Int. The second word indicates success. -/
private def decimal := helper "vs_decimal" [.bit,.ptr .modify 16] obj do
  let out := p 1
  set64 out 8 0
  let success : M Unit := do
    set64 out 8 1
    reject (p 0) unit
    ret (asInt (out.get 0))
  whenE (.call "vs_compact" [out]) success
  let failure ← save (.call "vs_next" [out])
  reject (failure.ne unit) failure
  reject ((out.get 0).eq 0) eof
  let text ← save (bytes token)
  let size ← save (stringSize token-1)
  let minus ← save ((text.get8 0).eq 45)
  let start := minus.word
  let malformed := error (.box 2)
  reject (start.eq size) malformed
  let magnitude ← save (.stack 8)
  let overflow ← save (.stack 8)
  put magnitude 0
  put overflow 0
  each (size-start) fun i => do
    let digit ← save ((E.addr text (start+i)).get8 0 - 48)
    reject (digit.gt 9) malformed
    let x ← save (magnitude.get 0)
    whenE (x.gt ((9223372036854775807+start-digit)/10)) (put overflow 1)
    put magnitude (10*x+digit)
  whenE ((overflow.get 0).ne 0) do
    reject (p 0) rangeError
    let i ← save (.stack 8)
    put i start
    whileE (((E.addr text (i.get 0)).get8 0).eq 48) (put i (i.get 0+1))
    let big ← save (.call "lean_cstr_to_int" [.addr text (i.get 0)])
    set64 out 8 1
    reject minus.negated big
    let negative ← save (.call (v "int_neg") [big])
    drop big
    ret negative
  put out (.mux minus (0-magnitude.get 0) (magnitude.get 0))
  success

private def readVector := fn (entry "read_vec") [.i32,obj] obj do
  let size ← save (count (p 1))
  reject (size.eq invalid) rangeError
  let bounded ← save (flag (p 0))
  let cell ← save (.stack 16)
  let owner ← save .slot
  poke owner (vector bounded (.mux (size.lt 4096) size 4096))
  each size fun i => do
    let x ← save (.call "vs_decimal" [bounded,cell])
    let data ← save (.peek owner)
    whenE ((cell.get 8).eq 0) do
      drop data
      ret x
    branch bounded (do
      whenE (i.eq ((arrayHeader data).get 8)) do
        let grown ← save (vector bounded (.mux ((4*i).lt size) (4*i) size))
        memcpy (items grown) (items data) (8*i)
        drop data
        poke owner grown
      put (.addr (items (.peek owner)) (8*i)) (cell.get 0)) do
        poke owner (.call "lean_array_push" [data,x])
  let result ← save (.peek owner)
  whenE bounded (put (arrayHeader result) size)
  ret (ok result)

def inputFunctions := [refill,decode,reserve,next,readToken,compact,decimal,readVector,
  helper "vs_nat" [.i64] obj do
    reject ((p 0).le (n maxImmediate)) (.box (p 0))
    ret (.call "lean_big_usize_to_nat" [p 0]),
  fn (entry "read") [.i32] obj do
    let cell ← save (.stack 16)
    let x ← save (.call "vs_decimal" [flag (p 0),cell])
    reject ((cell.get 8).eq 0) x
    reject (flag (p 0)) (ok (asInt (cell.get 0)))
    ret (ok x)]

end Vastitas.Runtime.Streams
