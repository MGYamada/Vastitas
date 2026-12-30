import cli.Runtime.Values

/-! A slice retains one original string. Every offset is a byte offset.
The standard input decoder and from_bytes share the UTF-8 range checks. -/
namespace Vastitas.Runtime.Streams
open IR Exact

def header (s : E) := E.payload .text s
def bytes (s : E) := E.payload .stringData s
def stringSize (s : E) := (header s).get 0
def capacity (s : E) := (header s).get 8
def length (s : E) := (header s).get 16
def isString (s : E) := (E.tag s).eq (n8 249)
def string (cap : E) : M E := do
  whenE (cap.gt (invalid - 32)) Output.terminate
  let s ← save (.call "lean_alloc_object" [32+cap])
  initHeap s (n8 249) 0
  put (header s) 1
  set64 (header s) 8 cap
  set64 (header s) 16 0
  return s

def finishText (s size chars : E) : M Unit := do
  put (.addr (bytes s) size) (n8 0)
  put (header s) (size+1)
  set64 (header s) 16 chars

def between (x lo hi : E) := x.ge lo &&& x.le hi
def width (x : E) := E.mux (x.lt 128) 1
  (.mux (between x 0xc2 0xf4) (.mux (x.lt 0xe0) 2 (.mux (x.lt 0xf0) 3 4)) 0)

def continuation (lead i b : E) :=
  between b 0x80 0xbf &&& (i.ne 1 |||
    ((lead.ne 0xe0 ||| b.ge 0xa0) &&& (lead.ne 0xed ||| b.le 0x9f) &&&
     (lead.ne 0xf0 ||| b.ge 0x90) &&& (lead.ne 0xf4 ||| b.le 0x8f)))

structure Window where
  owner : E
  start : E
  size : E

def Window.data (w : Window) :=
  E.addr (.mux (isString w.owner) (bytes w.owner) (items w.owner)) w.start

def window (x : E) : M Window := do
  let text ← save (isString x)
  let whole ← save (text ||| (E.tag x).eq (n8 248))
  let owner ← save (.call "vs_owner" [x])
  let slice := E.payload .slice x
  -- Whole strings, packed bytes and slices all extend through byte 31.
  return ⟨owner,← save (.mux whole 0 (slice.get 0)),
    ← save (.mux whole (stringSize owner - text.word) (slice.get 8))⟩

private def boundary := helper "vs_boundary" [ro,.i64,.i64] .bit do
  reject ((p 2).ge (p 1)) ((p 2).eq (p 1))
  ret ((((E.addr (p 0) (p 2)).get8 0) &&& 0xc0).ne 0x80)

private def valid (w : Window) (i : E) := E.call "vs_boundary" [w.data,w.size,i]

private def slice := fn (entry "slice") [obj,obj,obj] obj do
  let w ← window (p 0)
  let i ← save (count (p 1))
  let j ← save (count (p 2))
  reject (i.gt j ||| (valid w i).negated ||| (valid w j).negated) unit
  whenE (i.eq 0 &&& j.eq w.size) do
    keep (p 0)
    ret (wrap 1 (p 0))
  let result ← small 32 (n8 0) 1
  keep w.owner
  poke (.refSlot result) w.owner
  put (.payload .slice result) (w.start+i)
  set64 (.payload .slice result) 8 (j-i)
  ret (wrap 1 result)

private def subBytes := fn (entry "sub_bytes") [obj,obj,obj] obj do
  let w ← window (p 0)
  let lo ← save (count (p 1))
  let hi ← save (.call "vs_upper" [p 2,w.size])
  whenE (lo.gt hi ||| hi.gt w.size) Output.terminate
  let result ← small 32 (n8 0) 1
  keep w.owner
  poke (.refSlot result) w.owner
  put (.payload .slice result) (w.start+lo)
  set64 (.payload .slice result) 8 (hi-lo)
  ret result

/-- Validate a contiguous, initialized byte interval. On failure report
the start of the first ill-formed code point, including an incomplete tail. -/
private def validate := helper "vs_validate_bytes" [ro,.i64] obj do
  let size := p 1
  let pos ← save (.stack 8)
  let chars ← save (.stack 8)
  put pos 0
  put chars 0
  whileE ((pos.get 0).lt size) do
    let i ← save (pos.get 0)
    let lead ← save ((E.addr (p 0) i).get8 0)
    let n ← save (width lead)
    reject (n.eq 0 ||| n.gt (size-i)) (error (.box i))
    each (n-1) fun j => do
      let b ← save ((E.addr (p 0) (i+1+j)).get8 0)
      reject (continuation lead (j+1) b).negated (error (.box i))
    put pos (i+n)
    put chars (chars.get 0+1)
  ret (ok (.box (chars.get 0)))

private def decode := helper "vs_decode_bytes" [ro,.i64] obj do
  let checked ← save (.call "vs_validate_bytes" [p 0,p 1])
  reject ((E.tag checked).ne (n8 0)) checked
  let chars ← save (unbox (.field checked false))
  drop checked
  ret (ok (.call "lean_mk_string_unchecked" [p 0,p 1,chars]))

def textFunctions := [
  validate, decode, subBytes,
  fn (entry "as_text") [obj] obj do
    let w ← window (p 0)
    let checked ← save (.call "vs_validate_bytes" [w.data,w.size])
    let bad ← save ((E.tag checked).ne (n8 0))
    drop checked
    reject bad unit
    keep (p 0)
    ret (wrap 1 (p 0)),
  helper "vs_upper" [obj,.i64] .i64 do
    reject (p 0).isNull (p 1)
    ret (count (p 0)),
  fn (entry "bytes_of") [obj] obj do
    keep (p 0)
    ret (p 0),
  fn (entry "copy_bytes") [obj] obj do
    let w ← window (p 0)
    let out ← save (byteVector w.size)
    memcpy (items out) w.data w.size
    finishVector out w.size
    ret out,
  fn (entry "byte_at") [obj,obj] obj do
    let w ← window (p 0)
    let i ← save (count (p 1))
    reject (i.ge w.size) unit
    ret (wrap 1 (.box ((E.addr w.data i).get8 0))),
  fn (entry "from_bytes") [obj] obj do
    let w ← window (p 0)
    ret (.call "vs_decode_bytes" [w.data,w.size]),
  helper "vs_owner" [obj] obj do
    reject (isString (p 0) ||| (E.tag (p 0)).eq (n8 248)) (p 0)
    ret (.field (p 0) false),
  fn (entry "text") [ro,.i64,.i64] obj do
    ret (.call "lean_mk_string_unchecked" [p 0,p 1,p 2]),
  fn (entry "equal") [obj,obj] obj do
    let x ← window (p 0)
    let y ← window (p 1)
    reject (x.size.ne y.size) unit
    ret (boolVal ((E.call "memcmp" [x.data,y.data,x.size]).eq (n32 0))),
  fn (entry "bytes") [obj] obj do ret (.box (← window (p 0)).size),
  fn (entry "scalars") [obj] obj do
    reject (isString (p 0)) (.box (length (p 0)))
    let w ← window (p 0)
    let chars ← save (.stack 8)
    put chars 0
    each w.size fun i => put chars (chars.get 0 + (valid w i).word)
    ret (.box (chars.get 0)),
  boundary,
  fn (entry "boundary") [obj,obj] obj do ret (boolVal (valid (← window (p 0)) (count (p 1)))),
  slice]

end Vastitas.Runtime.Streams
