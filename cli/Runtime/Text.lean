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

def Window.data (w : Window) := E.addr (bytes w.owner) w.start

def window (x : E) : M Window := do
  let whole ← save (isString x)
  let owner ← save (.call "vs_owner" [x])
  let slice := E.payload .slice x
  -- Both the string and slice records extend through byte 31.
  return ⟨owner,← save (.mux whole 0 (slice.get 0)),
    ← save (.mux whole (stringSize owner - 1) (slice.get 8))⟩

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

private def asBytes := fn (entry "bytes_of") [obj] obj do
  let w ← window (p 0)
  let out ← save (vector (.const .bit 0) w.size)
  each w.size fun i => poke (.arraySlot out i) (.box ((E.addr w.data i).get8 0))
  put (arrayHeader out) w.size
  ret out

private def fromBytes := fn (entry "from_bytes") [obj] obj do
  let size ← save ((arrayHeader (p 0)).get 0)
  let pos ← save (.stack 8)
  let chars ← save (.stack 8)
  put pos 0
  put chars 0
  whileE ((pos.get 0).lt size) do
    let i ← save (pos.get 0)
    let lead ← save (count (item (p 0) i))
    let n ← save (width lead)
    reject (n.eq 0 ||| n.gt (size-i)) (error (.box i))
    each (n-1) fun j => do
      let b ← save (count (item (p 0) (i+1+j)))
      reject (continuation lead (j+1) b).negated (error (.box i))
    put pos (i+n)
    put chars (chars.get 0+1)
  let out ← string (size+1)
  each size fun i => put (.addr (bytes out) i) (unbox (item (p 0) i)).byte
  finishText out size (chars.get 0)
  ret (ok out)

def textFunctions := [
  helper "vs_owner" [obj] obj do
    reject (isString (p 0)) (p 0)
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
  slice,asBytes,fromBytes]

end Vastitas.Runtime.Streams
