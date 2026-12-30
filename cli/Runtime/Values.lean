import cli.Runtime.Output

/-! The hosted entry is single threaded. Calls borrow arguments unless
they consume an array builder. Constructor fields own their references. -/
namespace Vastitas.Runtime.Streams
open IR Exact

def entry (name : String) := v ("io_" ++ name)
def unit := E.box 0
def flag (x : E) := x.ne (n32 0)
def boolVal (test : E) := E.box test.word
def small (size : Nat) (tag : E := n8 0) (refs := 0) : M E := do
  let result ← save (.call "lean_alloc_small_object_core" [n32 size])
  initHeap result tag refs
  return result

private def box := helper "vs_box" [.i8,obj] obj do
  let out ← small 16 (p 0) 1
  poke (.refSlot out) (p 1)
  ret out

def wrap (tag : Nat) (value : E) := E.call "vs_box" [n8 tag,value]
def ok := wrap 0
def error := wrap 1
def fault (tag : Nat) (code : E) := error (wrap tag (.box code))
def rangeError := error (.box 3)

private def basic := [
  box,
  fn (entry "box") [.i32,obj] obj do
    keep (p 1)
    ret (.call "vs_box" [(p 0).byte,p 1]),
  fn (entry "get") [obj] obj do
    let child ← save (.field (p 0) false)
    keep child
    ret child,
  fn (entry "take") [obj] obj do
    let child ← save (.field (p 0) false)
    poke (.refSlot (p 0)) unit
    ret child,
  fn (entry "set") [obj,obj] obj do
    let old ← save (.field (p 0) false)
    keep (p 1)
    poke (.refSlot (p 0)) (p 1)
    drop old
    ret unit,
  fn (entry "peek") [obj] obj do ret (.field (p 0) false),
  fn (entry "scalar") [.i32] obj do ret (.box (p 0).word),
  fn (entry "tag") [obj] .i32 do
    reject (scalar (p 0)) (unbox (p 0)).low
    ret (.cast .zero .i32 (.tag (p 0))),
  fn (entry "not") [obj] obj do ret (boolVal ((p 0).eq unit)),
  fn (entry "equal_bool") [obj,obj] obj do ret (boolVal ((p 0).eq (p 1))),
  fn (entry "make") [.step,obj] obj do
    let result ← small 24 (n8 0) 1
    keep (p 1)
    poke (.refSlot result) (p 1)
    setStep result (p 0)
    ret result,
  fn (entry "run") [obj] obj do
    let step ← save (.actionStep (p 0))
    let arg ← save (.field (p 0) false)
    whenE step.isNull do
      poke (.refSlot (p 0)) unit
      ret arg
    ret (.runStep step arg)]

private def floats (t : Ty) :=
  let suffix := toString (8*t.size)
  let kind := if t == .i32 then Payload.word else Payload.complex
  [fn (entry ("f" ++ suffix)) [t] obj do
     if t == .i32 then ret (.box (p 0).word) else
       let out ← small 16
       put (.payload .word out) (p 0)
       ret out,
   fn (entry ("bits" ++ suffix)) [obj] t do
     if t == .i32 then ret (unbox (p 0)).low else ret (.load .i64 (.payload .word (p 0))),
   fn (entry ("z" ++ suffix)) [t,t] obj do
     let out ← small (8+2*t.size)
     let data := E.payload kind out
     put data (p 0)
     put (data.atByte t.size) (p 1)
     ret out,
   fn (entry ("part" ++ suffix)) [obj,.i32] t do
     let data := E.payload kind (p 0)
     branch (flag (p 1)) (ret (.load t (data.atByte t.size))) (ret (.load t data))]

def limit : E := n ((2^64-1-24)/8)
def invalid : E := n (2^64-1)
def count (x : E) := E.call "vs_count" [x]
def asInt (x : E) := E.call "vs_int" [x]
def vector (bounded capacity : E) := E.call "vs_vector" [bounded,capacity]
def arrayHeader (x : E) := E.payload .vector x
def items (x : E) := E.payload .scalarData x
def item (x i : E) := E.peek (.arraySlot x i)

/-- The failure sentinel exceeds the capacity of every LP64 array. -/
private def countOf := helper "vs_count" [obj] .i64 do
  let x := p 0
  whenE (scalar x) do
    let i ← save (signed x)
    ret (.mux (i.le limit) i invalid)
  reject (flag (.call (v "int_lt") [x,unit])) invalid
  let natural ← save (.call "vs_magnitude" [x,.const .bit 0])
  let fits ← save (scalar natural &&& (unbox natural).le limit)
  let size ← save (unbox natural)
  drop natural
  ret (.mux fits size invalid)

/-- Stop on an invalid size or range. Deliver the buffered lines first and
name the cause, so the status differs visibly from a reported failure. A
fault on either stream leaves the status at 1. -/
private def stopWith := helper "vs_stop" [ro,.i64] .void do
  discard <| save (.call "signal" [n32 13,unit])
  discard <| save (.call "vs_drain" [])
  discard <| save (.call "vs_write" [n32 2,p 0,p 1])
  Output.terminate

private def halt (message : String) : M Unit := do
  let line := message ++ "\n"
  invoke "vs_stop" [.string line,n line.utf8ByteSize]
  unreachableCode

def stopSize := halt "E_RUNTIME_EXTENT: vector size is out of range"
def stopRange := halt "E_RUNTIME_RANGE: byte slice range is out of bounds"
private def stopMemory := halt "E_RUNTIME_MEMORY: no memory for a vector or a string"

/-- `lean_alloc_object` ends the process on a failure, and the buffered lines
are lost. It takes its memory from `mi_malloc`, as `lean.h` does. Do the same,
but test the result here (#1303). -/
private def object := helper "vs_object" [.i64] obj do
  let out ← save (.call "mi_malloc" [p 0])
  whenE out.isNull stopMemory
  clearSize out
  ret out

/-- Memory for a vector or a string of `size` bytes with its header. -/
def allocate (size : E) := E.call "vs_object" [size]

/-- A packed U8 owner has the pinned scalar-array header and one trailing
zero outside the logical length. Reserve at least 32 bytes for the common
view decoder. No element is a reference counted object. -/
def byteVector (cap : E) := E.call "vs_byte_vector" [cap]

def finishVector (v size : E) : M Unit := do
  put (.addr (items v) size) (n8 0)
  put (arrayHeader v) size

private def packed := helper "vs_byte_vector" [.i64] obj do
  whenE ((p 0).gt limit) stopSize
  let out ← save (allocate (24 + .mux ((p 0).lt 7) 8 (p 0+1)))
  initHeap out (n8 248) 1
  set64 (arrayHeader out) 8 (p 0)
  finishVector out 0
  ret out

private def arrays := [
  stopWith,object,packed,
  countOf,helper "vs_int" [.i64] obj (returnInt (p 0)),
  helper "vs_vector" [.bit,.i64] obj do
    whenE ((p 1).gt limit) stopSize
    let out ← save (allocate (24+8*p 1))
    branch (p 0) (initHeap out (n8 248) 8) (initHeap out (n8 246) 0)
    put (arrayHeader out) 0
    set64 (arrayHeader out) 8 (p 1)
    ret out,
  fn (entry "vector") [.i32,.i32] obj do
    reject ((p 0).eq (n32 2)) (byteVector (p 1).word)
    ret (vector (flag (p 0)) (p 1).word),
  fn (entry "byte_capacity") [obj] obj do
    whenE (scalar (p 0)).negated stopSize
    ret (byteVector (unbox (p 0))),
  fn (entry "filled") [obj,obj] obj do
    let size ← save (count (p 1))
    let out ← save (byteVector size)
    invoke "llvm.memset.p0.i64" [items out, (unbox (p 0)).byte, size, .const .bit 0]
    finishVector out size
    ret out,
  fn (entry "push") [obj,obj,.i32] obj do
    whenE ((E.tag (p 0)).ne (n8 248)) do
      keep (p 1)
      ret (.call "lean_array_push" [p 0,p 1])
    let i ← save ((arrayHeader (p 0)).get 0)
    whenE (i.ge ((arrayHeader (p 0)).get 8)) Output.terminate
    whenE ((p 2).eq (n32 2)) do
      put (.addr (items (p 0)) i) (unbox (p 1)).byte
      finishVector (p 0) (i+1)
      ret (p 0)
    let dst := E.addr (items (p 0)) (8*i)
    branch (scalar (p 1)) (put dst (signed (p 1))) (put dst (.call "lean_int64_of_big_int" [p 1]))
    put (arrayHeader (p 0)) (i+1)
    ret (p 0),
  fn (entry "length") [obj] obj do ret (.box ((arrayHeader (p 0)).get 0)),
  fn (entry "at") [obj,obj] obj do
    let i ← save (count (p 1))
    reject (i.ge ((arrayHeader (p 0)).get 0)) unit
    whenE ((E.tag (p 0)).eq (n8 248)) do
      ret (wrap 1 (asInt (.load .i64 (.addr (items (p 0)) (8*i)))))
    let x ← save (item (p 0) i)
    keep x
    ret (wrap 1 x)]

def valueFunctions := basic ++ floats .i32 ++ floats .i64 ++ arrays

end Vastitas.Runtime.Streams
