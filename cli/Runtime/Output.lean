import cli.Runtime.Exact

/-! Indexed output. A bounded stdout buffer preserves line ordering.
A failed flush before a label belongs to stdout until its next operation
or the exit barrier. Only the fallback for a long line allocates. -/
namespace Vastitas.Runtime.Output
open IR Exact

def errno (host : Host) := if host == .darwin then "__error" else "__errno_location"

def imports (host : Host) : List Sig := [
  foreignFn (errno host) [] (.ptr .read 4), foreignFn "isatty" [.i32] .i32,
  -- Both the signal handler and SIG_IGN have the opaque pointer ABI.
  foreignFn "signal" [.i32,obj] obj, foreignFn "_Exit" [.i32] .void]

private def used := E.stream .used
private def pending := E.stream .buffer
private def terminal := E.stream .terminal
private def deferred := E.stream .deferred

def terminate : M Unit := do
  invoke "_Exit" [n32 1]
  unreachableCode

/-- macOS rejects a transfer above INT_MAX bytes, and Linux shortens it.
Every caller already continues after a short count. -/
def transferSize (host : Host) (size : E) : E :=
  if host == .darwin then .mux (size.gt 2147483647) 2147483647 size else size

def writeBytes := helper "vs_write" [.i32,ro,.i64] .i32 do
  let off ← save (.stack 8)
  put off 0
  let host ← targetHost
  let err := errno host
  whileE ((off.get 0).lt (p 2)) do
    let start ← save (off.get 0)
    let size ← save (transferSize host (p 2 - start))
    let sent ← save (.call "write" [p 0,.addr (p 1) start,size])
    reject (sent.eq 0) (n32 5)
    branch (.bin .slt sent 0)
      (do
        let code ← save ((E.call err []).get32 0)
        reject (code.ne 4) code.low)
      (put off (start + sent))
  ret (n32 0)

def drain := helper "vs_drain" [] .i32 do
  whenE ((deferred.get 0).ne 0) do
    let code ← save (deferred.get 0)
    put deferred 0
    ret code.low
  let length ← save (used.get 0)
  put used 0
  ret (.call "vs_write" [n32 1,pending,length])

private def finish := fn (v "output_finish") [.i32] .i32 do
  let code ← save (.call "vs_drain" [])
  ret (.mux ((p 0).eq (n32 0) &&& code.ne (n32 0)) (n32 1) (p 0))

private def checkIO (result : E) : M Unit := whenE (result.ne (n32 0)) terminate

private def buffered := helper "vs_buffer_line" [ro,.i64] .void do
  let size := p 1
  whenE ((deferred.get 0).ne 0 ||| size.gt (65536 - used.get 0)) do
    checkIO (.call "vs_drain" [])
  whenE (size.gt 65536) do
    checkIO (.call "vs_write" [n32 1,p 0,size])
    done
  let off ← save (used.get 0)
  memcpy (.addr pending off) (p 0) size
  put used (off + size)
  whenE ((terminal.get 0).eq 2) (checkIO (.call "vs_drain" []))
  done

private def width := helper "vs_width" [obj,.bit] .i64 do
  reject (scalar (p 0)) 21
  let n ← save (.call "vs_magnitude" [p 0,p 1])
  let log ← save (.call "lean_nat_log2" [n])
  drop n
  whenE (scalar log).negated terminate
  ret (unbox log / 3 + 2)

/-- Write from right to left. Every decrement is guarded, including the
three bytes of the label separator. -/
def push (buf cursor value : E) : M Unit := do
  let endPos ← save (cursor.get 0)
  whenE (endPos.eq 0) terminate
  let start ← save (endPos-1)
  put cursor start
  put (.addr buf start) value

private def digits := helper "vs_digits" [wo,.ptr .modify 8,obj,.bit] .void do
  let number := p 2
  let natural := p 3
  let buf := p 0
  let pos := p 1
  let magnitude ← save .slot
  poke magnitude (.call "vs_magnitude" [number,natural])
  let decimal ← save (.stack 8)
  let digit : M Unit := do
    let x ← save (decimal.get 0)
    push buf pos (48 + x % 10).byte
    put decimal (x / 10)
  whileE (scalar (.peek magnitude)).negated do
    let big ← save (.peek magnitude)
    let base := E.box 1000000000
    let remainder ← save (.call "lean_nat_big_mod" [big,base])
    put decimal (unbox remainder)
    drop remainder
    poke magnitude (.call "lean_nat_big_div" [big,base])
    drop big
    each 9 fun _ => digit
  put decimal (unbox (.peek magnitude))
  digit
  whileE ((decimal.get 0).ne 0) digit
  whenE natural.negated do
    whenE ((E.call (v "int_lt") [number,.box 0]).ne (n32 0)) (push buf pos (n8 45))
  done

private def size := helper "vs_line_size" [.i32,obj] .i64 do
  let tag := p 0
  let value := p 1
  reject (tag.le (n32 1)) (8 + E.call "vs_width" [value,tag.eq (n32 1)])
  whenE (tag.eq (n32 4) ||| tag.eq (n32 5)) do
    let natural := tag.eq (n32 5)
    let a ← save (.call "vs_width" [.field value false,natural])
    let b ← save (.call "vs_width" [.field value true,natural])
    ret (8+a+b)
  reject (tag.ge (n32 7)) 24
  ret 8

private def sendLine := helper "vs_line" [rw,.i64,.bit,.i32,obj,.i64] .void do
  let buf := p 0
  let pos ← save (.stack 8)
  put pos (p 1)
  let err := p 2
  let tag := p 3
  let value := p 4
  let char := fun (c : Char) => push buf pos (n8 c.toNat)
  let text := fun (s : String) => do
    for c in s.toList.reverse do char c
  let number := fun x t => invoke "vs_digits" [buf,pos,x,tag.eq (n32 t)]
  char '\n'
  whenE (tag.le (n32 1)) (number value 1)
  whenE (tag.eq (n32 2)) do
    branch ((p 5).eq 0) (text "false") (text "true")
  whenE (tag.eq (n32 3)) (text "()")
  whenE (tag.ge (n32 7)) do
    each (.mux (tag.eq (n32 7)) 8 16) fun i => do
      let digit ← save (((p 5) >>> (4 * i)) &&& 15)
      push buf pos (digit + E.mux (digit.lt 10) 48 87).byte
    text "0x"
  whenE (tag.eq (n32 4) ||| tag.eq (n32 5)) do
    char ')'
    number (.field value true) 5
    text ", "
    number (.field value false) 5
    char '('
  whenE err (text " = ")
  let start ← save (pos.get 0)
  let bytes := p 1 - start
  branch err
    (checkIO (.call "vs_write" [n32 2,.addr buf start,bytes]))
    (invoke "vs_buffer_line" [.addr buf start,bytes])
  done

private def printLine := helper "vs_print" [ro,.i64,.i32,obj,.i64] .void do
  whenE ((terminal.get 0).eq 0) do
    discard <| save (.call "signal" [n32 13,.box 0])
    put terminal (.mux ((E.call "isatty" [n32 1]).eq (n32 1)) 2 1)
  let label ← save (p 0).isNull.negated
  whenE label do
    whenE ((deferred.get 0).eq 0) do put deferred (E.call "vs_drain" []).word
    checkIO (.call "vs_write" [n32 2,p 0,p 1])
  let needed ← save (.call "vs_line_size" [p 2,p 3])
  let send := fun buf cap => invoke "vs_line" [buf,cap,label,p 2,p 3,p 4]
  branch (needed.le 2478) (send (.stack 2478) 2478) do
    let buf ← save (.call "malloc" [needed])
    whenE buf.isNull do
      discard <| save (.call "vs_drain" [])
      terminate
    send buf needed
    invoke "free" [buf]
  done

private def printValue := fn (v "print") [ro,.i64,.i32,obj,.i32] .void do
  invoke "vs_print" [p 0,p 1,p 2,p 3,(p 4).word]
  done

private def printReal (wide : Bool) :=
  fn (v (if wide then "print_f64" else "print_f32")) [ro,.i64,if wide then .f64 else .f32] .void do
    let bits := if wide then E.cast .bits .i64 (p 2) else (E.cast .bits .i32 (p 2)).word
    invoke "vs_print" [p 0,p 1,n32 (if wide then 8 else 7),.box 0,bits]
    done

def functions := [writeBytes,drain,finish,buffered,width,digits,size,sendLine,printLine,
  printValue,printReal false,printReal true]

end Vastitas.Runtime.Output
