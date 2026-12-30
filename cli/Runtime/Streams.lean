import cli.Runtime.Input
import cli.Runtime.FileSeek
import cli.Runtime.FileRead

/-! Fallible StdIO. A failed ordering flush remains a stdout error until
the next stdout operation. Never retry the delivered part of a write. -/
namespace Vastitas.Runtime.Streams
open IR Exact

private def used := E.stream .used
private def pending := E.stream .buffer
private def deferred := E.stream .deferred
private def terminal := E.stream .terminal
private def channel := E.stream .channel
private def failed := E.stream .writeError
private def drain := E.call "vs_drain" []

private def emitBytes := helper "vs_emit" [ro,.i64] .void do
  let size := p 1
  whenE ((failed.get 0).ne 0 ||| size.eq 0) done
  let direct := fun fd => put failed (E.call "vs_write" [n32 fd,p 0,size]).word
  whenE ((channel.get 0).eq 2) do
    direct 2
    done
  whenE (size.gt (65536-used.get 0) ||| (deferred.get 0).ne 0) do
    let code ← save drain
    whenE (flag code) do
      put failed code.word
      done
  whenE (size.gt 65536) do
    direct 1
    done
  let pos ← save (used.get 0)
  memcpy (.addr pending pos) (p 0) size
  put used (pos+size)
  done

private def send (src size : E) := invoke "vs_emit" [src,size]
private def literal (s : String) := send (.string s) (n s.utf8ByteSize)
private def text (s : E) : M Unit := do
  let w ← window s
  send w.data w.size

/-- Pad from a fixed literal in blocks, including the last partial block. -/
private def pad := helper "vs_pad" [ro,.i64] .void do
  let left ← save (.stack 8)
  put left (p 1)
  whileE ((left.get 0).ne 0 &&& (failed.get 0).eq 0) do
    let size ← save (.mux ((left.get 0).lt 1024) (left.get 0) 1024)
    send (p 0) size
    put left (left.get 0-size)
  done

private def format := helper "vs_format" [rw,.i64,obj,.bit,.bit,.i64] .void do
  let pos ← save (.stack 8)
  put pos (p 1)
  let magnitude ← save .slot
  poke magnitude (p 2)
  let binary := p 4
  let base := E.mux binary 2 10
  let radix := E.box (.mux binary 1073741824 1000000000)
  let part ← save (.stack 8)
  let digit : M Unit := do
    let x ← save (part.get 0)
    Output.push (p 0) pos (48 + x%base).byte
    put part (x/base)
  whileE (scalar (.peek magnitude)).negated do
    let big ← save (.peek magnitude)
    let rem ← save (.call "lean_nat_big_mod" [big,radix])
    put part (unbox rem)
    drop rem
    poke magnitude (.call "lean_nat_big_div" [big,radix])
    drop big
    each (.mux binary 30 9) fun _ => digit
  put part (unbox (.peek magnitude))
  digit
  whileE ((part.get 0).ne 0) digit
  let size ← save (p 1-pos.get 0)
  whenE (p 3) (literal "-")
  let width := size+(p 3).word
  whenE ((p 5).gt width) do
    invoke "vs_pad" [.string (String.ofList (List.replicate 1024 '0')),p 5-width]
  send (.addr (p 0) (pos.get 0)) size
  done

private def number := helper "vs_number" [obj,.bit,.bit,.i64] .void do
  let mag ← save (.call "vs_magnitude" [p 0,p 1])
  let negative ← save ((p 1).negated &&& flag (.call (v "int_lt") [p 0,unit]))
  let sendNumber := fun buf size => invoke "vs_format" [buf,size,mag,negative,p 2,p 3]
  whenE (scalar mag).negated do
    let log ← save (.call "lean_nat_log2" [mag])
    whenE (scalar log).negated Output.terminate
    let bits := unbox log+1
    let size ← save (.mux (p 2) bits (bits/3+1))
    whenE (size.gt 512) do
      let data ← save (.call "malloc" [size])
      whenE data.isNull Output.terminate
      sendNumber data size
      invoke "free" [data]
      done
  sendNumber (.stack 512) 512
  done

private def field := fn (entry "field") [obj,.i32,.i32,.i32] .void do
  whenE ((failed.get 0).ne 0) done
  let x := p 0
  let tag := (p 1).word
  whenE (tag.le 1) do
    invoke "vs_number" [x,tag.eq 1,flag (p 2),(p 3).word]
    done
  whenE (tag.eq 2) do
    branch (x.eq unit) (literal "false") (literal "true")
    done
  whenE (tag.eq 3) do
    literal "()"
    done
  whenE (tag.eq 4) do
    text x
    done
  whenE (tag.le 6) do
    let part := fun second => invoke "vs_number" [.field x second,tag.eq 6,.const .bit 0,0]
    literal "("
    part false
    literal ", "
    part true
    literal ")"
    done
  whenE (tag.gt 8) Output.terminate
  let hex := fun (bits : E) (digits : Nat) => do
    let buf ← save (.stack (digits+2))
    put buf (n8 48)
    put (buf.atByte 1) (n8 120)
    for i in [:digits] do
      let d ← save ((bits >>> n (4*i)) &&& 15)
      put (buf.atByte (digits+1-i)) (d + E.mux (d.lt 10) 48 87).byte
    send buf (n (digits+2))
  branch (tag.eq 7) (hex (unbox x) 8) (hex (.load .i64 (.payload .word x)) 16)
  done

private def outputFunctions := [Output.writeBytes,Output.drain,emitBytes,pad,format,number,field,
  fn (entry "start") [] .void do
    discard <| save (.call "signal" [n32 13,unit])
    put terminal ((E.call "isatty" [n32 1]).eq (n32 1)).word
    done,
  fn (entry "begin") [] .void do
    put channel 1
    put failed (deferred.get 0)
    put deferred 0
    done,
  fn (entry "literal") [ro,.i64] .void do
    send (p 0) (p 1)
    done,
  fn (entry "flush") [] obj do
    let code ← save drain
    reject (flag code) (fault 5 code.word)
    ret (ok unit),
  fn (entry "end") [] obj do
    literal "\n"
    whenE ((failed.get 0).eq 0 &&& (terminal.get 0).ne 0) (put failed drain.word)
    reject ((failed.get 0).ne 0) (fault 5 (failed.get 0))
    ret (ok unit),
  fn (entry "show") [obj,obj,.i32] obj do
    whenE ((deferred.get 0).eq 0) (put deferred drain.word)
    put channel 2
    put failed 0
    text (p 1)
    literal " = "
    invoke (entry "field") [p 0,p 2,n32 0,n32 0]
    literal "\n"
    reject ((failed.get 0).ne 0) (fault 5 (failed.get 0))
    keep (p 0)
    ret (ok (p 0)),
  fn (entry "finish") [obj] .i32 do
    let status ← save (.call (v "exit_status") [p 0])
    whenE token.isNull.negated do
      drop token
      poke (.stream .token) unit
    let code ← save drain
    ret (.mux (flag code &&& (flag status).negated) (n32 1) status)]

def imports (host : Host) : List Sig := Output.imports host ++ Files.imports ++ [
  foreignFn "read" [.i32,wo,.i64] .i64,foreignFn "memcmp" [ro,ro,.i64] .i32,
  foreignFn "llvm.memmove.p0.p0.i64" [rw,ro,.i64,.bit] .void,
  foreignFn "lean_mk_string_unchecked" [ro,.i64,.i64] obj,
  foreignFn "lean_alloc_object" [.i64] obj,foreignFn "lean_array_push" [obj,obj] obj]

def functions := valueFunctions ++ textFunctions ++ errorFunctions ++ Files.handleFunctions ++
  Files.transferFunctions ++ Files.seekFunctions ++ Files.readFunctions ++ inputFunctions ++ outputFunctions

end Vastitas.Runtime.Streams
