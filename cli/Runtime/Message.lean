import cli.Runtime.Arena

/-! Bounded storage diagnostics. Decimal conversion uses the C locale's
round trip. The normalized hexadecimal spelling comes from the bits so that
subnormals, signed zeros and NaN payloads agree across both hosts. -/
namespace Vastitas.Runtime.Storage
open IR

def messageImports : List Sig := [
  { name := "snprintf", params := [wo,.i64,ro], result := .i32, variadic := true },
  foreignFn "strtod" [ro,wo] .f64, foreignFn "strtof" [ro,wo] .f32]

private def text : Ty := .record .modify .message

/-- Length equal to capacity marks a failed append. The final operation
then clears byte zero and reports failure to the caller. -/
private def append := helper "vs_append" [text,ro] .void do
  let t := p 0
  let length ← save (t.get 16)
  let cap ← save (t.get 8)
  let count ← save (.call "strlen" [p 1])
  whenE (count.ge (cap - length)) do
    set64 t 16 cap
    done
  memcpy (.addr (t.getPtr wo) length) (p 1) count
  set64 t 16 (length + count)
  done

private def add (t : E) (s : String) := invoke "vs_append" [t,.string s]

private def char := helper "vs_char" [text,.i8] .void do
  let t := p 0
  let length ← save (t.get 16)
  let cap ← save (t.get 8)
  whenE ((cap - length).le 1) do
    set64 t 16 cap
    done
  put (.addr (t.getPtr wo) length) (p 1)
  set64 t 16 (length + 1)
  done

/-- Reserve the digit range once, then write from the end using only
division by ten. The terminator remains available after every append. -/
private def decimal := helper "vs_decimal" [text,.i64] .void do
  let t := p 0
  let value ← save (.stack 8)
  let digits ← save (.stack 8)
  put value (p 1)
  put digits 1
  whileE ((value.get 0).ge 10) do
    put value (value.get 0 / 10)
    put digits (digits.get 0 + 1)
  let count ← save (digits.get 0)
  let length ← save (t.get 16)
  let cap ← save (t.get 8)
  whenE (count.ge (cap - length)) do
    set64 t 16 cap
    done
  let stop ← save (length + count)
  let dst ← save (t.getPtr wo)
  put value (p 1)
  each count fun i => do
    let x ← save (value.get 0)
    put (.addr dst (stop - 1 - i)) (48 + x % 10).byte
    put value (x / 10)
  set64 t 16 stop
  done

private def number (t bits : E) := invoke "vs_decimal" [t,bits]

private def mag (bits : E) (small : Bool) := bits &&& (if small then 2147483647 else maxInt)
private def inf (small : Bool) : E := if small then 2139095040 else 9218868437227405312
private def renderName (small : Bool) := if small then "vs_float32" else "vs_float64"

private def render (small : Bool) := helper (renderName small) [text,.i64] .void do
  let bits := p 1
  whenE ((mag bits small).eq (inf small)) do
    whenE ((bits >>> (if small then 31 else 63)).ne 0) (add (p 0) "-")
    add (p 0) "inf"
    done
  let narrow := E.cast .bits .f32 bits.low
  let value ← save (if small then .cast .double .f64 narrow else .cast .bits .f64 bits)
  let buf ← save (.stack 32)
  let print := fun (fmt : String) (args : List E) => do
    let count ← save (.call "snprintf" ([buf,32,.string fmt] ++ args))
    whenE (count.word.ge 32) do
      set64 (p 0) 16 ((p 0).get 8)
      done
  let limit := E.cast .floating .f64 1000000000000000
  whenE (E.bin .ogt value (.fneg limit) &&& E.bin .olt value limit) do
    let integer := E.cast .integer .i64 value
    whenE (.bin .oeq value (.cast .floating .f64 integer)) do
      print "%.0f" [value]
      invoke "vs_append" [p 0,buf]
      done
  each 17 fun i => do
    print "%.*g" [(i+1).low,value]
    let roundtrip := E.call (if small then "strtof" else "strtod") [buf,.null wo]
    whenE (.bin .oeq roundtrip (if small then narrow else value)) do
      invoke "vs_append" [p 0,buf]
      done
  invoke "vs_append" [p 0,buf]
  done

private def componentText := helper "vs_component" [text,.i64] .void do
  let t := p 0
  let bits := p 1
  let m ← save (mag bits false)
  let power ← save (m >>> 52)
  whenE (m.eq 0 ||| power.eq 2047) do
    add t "f64_bits("
    number t bits
    add t ")"
    whenE (m.le (inf false)) do
      add t " = "
      invoke "vs_float64" [t,bits]
    done
  add t "f64("
  whenE ((bits >>> 63).ne 0) (add t "-")
  add t "0x"
  invoke "vs_char" [t,.mux (power.eq 0) (n8 48) (n8 49)]
  let fraction ← save (m &&& 4503599627370495)
  whenE (fraction.ne 0) do
    add t "."
    each 13 fun i => do
      whenE ((fraction <<< (12 + 4*i)).ne 0) do
        let digit ← save ((fraction >>> (48 - 4*i)) &&& 15)
        invoke "vs_char" [t,(digit + .mux (digit.lt 10) 48 87).byte]
  add t "p"
  let exponent ← save (.mux (power.eq 0) 1 power)
  whenE (exponent.lt 1023) (add t "-")
  number t (.mux (exponent.lt 1023) (1023-exponent) (exponent-1023))
  add t ") = "
  invoke "vs_float64" [t,bits]
  add t " [bits "
  number t bits
  add t "]"
  done

private def payloadText := helper "vs_payload" [text,.i64,.ptr .read 16] .void do
  let t := p 0
  let pair := complex (p 1)
  let re ← save ((p 2).get 0)
  let im := (p 2).get 8
  whenE (single (p 1)) do
    branch pair (add t "complex32_bits(") (add t "f32_bits(")
    number t re
    whenE pair do
      add t ", "
      number t im
    add t ")"
    whenE ((mag re true).gt (inf true)) done
    whenE pair do
      whenE ((mag im true).gt (inf true)) done
    add t " = "
    whenE pair (add t "(")
    invoke "vs_float32" [t,re]
    whenE pair do
      add t ", "
      invoke "vs_float32" [t,im]
      add t ")"
    done
  whenE pair (add t "complex(")
  invoke "vs_component" [t,re]
  whenE pair do
    add t ", "
    invoke "vs_component" [t,im]
    add t ")"
  done

private def message := fn "vstorage_expect_message" [wo,.i64,.i64,.i64,.i8,.ptr .read 16,.ptr .read 16] .i64 do
  reject ((p 0).isNull ||| (p 1).eq 0 ||| (p 5).isNull ||| (p 6).isNull ||| (p 4).word.gt 3) 0
  let t ← save (.stack 24 .message)
  put t (p 0)
  set64 t 8 (p 1)
  set64 t 16 0
  add t "E_NATIVE_EXPECT: stored bit pattern differs at cell ("
  number t (p 2)
  add t ", "
  number t (p 3)
  add t "): holds "
  invoke "vs_payload" [t,(p 4).word,p 5]
  add t "; expected "
  invoke "vs_payload" [t,(p 4).word,p 6]
  let length ← save (t.get 16)
  whenE (length.ge (p 1)) do
    put (p 0) (n8 0)
    ret 0
  put (.addr (p 0) length) (n8 0)
  ret length

def messageFunctions := [append,char,decimal,render true,render false,componentText,payloadText,message]

end Vastitas.Runtime.Storage
