import cli.Runtime.Exact

/-! Exact integer boundaries of the two represented real types.
The public ABI carries a register of its own width and a borrowed or
owned Lean Int. Only bitcasts cross between the integer and FP registers.
No conversion depends on a host rounding mode or a word-sized FP cast. -/
namespace Vastitas.Runtime.Conversion
open IR Exact

def imports : List Sig := [
  foreignFn "llvm.ctlz.i64" [.i64,.bit] .i64,
  foreignFn "lean_nat_shiftl" [obj,obj] obj,
  foreignFn "lean_nat_big_shiftr" [obj,obj] obj]

private def fp (wide : Bool) := if wide then Ty.f64 else Ty.f32
private def width (wide : Bool) := if wide then "64" else "32"
private def fraction (wide : Bool) : E := if wide then 52 else 23
private def bias (wide : Bool) : E := if wide then 1023 else 127
private def sign (wide : Bool) : E := if wide then 9223372036854775808 else 2147483648

/-- Add a significand that still includes its leading one. Rounding can
carry into the exponent, including at the finite/infinity boundary. -/
private def ofInt (wide : Bool) := fn (v ("f" ++ width wide ++ "_of_int")) [obj] (fp wide) do
  let frac := fraction wide
  let neg ← save ((E.call (v "int_lt") [p 0,.box 0]).ne (n32 0))
  let mask ← save (.mux neg (sign wide) 0)
  let result := fun (bits : E) =>
    ret (if wide then E.cast .bits .f64 bits else E.cast .bits .f32 bits.low)
  let finish := fun (k sig : E) => result (mask ||| (((k + (bias wide - 1)) <<< frac) + sig))
  let x ← save (.call "vs_magnitude" [p 0,.const .bit 0])
  whenE (scalar x) do
    let raw ← save (unbox x)
    whenE (raw.eq 0) (result 0)
    let k ← save (63 - E.call "llvm.ctlz.i64" [raw,.const .bit 0])
    whenE (k.le frac) (finish k (raw <<< (frac - k)))
    let shift ← save (k - frac)
    let top ← save (raw >>> shift)
    let midpoint ← save (((top <<< 1) + 1) <<< (shift - 1))
    let up := raw.gt midpoint ||| (raw.eq midpoint &&& (top &&& 1).ne 0)
    finish k (top + up.word)
  -- A heap natural has at least 64 bits. Do not allocate a mask the
  -- size of the input. Even the largest midpoint fits in 1024 bits.
  let log ← save (.call "lean_nat_log2" [x])
  let k ← save (unbox log)
  whenE ((scalar log).negated ||| k.gt (bias wide)) do
    drop log
    drop x
    result (mask ||| (((bias wide)*2+1) <<< frac))
  let shift ← save (k - frac)
  let top ← save (unbox (.call "lean_nat_big_shiftr" [x,.box shift]))
  let mid ← save (.call "lean_nat_shiftl" [.box (top*2+1), .box (shift-1)])
  let greater ← save ((E.call (v "nat_lt") [mid,x]).ne (n32 0))
  let tied ← save ((E.call (v "nat_eq") [mid,x]).ne (n32 0))
  drop mid
  drop x
  finish k (top + (greater ||| (tied &&& (top &&& 1).ne 0)).word)

/-- Nonfinite inputs map to zero. A negative finite value rounds down
by adding one to the magnitude when any fractional bit was discarded. -/
private def floorInt (wide : Bool) := fn (v ("floor_f" ++ width wide)) [fp wide] obj do
  let frac := fraction wide
  let bias := bias wide
  let raw ← save (if wide then E.cast .bits .i64 (p 0) else (E.cast .bits .i32 (p 0)).word)
  let neg ← save (raw.ge (sign wide))
  let mag ← save (raw &&& (sign wide - 1))
  let exponent ← save (mag >>> frac)
  reject ((exponent.eq (bias*2+1)) ||| mag.eq 0) (.box 0)
  whenE (exponent.lt bias) (ret (.box (.mux neg 4294967295 0)))
  let k ← save (exponent - bias)
  let leading := (1 : E) <<< frac
  let sig ← save (leading ||| (mag &&& (leading - 1)))
  whenE (k.lt frac) do
    let shift ← save (frac - k)
    let top ← save (sig >>> shift)
    let extra := (top <<< shift).ne sig
    returnInt (.mux neg (0 - top - extra.word) top)
  let shift ← save (k - frac)
  whenE (k.lt 63) do
    let value ← save (sig <<< shift)
    returnInt (.mux neg (0-value) value)
  let magnitude ← save (.call "lean_nat_shiftl" [.box sig,.box shift])
  let value ← save (.call (v "nat_to_int") [magnitude])
  drop magnitude
  whenE neg do
    let negative ← save (.call (v "int_neg") [value])
    drop value
    ret negative
  ret value

def functions := [ofInt false, ofInt true, floorInt false, floorInt true]

end Vastitas.Runtime.Conversion
