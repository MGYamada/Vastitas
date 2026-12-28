import cli.Runtime.Arena

/-! Real and complex diagonal kernels. The weight bytes are immutable,
little-endian and possibly unaligned. Each element uses the precision of
the destination, with multiplication before division in an adjoint. -/
namespace Vastitas.Runtime.Storage
open IR

private def bitsAt (data i : E) := E.load .i64 (.addr data (i * 8))

private def validate := fn "vdiagonal_validate_for" [.diagonal,.i64,.i8] .i32 do
  let scalar ← save (p 2).word
  reject (scalar.gt 3) scalarError
  let uniform ← save ((p 0).get8 16)
  let bytes ← save ((p 0).get 8)
  let data ← save ((p 0).getPtr ro)
  reject (uniform.gt 1 ||| (bytes % 8).ne 0) operation
  let count ← save (bytes / 8)
  reject (E.mux (uniform.eq 1) (count.ne 1) (count.ne (p 1) ||| count.gt 4096) |||
    (count.ne 0 &&& data.isNull)) shapeError
  let largest ← save (E.mux (single scalar) 1047 1076 <<< 52)
  each count fun i => do
    let bits ← save (bitsAt data i)
    let exponent ← save ((bits >>> 52) &&& 2047)
    let fraction ← save (bits &&& 4503599627370495)
    reject (exponent.lt 1023 ||| (bits &&& maxInt).gt largest) operation
    -- Shift only in the interval [0,52].
    branch (exponent.le 1075)
      (reject ((fraction &&& ((1 <<< (1075 - exponent)) - 1)).ne 0) operation)
      (reject (fraction.ne 0) operation)
  ret ok

private def validate64 := fn "vdiagonal_validate" [.diagonal,.i64] .i32 do
  ret (.call "vdiagonal_validate_for" [p 0,p 1,n8 0])

private def entry := fn "vdiagonal_entry" [.diagonal,.i64] .f64 do
  let index := E.mux (((p 0).get8 16).ne 0) 0 (p 1)
  ret (.cast .bits .f64 (bitsAt ((p 0).getPtr ro) index))

private def overlaps := fn "vdiagonal_overlaps" [inputDense,inputDense] .i32 do
  let a ← View.read (p 0) true
  let b ← View.read (p 1) true
  ret (.cast .zero .i32 (a.overlap b))

private def weight (single : Bool) (data i : E) : E :=
  let value := E.cast .bits .f64 (bitsAt data i)
  if single then .cast .single .f32 value else value

private def transform (ty : Ty) (src dst scale conjugate : E) (divisor : Option E)
    (pair : Bool) : M Unit := do
  let value := fun x =>
    let y := E.bin .fmul x scale
    divisor.elim y (E.bin .fdiv y ·)
  let re ← save (.load ty src)
  if pair then
    -- Read both components before either store. This keeps a whole complex
    -- element available for packed arithmetic without a noalias promise.
    let im ← save (.load ty (src.atByte ty.size))
    put dst (value re)
    put (dst.atByte ty.size) (value (.mux conjugate (.fneg im) im))
  else
    put dst (value re)

/-- Specialize on component width, complex representation and uniformity
before entering the element loop. -/
private def dispatch (a : View) (diag : E) (body : Ty → Bool → Bool → M Unit) : M Unit := do
  let run := fun (ty : Ty) (pair : Bool) =>
    branch ((diag.get8 16).ne 0) (body ty pair true) (body ty pair false)
  let choose := fun ty => branch (complex a.scalar) (run ty true) (run ty false)
  branch (single a.scalar) (choose .f32) (choose .f64)

/-- In a uniformly weighted complex column both components have the
same factor and optional divisor. A 128-bit operation takes one complex Double or two
complex Floats, with an ordinary scalar tail for an odd number of rows.
The sign mask changes only the imaginary lanes on our little-endian ABIs.
Neither a packed input view nor alignment beyond one byte is required. -/
private def complexColumn (ty : Ty) (rows src dst stride scale conjugate : E)
    (divisor : Option E) : M Unit := do
  let narrow := ty == .f32
  let lanes := if narrow then Ty.f32x4 else Ty.f64x2
  -- With binary32 each word holds a real and an imaginary component.
  -- With binary64 only the second word is imaginary.
  let sign := n (2^63)
  let mask ← save (.mux conjugate (.join64 (if narrow then sign else 0) sign) (.join64 0 0))
  let count ← if narrow then save (rows / 2) else pure rows
  each count fun k => do
    let bits ← if narrow then do
      let left ← save (.addr src (k * 2 * stride))
      save (.join64 (left.get 0) ((E.addr left stride).get 0))
    else save (.load .i64x2 (.addr src (k * stride)))
    let value := E.cast .bits lanes (bits ^^^ mask)
    let scaled := E.bin .fmul value (.splat scale)
    put (.addr dst (k * 16)) (divisor.elim scaled fun d => .bin .fdiv scaled (.splat d))
  if narrow then
    whenE ((rows &&& 1).ne 0) do
      let last ← save (rows - 1)
      transform ty (.addr src (last * stride)) (.addr dst (last * 8)) scale conjugate divisor true

private def weightPrepared := fn "vdiagonal_weight_prepared" [inputDense,dense,.diagonal,.i8] .void do
  let a ← View.read (p 0) true
  let b ← View.read (p 1)
  whenE (a.rows.eq 0) done
  let data ← save ((p 2).getPtr ro)
  let conjugate ← save ((p 3).ne (n8 0))
  dispatch a (p 2) fun ty pair uniform => do
    let w := n (ty.size * (if pair then 2 else 1))
    let fixed ← if uniform then save (weight (ty == .f32) data 0) else pure 0
    let scaleColumn := fun step =>
      if uniform && pair then
        complexColumn ty a.rows a.data b.data step fixed conjugate none
      else
        each a.rows fun i => do
          let scale ← if uniform then pure fixed else save (weight (ty == .f32) data i)
          let src ← save (.addr a.data (i * step))
          let dst ← save (.addr b.data (i * w))
          transform ty src dst scale conjugate none pair
    -- A padded column still has unit stride. Keep that stride constant
    -- in the loop so LLVM can vectorize without a noalias assumption.
    branch (a.trans.eq 0) (scaleColumn w) (scaleColumn (a.ld * w))
  done

private def operands (conjugate : E) : M (E × E × View × View) := do
  reject (conjugate.word.gt 1 ||| ((p 4).get8 32).ne 0) operation
  let src ← prepareView (p 0) (p 1) (p 2)
  let dst ← prepareView (p 0) (p 3) (p 4)
  let a ← View.read src true
  let b ← View.read dst
  reject (a.scalar.ne b.scalar) scalarError
  reject (a.overlap b) aliasError
  return (src,dst,a,b)

private def scale := fn "vdiagonal_scale" [arenaPtr,.i32,.layout,.i32,.layout,.diagonal,.i8] .i32 do
  let (src,dst,a,b) ← operands (p 6)
  reject (a.cols.ne 1 ||| b.cols.ne 1 ||| a.rows.ne b.rows) shapeError
  requireOK (.call "vdiagonal_validate_for" [p 5,a.rows,a.scalar.byte])
  writeBudget (p 0) b.bytes
  invoke "vdiagonal_weight_prepared" [src,dst,p 5,p 6]
  written (p 0) b.bytes

private def adjoint := fn "vdiagonal_adjoint"
    [arenaPtr,.i32,.layout,.i32,.layout,.diagonal,.diagonal,.i8] .i32 do
  let (_,_,a,b) ← operands (p 7)
  reject (a.cols.ne b.rows ||| a.rows.ne b.cols) shapeError
  requireOK (.call "vdiagonal_validate_for" [p 5,a.cols,a.scalar.byte])
  requireOK (.call "vdiagonal_validate_for" [p 6,a.rows,a.scalar.byte])
  writeBudget (p 0) b.bytes
  reject (b.bytes.eq 0) ok
  let source ← save ((p 5).getPtr ro)
  let target ← save ((p 6).getPtr ro)
  let targetStep ← save (.mux (((p 6).get8 16).ne 0) 0 1)
  let conjugate ← save ((p 7).ne (n8 0))
  dispatch a (p 5) fun ty pair uniform => do
    let w := n (ty.size * (if pair then 2 else 1))
    let row ← save (a.rowStep * w)
    let col ← save (a.colStep * w)
    let fixed ← if uniform then save (weight (ty == .f32) source 0) else pure 0
    each b.cols fun j => do
      let factor ← save (weight (ty == .f32) target (j * targetStep))
      let src ← save (.addr a.data (j * row))
      let dst ← save (.addr b.data (j * b.ld * w))
      if uniform && pair then
        complexColumn ty b.rows src dst col factor conjugate (some fixed)
      else
        each b.rows fun i => do
          let divisor ← if uniform then pure fixed else save (weight (ty == .f32) source i)
          transform ty (.addr src (i * col)) (.addr dst (i * w)) factor conjugate (some divisor) pair
  written (p 0) b.bytes

def diagonalFunctions := [validate,validate64,entry,overlaps,weightPrepared,scale,adjoint]

end Vastitas.Runtime.Storage
