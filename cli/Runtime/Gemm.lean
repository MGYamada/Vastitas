import cli.Runtime.Storage
import cli.Runtime.Scalar
import cli.Runtime.OpenBLAS

/-! The flat checked entries and the by-value test ABI share a preflight.
No preparation or library call that can return a status follows the first
write. A view never supplies nominal or initialization evidence. -/
namespace Vastitas.Runtime.Gemm
open IR Storage

private def coefficient := helper "vg_coefficient"
    [arenaPtr,.coefficient,inputDense,.bit,.ptr .write 16] .i32 do
  let input := p 1
  let out := p 4
  let kind ← save (input.get32 0)
  let c ← View.read (p 2) true
  clear out 16
  whenE (kind.eq 0) do
    whenE (p 3) (put out (.mux (single c.scalar) 0x3f800000 0x3ff0000000000000))
    ret ok
  whenE (kind.eq 1) do
    reject ((input.get8 4).ne c.scalar) scalarError
    let re ← save (input.get 8)
    let im ← save (input.get 16)
    branch (single c.scalar) (do
      reject (re.gt maxId ||| (complex c.scalar &&& im.gt maxId)) scalarError
      put out re.low
      whenE (complex c.scalar) (put (out.atByte 4) im.low)) do
        put out re
        whenE (complex c.scalar) (put (out.atByte 8) im)
    ret ok
  reject (kind.ne 2) operation
  let cell ← save (.stack 40 .layout)
  for x in [input.get 32,1,1,1,0], i in [:5] do set64 cell (8*i) x
  let source ← checkedView (p 0) (input.get32 24).low cell
  reject (source.scalar.ne c.scalar) scalarError
  reject (source.overlap c) aliasError
  branch (single c.scalar)
    (branch (complex c.scalar) (memcpy out source.data 8) (memcpy out source.data 4))
    (branch (complex c.scalar) (memcpy out source.data 16) (memcpy out source.data 8))
  ret ok

private structure Cell where
  re : E
  im : E

private def readCell (t : Ty) (pair : Bool) (addr : E) (conj : Option E := none) : M Cell := do
  let re ← save (.load t addr)
  if !pair then return ⟨re,Scalar.zero t⟩
  let im ← save (.load t (addr.atByte t.size))
  return ⟨re,conj.elim im fun flag => .mux flag (.fneg im) im⟩

private def storeCell (t : Ty) (pair : Bool) (dst : E) (x : Cell) : M Unit := do
  put dst x.re
  if pair then put (dst.atByte t.size) x.im

private def Cell.is (x : Cell) (t : Ty) (value : E) :=
  E.bin .oeq x.re value &&& E.bin .oeq x.im (Scalar.zero t)

private def Cell.product (x y : Cell) : Cell :=
  let mul := E.bin .fmul
  ⟨.bin .fsub (mul x.re y.re) (mul x.im y.im),
   .bin .fadd (mul x.re y.im) (mul x.im y.re)⟩

private def multiply (pair : Bool) (x y : Cell) :=
  if pair then x.product y else Cell.mk (.bin .fmul x.re y.re) x.im

private def add (x y : Cell) : Cell := ⟨.bin .fadd x.re y.re,.bin .fadd x.im y.im⟩

/-- The fixed-order 1-by-k times k-by-1 kernel. Start at positive zero.
Unit coefficients preserve the operands, including NaNs and signed zeros.
Zero coefficients suppress the corresponding input loads. -/
private def dot (t : Ty) (pair : Bool) (a b c : View) (ca cb : E) (alpha beta : Cell) : M Unit := do
  let z := Scalar.zero t
  let unit := Scalar.one t
  let base ← save (.stack 16)
  clear base 16
  whenE (beta.is t z).negated do
    let old ← readCell t pair c.data
    branch (beta.is t unit) (storeCell t pair base old)
      (storeCell t pair base (multiply pair beta old))
  let initial ← readCell t pair base
  branch (alpha.is t z) (storeCell t pair c.data initial) do
    let sum ← save (.stack 16)
    clear sum 16
    let bytes := n (if pair then 2*t.size else t.size)
    let sx ← save (a.colStep * bytes)
    let sy ← save (b.rowStep * bytes)
    each a.cols fun i => do
      let x ← readCell t pair (.addr a.data (i*sx)) ca
      let y ← readCell t pair (.addr b.data (i*sy)) cb
      let prev ← readCell t pair sum
      storeCell t pair sum (add prev (multiply pair x y))
    let total ← readCell t pair sum
    let finish := fun scaled => storeCell t pair c.data (add initial scaled)
    branch (alpha.is t unit) (finish total) (finish (multiply pair alpha total))

private def transform (v : View) (pair : Bool) (conj : E) :=
  let normal := n32 111 + v.trans.low
  if pair then E.mux conj (n32 114 - v.trans.low) normal else normal

private def finish (report calls bytes : E) : M Unit := do
  whenE report.isNull.negated do
    put report calls
    set64 report 8 bytes
  ret ok

private def update (t : Ty) (pair : Bool) (a b c : View) (ca cb x y report : E) : M Unit := do
  let alpha ← readCell t pair x
  let beta ← readCell t pair y
  whenE (a.cols.eq 0 &&& beta.is t (Scalar.one t)) (finish report 0 0)
  writeBudget (p 0) c.bytes
  branch (a.cols.eq 0) (do
    -- A padded output owns only the logical cells of each column.
    let bytes := n (if pair then 2*t.size else t.size)
    branch (beta.is t (Scalar.zero t))
      (each c.cols fun j => clear (.addr c.data (j*c.ld*bytes)) (c.rows*bytes))
      (each c.cols fun j => each c.rows fun i => do
        let dst ← save (.addr c.data ((i+j*c.ld)*bytes))
        let old ← readCell t pair dst
        storeCell t pair dst (multiply pair beta old))
    invoke "vstorage_record_write" [p 0,c.bytes]
    finish report 0 c.bytes) do
      branch (c.rows.eq 1 &&& c.cols.eq 1) (dot t pair a b c ca cb alpha beta) do
        invoke (OpenBLAS.gemm t pair) [n32 102,transform a pair ca,transform b pair cb,
          c.rows.low,c.cols.low,a.cols.low,if pair then x else alpha.re,a.data,a.ld.low,
          b.data,b.ld.low,if pair then y else beta.re,c.data,c.ld.low]
      invoke "vstorage_record_write" [p 0,c.bytes]
      finish report 1 c.bytes

private def dispatch (scalar : E) (run : Ty → Bool → M Unit) :=
  let choose := fun t => branch (complex scalar) (run t true) (run t false)
  branch (single scalar) (choose .f32) (choose .f64)

private def operands : List Ty := [.i32,.layout,.i8,.i32,.layout,.i8,.i32,.layout,.i32]
private def reportTy := Ty.ptr .write 16

private def scaledAs := fn "vgemm_execute_scaled_as"
    ([arenaPtr,.i32] ++ operands ++ [.coefficient,.coefficient,reportTy]) .i32 do
  let mode := (p 10).word
  reject (mode.gt 1 ||| (p 4).word.gt 1 ||| (p 7).word.gt 1 ||| ((p 9).get8 32).ne 0 |||
    (mode.eq 0 &&& ((p 12).get32 0).ne 0)) operation
  requireOK (.call "vgemm_backend_check" [])
  let a ← View.read (← prepareView (p 0) (p 2) (p 3)) true
  let b ← View.read (← prepareView (p 0) (p 5) (p 6)) true
  let out ← prepareView (p 0) (p 8) (p 9)
  let c ← View.read out
  reject (a.scalar.ne c.scalar ||| b.scalar.ne c.scalar |||
    ((p 1).word.ne maxId &&& (p 1).word.ne c.scalar)) scalarError
  reject (a.cols.ne b.rows ||| a.rows.ne c.rows ||| b.cols.ne c.cols) shapeError
  reject (a.overlap c ||| b.overlap c) aliasError
  let x ← save (.stack 16)
  let y ← save (.stack 16)
  requireOK (.call "vg_coefficient" [p 0,p 11,out,.const .bit 1,x])
  requireOK (.call "vg_coefficient" [p 0,p 12,out,mode.eq 1,y])
  whenE (c.bytes.eq 0) (finish (p 13) 0 0)
  dispatch c.scalar fun t pair =>
    update t pair a b c ((p 4).ne (n8 0)) ((p 7).ne (n8 0)) x y (p 13)

private def execute (scaled : Bool) :=
  let name := if scaled then "vgemm_execute_scaled" else "vgemm_execute"
  let extra := if scaled then [Ty.coefficient,.coefficient] else []
  fn name ([arenaPtr] ++ operands ++ extra ++ [reportTy]) .i32 do
    let args := [p 0,maxId.low] ++ (List.range 9).map (fun i => p (i+1))
    if scaled then
      ret (.call "vgemm_execute_scaled_as" (args ++ [p 10,p 11,p 12]))
    else
      let defaults ← save (.stack 40 .coefficient)
      clear defaults 40
      ret (.call "vgemm_execute_scaled_as" (args ++ [defaults,defaults,p 10]))

private def diagonalPair := fn "vgemm_diagonal_pair"
    [arenaPtr,.i32,.layout,.i32,.layout,.i32,.layout,.i32,.layout,.diagonal,.i8,.i8,reportTy] .i32 do
  let trans := (p 2).get8 32
  reject ((p 10).word.gt 1 ||| (p 11).word.gt 1 ||| trans.gt 1 |||
    ((p 6).get8 32).ne 0 ||| ((p 8).get8 32).ne 0) operation
  requireOK (.call "vgemm_backend_check" [])
  let row ← save (.stack 40 .layout)
  memcpy row (p 2) 32
  set64 row 32 (trans ^^^ 1)
  let a ← View.read (← prepareView (p 0) (p 1) row) true
  let src ← prepareView (p 0) (p 3) (p 4)
  let original ← View.read src true
  let c ← checkedView (p 0) (p 5) (p 6)
  let dst ← prepareView (p 0) (p 7) (p 8)
  let b ← View.read dst
  reject (a.scalar.ne c.scalar ||| b.scalar.ne c.scalar ||| original.scalar.ne c.scalar) scalarError
  reject (a.rows.ne 1 ||| b.cols.ne 1 ||| original.cols.ne 1 ||| a.cols.ne b.rows |||
    original.rows.ne b.rows ||| c.rows.ne 1 ||| c.cols.ne 1) shapeError
  reject (b.id.eq a.id ||| b.id.eq original.id ||| b.id.eq c.id |||
    a.overlap c ||| original.overlap c) aliasError
  requireOK (.call "vdiagonal_validate_for" [p 9,b.rows,b.scalar.byte])
  reject (b.bytes.gt (maxWord - c.bytes)) overflow
  writeBudget (p 0) (b.bytes+c.bytes)
  invoke "vdiagonal_weight_prepared" [src,dst,p 9,p 11]
  invoke "vstorage_record_write" [p 0,b.bytes]
  branch (b.rows.eq 0) (clear c.data c.bytes) do
    dispatch c.scalar fun t pair => do
      let z := Scalar.zero t
      dot t pair a b c ((p 10).word.ne 0) (.const .bit 0) ⟨Scalar.one t,z⟩ ⟨z,z⟩
  invoke "vstorage_record_write" [p 0,c.bytes]
  finish (p 12) (b.rows.ne 0).word c.bytes

private def makeCoefficient (i : Nat) : M E := do
  let result ← save (.stack 40 .coefficient)
  set64 result 0 (p i ||| (p (i+1) <<< 32))
  for j in [:4] do set64 result (8*(j+1)) (p (i+j+2))
  return result

def checkedGemm := fn "vq_storage_gemm" (words 34) .i32 do
  for i in [2,9,16,27,33] do refuseIf ((p i).gt maxId) handle
  refuseIf ((p 7).gt 1 ||| (p 14).gt 1 ||| (p 21).ne 0) layoutError
  for i in [1,24,30] do refuseIf ((p i).gt 3) scalarError
  refuseIf ((p 8).gt 1 ||| (p 15).gt 1 ||| (p 22).gt 1 |||
    (p 23).gt 2 ||| (p 29).gt 2) operation
  let a ← view 3
  let b ← view 10
  let c ← view 17
  let x ← makeCoefficient 23
  let y ← makeCoefficient 29
  check (.call "vgemm_execute_scaled_as" [p 0,(p 1).low,(p 2).low,a,(p 8).byte,
    (p 9).low,b,(p 15).byte,(p 16).low,c,(p 22).low,x,y,.null reportTy])

def checkedPair := fn "vq_storage_diagonal_pair" (words 27 ++ [ro,.i64,.i64]) .i32 do
  for i in [2,8,14,20] do refuseIf ((p i).gt maxId) handle
  refuseIf ((p 7).gt 1 ||| (p 13).gt 1 ||| (p 19).ne 0 ||| (p 25).ne 0 |||
    (p 26).gt 1 ||| (p 27).gt 1) operation
  refuseIf ((p 1).gt 3) scalarError
  let a ← view 3
  let b ← view 9
  let c ← view 15
  let scratch ← view 21
  let input ← save (.stack 64 .dense)
  let status ← save (.call "vstorage_prepare_dense" [p 0,(p 2).low,a,input])
  refuseIf (status.ne ok) status
  refuseIf ((input.get8 60).ne (p 1)) scalarError
  let weights ← descriptor 28
  check (.call "vgemm_diagonal_pair" [p 0,(p 2).low,a,(p 8).low,b,(p 14).low,c,
    (p 20).low,scratch,weights,(p 26).byte,(p 27).byte,.null reportTy])

def functions := OpenBLAS.functions ++ [coefficient,scaledAs,execute false,execute true,
  diagonalPair,checkedGemm,checkedPair]

end Vastitas.Runtime.Gemm
