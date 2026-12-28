import cli.Runtime.Cells

/-! Explicit rank-three transfers. Bounds and accounting precede the first
copy, including when the two descriptors belong to one allocation. -/
namespace Vastitas.Runtime.Storage
open IR

private def rectangles : M (View × View) := do
  let a ← checkedView (p 0) (p 1) (p 2)
  let b ← checkedView (p 0) (p 3) (p 4)
  reject (a.trans.ne 0 ||| b.trans.ne 0) operation
  reject ((p 5).gt maxDim ||| (p 6).gt maxDim ||| (p 7).gt maxDim) layoutError
  return (a,b)

private def before (a b : View) : M Unit := do
  reject (a.scalar.ne b.scalar) scalarError
  reject (a.bytes.eq 0) ok
  reject (a.overlap b) aliasError
  writeBudget (p 0) b.bytes true

private def rankThree : List Ty := [arenaPtr,.i32,.layout,.i32,.layout,.i64,.i64,.i64]

private def pack := fn "vstorage_pack3" rankThree .i32 do
  let (a,b) ← rectangles
  let i := p 5
  let k := p 6
  let j := p 7
  reject (a.rows.ne i ||| a.cols.ne (k*j) ||| b.rows.ne (i*j) ||| b.cols.ne k) shapeError
  before a b
  let w ← save (width a.scalar)
  let block ← save (i*w)
  let step ← save (a.ld * w)
  invoke "vs_blocks" [a.data,b.data,j,k,k * step,step,block,b.ld * w,block]
  written (p 0) b.bytes true

private structure Axes where
  x : E
  y : E
  z : E

private def Axes.pick (d : Axes) (i : E) := E.mux (i.eq 0) d.x (.mux (i.eq 1) d.y d.z)

private structure Grouping where
  axes : Axes
  splitOne : E
  rows : E
  cols : E

private def decode (dims : Axes) (code : E) : M Grouping := do
  reject (code.ge 54) operation
  let x ← save (code % 3)
  let y ← save (code / 3 % 3)
  let z ← save (code / 9 % 3)
  reject (x.eq y ||| x.eq z ||| y.eq z) operation
  let splitOne ← save (code.lt 27)
  let m ← save (dims.pick y)
  let rows ← save (dims.pick x * .mux splitOne 1 m)
  let cols ← save (dims.pick z * .mux splitOne m 1)
  return ⟨⟨x,y,z⟩,splitOne,rows,cols⟩

private def strides (dims : Axes) (g : Grouping) (ld w : E) : M Axes := do
  let mid ← save (.mux g.splitOne (ld * w) (dims.pick g.axes.x * w))
  let slow ← save (.mux g.splitOne (dims.pick g.axes.y * ld * w) (ld * w))
  let stride := fun (i : E) => save (.mux (g.axes.x.eq i) w (.mux (g.axes.y.eq i) mid slow))
  return ⟨← stride 0, ← stride 1, ← stride 2⟩

/-- Small known-size blocks allow the backend to inline the memcpy.
Only the common contiguous axis can be collapsed. -/
private def blocks := helper "vs_blocks" [ro,wo,.i64,.i64,.i64,.i64,.i64,.i64,.i64] .void do
  let transfer := fun size => each (p 3) fun z => each (p 2) fun y =>
    memcpy (.addr (p 1) (y*p 6 + z*p 7)) (.addr (p 0) (y*p 4 + z*p 5)) size
  for size in [4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64] do
    whenE ((p 8).eq (n size)) do
      transfer (n size)
      done
  transfer (p 8)
  done

private def regroup := fn "vstorage_regroup3" (rankThree ++ [.i64,.i64]) .i32 do
  let (a,b) ← rectangles
  let d : Axes := ⟨p 5,p 6,p 7⟩
  let src ← decode d (p 8)
  let dst ← decode d (p 9)
  let w ← save (width a.scalar)
  whenE (d.z.ne 0) do
    reject ((d.x*d.y).gt (maxInt / w / d.z)) overflow
  reject (a.rows.ne src.rows ||| a.cols.ne src.cols ||| b.rows.ne dst.rows |||
    b.cols.ne dst.cols) shapeError
  before a b
  let u ← strides d src a.ld w
  let v ← strides d dst b.ld w
  let ⟨fast,mid,slow⟩ := src.axes
  let span ← save (d.pick fast)
  branch (span.gt 1 &&& (u.pick fast).eq w &&& (v.pick fast).eq w)
    (invoke "vs_blocks" [a.data,b.data,d.pick mid,d.pick slow,u.pick mid,u.pick slow,
      v.pick mid,v.pick slow,span * w]) do
    -- Traverse in destination order on the scalar path. A strided read
    -- can then feed a contiguous run of writes even for a permutation.
    let ⟨i,j,k⟩ := dst.axes
    let fromX ← save (u.pick i)
    let fromY ← save (u.pick j)
    let fromZ ← save (u.pick k)
    let toY ← save (v.pick j)
    let toZ ← save (v.pick k)
    let rows ← save (d.pick i)
    let cols ← save (d.pick j)
    let depth ← save (d.pick k)
    byWidth w fun size => do
      let transfer := fun count =>
        each depth fun z => each cols fun y => each count fun x =>
          memcpy (.addr b.data (x*n size + y*toY + z*toZ))
            (.addr a.data (x*fromX + y*fromY + z*fromZ)) (n size)
      -- For a singleton or a pair LLVM can remove the inner loop.
      -- Keep one byte transfer per cell even if the reads are strided.
      branch (rows.eq 1) (transfer 1) (branch (rows.eq 2) (transfer 2) (transfer rows))
  written (p 0) b.bytes true

def packFunctions := [pack,blocks,regroup]

end Vastitas.Runtime.Storage
