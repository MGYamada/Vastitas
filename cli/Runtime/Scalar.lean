import cli.Runtime.Emit

/-! NativeFast quotients. Each node rounds at the selected component width.
Read both inputs before storing either part of an overlapping result. -/
namespace Vastitas.Runtime.Scalar
open IR

def word (t : Ty) := if t == .f32 then Ty.i32 else Ty.i64
def bits (t : Ty) (value : Nat) := E.cast .bits t (.const (word t) value)
def zero (t : Ty) := bits t 0
def one (t : Ty) := bits t (if t == .f32 then 0x3f800000 else 0x3ff0000000000000)

private def divide (t : Ty) (x y : E) : E :=
  .mux (.bin .oeq y (zero t)) (.bin .fmul x y) (.bin .fdiv x y)

private def quotient (t : Ty) : List Function :=
  let name := s!"vfloat{8*t.size}_"
  let input := Ty.ptr .read (2*t.size)
  let output := Ty.ptr .write (2*t.size)
  [fn (name ++ "rdiv") [word t,word t] (word t) do
     ret (.cast .bits (word t) (divide t (.cast .bits t (p 0)) (.cast .bits t (p 1)))),
   fn (name ++ "cdiv") [input,input,output] .void do
     let a ← save (.load t (p 0))
     let b ← save (.load t ((p 0).atByte t.size))
     let c ← save (.load t (p 1))
     let d ← save (.load t ((p 1).atByte t.size))
     let mask := E.const (word t) (2^(8*t.size-1)-1)
     let mag := fun x => E.cast .bits t ((E.cast .bits (word t) x) &&& mask)
     let mul := E.bin .fmul
     let add := E.bin .fadd
     let scale ← save (divide t (one t) (add (mag c) (mag d)))
     let a ← save (mul a scale)
     let b ← save (mul b scale)
     let c ← save (mul c scale)
     let d ← save (mul d scale)
     let u ← save (divide t (one t) (add (mul c c) (mul d d)))
     put (p 2) (mul (add (mul a c) (mul b d)) u)
     put ((p 2).atByte t.size) (mul (.bin .fsub (mul b c) (mul a d)) u)
     done,
   fn (name ++ "cinv") [input,output] .void do
     let unit ← save (.stack (2*t.size))
     put unit (one t)
     put (unit.atByte t.size) (zero t)
     invoke (name ++ "cdiv") [unit,p 0,p 1]
     done]

def functions := quotient .f32 ++ quotient .f64

end Vastitas.Runtime.Scalar
