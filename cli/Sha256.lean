/-! SHA-256 of FIPS 180-4 over byte arrays, for digests that a receipt
reports. The state and the message schedule stay unboxed, because the sealed
certificates have up to 1 GiB. -/
namespace Vastitas.Host.Sha256

-- Unboxed comparisons that exclude both the end and an overflow of i + 3.
@[inline] private def whole (b : ByteArray) (i : USize) : Bool := i ≤ i + 3 && i + 3 < b.usize

private theorem below {b : ByteArray} {i : USize} (h : whole b i) (k : USize) (hk : k.toNat ≤ 3) :
    (i + k).toNat < b.size := by
  simp only [whole, Bool.and_eq_true, decide_eq_true_eq, USize.le_iff_toNat_le,
    USize.lt_iff_toNat_lt, USize.toNat_add, ByteArray.usize, Nat.toUSize, USize.toNat_ofNat',
    USize.toNat_ofNat] at h ⊢
  have size := Nat.mod_le b.size (2 ^ System.Platform.numBits)
  have small := Nat.mod_le (i.toNat + k.toNat) (2 ^ System.Platform.numBits)
  have bound := USize.toNat_lt_two_pow_numBits i
  have wide : 3 < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [Nat.mod_eq_of_lt wide] at h
  by_cases over : i.toNat + 3 < 2 ^ System.Platform.numBits
  · rw [Nat.mod_eq_of_lt over] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem small {k : Nat} (h : k ≤ 3) : (OfNat.ofNat k : USize).toNat ≤ 3 :=
  Nat.le_trans (USize.toNat_ofNat ▸ Nat.mod_le _ _) h

private theorem size_uset (b : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < b.size) :
    (b.uset i v h).size = b.size := by
  cases b
  simp [ByteArray.uset, ByteArray.size, Array.uset]

/-- The big-endian word at byte `i`. One comparison covers its four loads. -/
@[inline] private def word (b : ByteArray) (i : USize) : UInt32 :=
  if h : whole b i then
    ((b.uget (i+0) (below h 0 (small (by decide)))).toUInt32 <<< 24) |||
    ((b.uget (i+1) (below h 1 (small (by decide)))).toUInt32 <<< 16) |||
    ((b.uget (i+2) (below h 2 (small (by decide)))).toUInt32 <<< 8) |||
    (b.uget (i+3) (below h 3 (small (by decide)))).toUInt32
  else 0

@[inline] private def setWord (b : ByteArray) (i : USize) (v : UInt32) : ByteArray :=
  if h : whole b i then
    let b1 := b.uset (i+0) (v >>> 24).toUInt8 (below h 0 (small (by decide)))
    let b2 := b1.uset (i+1) (v >>> 16).toUInt8 (by simpa only [b1, size_uset] using below h 1 (small (by decide)))
    let b3 := b2.uset (i+2) (v >>> 8).toUInt8 (by simpa only [b1, b2, size_uset] using below h 2 (small (by decide)))
    b3.uset (i+3) v.toUInt8 (by simpa only [b1, b2, b3, size_uset] using below h 3 (small (by decide)))
  else b

private def pushWord (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

private def constants : ByteArray := (#[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
] : Array UInt32).foldl pushWord .empty

structure Words where
  (a b c d e f g h : UInt32)
  deriving Nonempty

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private partial def schedule (w : ByteArray) (i : USize) : ByteArray :=
  if i == 256 then w else
  let x := word w (i - 60)
  let y := word w (i - 8)
  let s := (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) + (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10))
  schedule (setWord w i (word w (i - 64) + s + word w (i - 28))) (i + 4)

private partial def rounds (k w : ByteArray) (i : USize) (a b c d e f g h : UInt32) : Words :=
  if i == 256 then ⟨a,b,c,d,e,f,g,h⟩ else
  let t := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
    word k i + word w i
  let u := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  rounds k w (i + 4) (t + u) a b c (d + t) e f g

private partial def blocks (data w : ByteArray) (i stop : Nat) (s : Words) : ByteArray × Words :=
  if i ≥ stop then (w,s) else
  let w := schedule (data.copySlice i w 0 64) 64
  let r := rounds constants w 0 s.a s.b s.c s.d s.e s.f s.g s.h
  blocks data w (i + 64) stop
    ⟨s.a+r.a, s.b+r.b, s.c+r.c, s.d+r.d, s.e+r.e, s.f+r.f, s.g+r.g, s.h+r.h⟩

/-- A digest in progress: fewer than 64 bytes wait in `rest`. -/
structure State where
  words : Words := ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩
  schedule : ByteArray := (Array.replicate 64 0).foldl pushWord .empty
  rest : ByteArray := .empty
  size : Nat := 0

def State.update (s : State) (data : ByteArray) : State :=
  let size := s.size + data.size
  let data := if s.rest.isEmpty then data else s.rest ++ data
  let stop := data.size - data.size % 64
  let (w,words) := blocks data s.schedule 0 stop s.words
  ⟨words, w, data.extract stop data.size, size⟩

private def hex (word : UInt32) : String :=
  let digits := Nat.toDigits 16 word.toNat
  String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

/-- The digest as 64 lower-case hexadecimal digits. -/
def State.finish (s : State) : String := Id.run do
  let bits := 8 * s.size
  let mut pad := ByteArray.empty.push 0x80
  while (s.size + pad.size) % 64 != 56 do pad := pad.push 0
  pad := pushWord (pushWord pad (bits >>> 32).toUInt32) bits.toUInt32
  let w := (s.update pad).words
  return String.join ([w.a,w.b,w.c,w.d,w.e,w.f,w.g,w.h].map hex)

def digest (data : ByteArray) : String := (State.update {} data).finish

end Vastitas.Host.Sha256
