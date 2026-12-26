/-! The digest that identifies the sources of the kernel and of the proof
oracle. `VastitasKernel/BuildIdentity.lean` computes the same one while Lean
elaborates them. It detects stale and mixed source trees. It is not collision
resistant. -/
namespace Vastitas.Host.SourceDigest

/-- FNV-1a, 64-bit. -/
def fnv1a (hash : UInt64) (bytes : ByteArray) : UInt64 :=
  bytes.foldl (fun hash byte => (hash ^^^ byte.toUInt64) * 1099511628211) hash

def start : UInt64 := 14695981039346656037

/-- Add a file as `name NUL size NUL bytes`. -/
def file (hash : UInt64) (name bytes : ByteArray) : UInt64 :=
  fnv1a (fnv1a hash (name.push 0 ++ (toString bytes.size).toUTF8.push 0)) bytes

/-- The digest as 16 hexadecimal digits. -/
def finish (hash : UInt64) : String :=
  let digits := Nat.toDigits 16 hash.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

end Vastitas.Host.SourceDigest
