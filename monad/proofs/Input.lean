import stdlib.proofs.UTF8

/-! Observable input semantics. The byte array is the concatenation of all
successful refills. At its end the host either signals EOF or reports a
permanent fault. Buffer layouts and loan lifetimes are separate obligations. -/

set_option autoImplicit false
namespace Vastitas.MonadIO

structure UTF8Error where
  offset : Nat
  deriving BEq, Repr

inductive IOError where
  | invalidUTF8 (detail : UTF8Error)
  | unexpectedEOF
  | invalidInteger
  | outOfRange
  | readFault (code : Nat)
  | writeFault (code : Nat)
  deriving BEq, Repr

abbrev Result := Except IOError

structure StdIn where
  bytes : ByteArray := .empty
  pos : Nat := 0
  skipping : Bool := false
  faultAtEnd : Option Nat := none
  deriving BEq

namespace StdIn

/-- Unicode White_Space. Source file restrictions on line breaks do not apply. -/
private def space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (0x2000 ≤ n && n ≤ 0x200a) ||
    [32, 0x85, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000].contains n

/-- After decoding has failed, distinguish an incomplete scalar at a failed
refill from a prefix that no additional bytes could repair. For a leading
E0 or F0 the first missing continuation must respect the shortest form. -/
private def incomplete (b : ByteArray) (i : Nat) : Bool := Id.run do
  if b.size - i ≥ 4 then return false
  let tail := b.extract i b.size
  let lead := tail[0]!
  let second := if lead == 0xe0 then 0xa0 else if lead == 0xf0 then 0x90 else 0x80
  let extra := if tail.size == 1 then second else 0x80
  return ((tail.push extra).push 0x80 |>.push 0x80).validateUTF8At 0

/-- A bad token is reported once. Draining it is part of the next read.
`UTF8.decode_at_iff` characterizes the scalar decoder at each position. -/
def nextToken (s : StdIn) : Result (Option String) × StdIn := Id.run do
  let mut i := s.pos
  let mut skipping := s.skipping
  let mut token := ""
  -- Every iteration consumes at least one byte.
  for _ in [:s.bytes.size - i] do
    if i ≥ s.bytes.size then break
    match s.bytes.utf8DecodeChar? i with
    | some c =>
      i := i + c.utf8Size
      if space c then
        if !token.isEmpty then return (.ok (some token), { s with pos := i })
        skipping := false
      else if !skipping then
        token := token.push c
    | none =>
      if !skipping then
        if s.faultAtEnd.isSome && incomplete s.bytes i then
          i := s.bytes.size
          break
        return (.error (.invalidUTF8 ⟨i⟩), { s with pos := i+1, skipping := true })
      i := i+1
  let rest := { s with pos := i, skipping := false }
  if let some code := s.faultAtEnd then return (.error (.readFault code), rest)
  return (.ok (if token.isEmpty then none else some token), rest)

theorem fault_sticky (s : StdIn) (code : Nat) (ended : s.pos = s.bytes.size)
    (failed : s.faultAtEnd = some code) (ready : s.skipping = false) :
    s.nextToken = (.error (.readFault code), s) := by
  simp [nextToken, ended, failed, ready]
  rw [← ended, ← failed, ← ready]

private def required {α : Type} : Result (Option α) → Result α
  | .ok (some x) => .ok x
  | .ok none => .error .unexpectedEOF
  | .error e => .error e

def readToken (s : StdIn) : Result String × StdIn :=
  let (result, rest) := s.nextToken
  (required result, rest)

def nextTokenInto (s : StdIn) (dst : String) : Result (Option Unit) × String × StdIn :=
  let (result, rest) := s.nextToken
  match result with
  | .ok (some value) => (.ok (some ()), value, rest)
  | .ok none => (.ok none, dst, rest)
  | .error e => (.error e, dst, rest)

def readTokenInto (s : StdIn) (dst : String) : Result Unit × String × StdIn :=
  let (result, dst', rest) := s.nextTokenInto dst
  (required result, dst', rest)

theorem unchanged_on_failure (s : StdIn) (dst : String) (e : IOError)
    (h : (s.readTokenInto dst).1 = .error e) : (s.readTokenInto dst).2.1 = dst := by
  unfold readTokenInto nextTokenInto at *
  cases hstep : s.nextToken with
  | mk result rest =>
    cases result with
    | error => rfl
    | ok value => cases value <;> simp_all [required]

def int (t : String) : Result Int := do
  -- Lean's toInt? also accepts separators between decimal digits.
  if t.contains '_' then throw .invalidInteger
  match t.toInt? with
  | none => throw .invalidInteger
  | some n => return n

def i64 (t : String) : Result Int64 := do
  let n ← int t
  if n < -(2^63) || n ≥ 2^63 then throw .outOfRange
  return n.toInt64

variable {α : Type}

def read (s : StdIn) (parse : String → Result α) : Result α × StdIn :=
  let (result, rest) := s.readToken
  (result.bind parse, rest)

/-- The count is already checked by the caller. Never preallocate on the
basis of the requested count. Discard the partial array on the first error. -/
def readVec (s : StdIn) (parse : String → Result α) (count : Nat) :
    Result (Array α) × StdIn := Id.run do
  let mut rest := s
  let mut values := #[]
  for _ in [:count] do
    let (result, next) := rest.read parse
    rest := next
    match result with
    | .error e => return (.error e, rest)
    | .ok x => values := values.push x
  return (.ok values, rest)

theorem readVec_zero (s : StdIn) (parse : String → Result α) :
    s.readVec parse 0 = (.ok #[], s) := by
  simp [readVec]

end StdIn
end Vastitas.MonadIO
