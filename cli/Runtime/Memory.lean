/-! The memory effects of a synchronous runtime call. Byte offsets are relative
to a loan, allocation identities are nominal, and a missing byte is distinct
from an initialized zero. This model does not allocate a second native buffer. -/
namespace Vastitas.Runtime

inductive Right where
  | read | write | modify | opaque
  deriving BEq, DecidableEq, Repr

/-- A borrowed object is opaque. A callee cannot upgrade a read or write loan. -/
def Right.allows (held need : Right) : Bool :=
  held == need || (held == .modify && (need == .read || need == .write))

inductive Scalar where
  | f64 | c64 | f32 | c32
  deriving BEq, DecidableEq, Repr

def Scalar.bytes : Scalar → Nat
  | .f64 | .c32 => 8
  | .c64 => 16
  | .f32 => 4

/-- The ordinary address instructions use byte alignment and wrapping
arithmetic. A stronger LLVM promise needs a different checked instruction. -/
structure Promises where
  alignment : Nat := 1
  noalias : Bool := false
  inbounds : Bool := false
  nuw : Bool := false
  deriving BEq, DecidableEq, Repr

def Promises.valid (p : Promises) : Bool := decide (p = {})

namespace Memory

structure Region where
  extent : Nat
  byte : Nat → Option UInt8 := fun _ => none

inductive Slot where
  | fresh
  | live (region : Region)
  | dropped

structure Table where
  slots : Nat → Slot := fun _ => .fresh
  budget : Nat
  used : Nat := 0

def Table.replace (t : Table) (id : Nat) (entry : Slot) : Table :=
  { t with slots := fun key => if id = key then entry else t.slots key }

structure Loan where
  owner : Nat
  start : Nat
  extent : Nat
  right : Right
  deriving DecidableEq, Repr

structure Access where
  parameter : Nat
  offset : Nat
  bytes : Nat
  deriving DecidableEq, Repr

inductive Status where
  | handle | allocation | bounds | permission | uninitialized | alias | promise
  deriving DecidableEq, Repr

abbrev Result := Except Status

/-- The static portion of the check is shared by the IR printer. -/
def permit (right need : Right) (p : Promises) : Result Unit := do
  unless p.valid do throw .promise
  unless right.allows need do throw .permission

/-- The checker collects one of these requirements at each byte operation.
A missing limit is a dynamic preflight obligation, never a zero-length loan. -/
structure Claim where
  held : Right
  need : Right
  limit : Option Nat
  stop : Nat
  promises : Promises := {}
  deriving Repr

def Claim.check (c : Claim) : Result Unit := do
  permit c.held c.need c.promises
  if let some n := c.limit then
    if c.stop > n then throw .bounds

def Claim.Valid (c : Claim) : Prop :=
  c.held.allows c.need = true ∧ c.promises = {} ∧ ∀ n, c.limit = some n → c.stop ≤ n

theorem Claim.checked {c : Claim} (h : c.check = .ok ()) : c.Valid := by
  unfold check permit Promises.valid at h
  by_cases hp : c.promises = {} <;> cases hr : c.held.allows c.need <;>
    simp [hp, hr, bind, Except.bind, throw, throwThe, pure, Except.pure] at h
  refine ⟨hr, hp, ?_⟩
  intro n hn
  simpa [hn] using h

/-- Check the address calculation before the runtime forms a pointer. -/
def resolve (t : Table) (args : List Loan) (a : Access) (need : Right)
    (p : Promises := {}) : Result (Loan × Region) := do
  let some loan := args[a.parameter]? | throw .handle
  let c : Claim := ⟨loan.right, need, some loan.extent, a.offset + a.bytes, p⟩
  c.check
  let .live region := t.slots loan.owner | throw .handle
  unless loan.start + loan.extent ≤ region.extent do
    throw .bounds
  return (loan, region)

/-- An accepted address stays within the original parameter's loan and
allocation. The check includes zero-length ranges at the end. -/
theorem resolve_safe {t args a need p l r} (h : resolve t args a need p = .ok (l, r)) :
    args[a.parameter]? = some l ∧ t.slots l.owner = .live r ∧
    l.right.allows need = true ∧ p = {} ∧ a.offset + a.bytes ≤ l.extent ∧
    l.start + a.offset + a.bytes ≤ r.extent := by
  unfold resolve at h
  cases ha : args[a.parameter]? with
  | none => simp [ha, throw] at h
  | some loan =>
    let c : Claim := ⟨loan.right, need, some loan.extent, a.offset + a.bytes, p⟩
    cases hc : c.check with
    | error =>
      unfold c at hc
      simp [ha, hc, bind, Except.bind] at h
    | ok u =>
      obtain ⟨hr, hp, bound⟩ := Claim.checked hc
      have hb : a.offset + a.bytes ≤ loan.extent := bound _ rfl
      unfold c at hc
      cases ht : t.slots loan.owner <;>
        simp [ha, hc, ht, bind, Except.bind, throw, throwThe, pure, Except.pure] at h
      split at h
      · simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, ht, hr, hp, hb, by omega⟩
      · contradiction

/-- A load fails on the first uninitialized byte, including a hole between
two initialized portions of the same allocation. -/
def load (t : Table) (args : List Loan) (a : Access) : Result (List UInt8) := do
  let (l,r) ← resolve t args a .read
  let some bytes := (List.range a.bytes).mapM fun i => r.byte (l.start + a.offset + i)
    | throw .uninitialized
  return bytes

def Region.overwrite (r : Region) (start : Nat) (data : List UInt8) : Region :=
  { r with byte := fun i =>
    if start ≤ i ∧ i < start + data.length then data[i-start]? else r.byte i }

def store (t : Table) (args : List Loan) (param offset : Nat) (data : List UInt8) :
    Result Table := do
  let (l,r) ← resolve t args ⟨param, offset, data.length⟩ .write
  return t.replace l.owner (.live (r.overwrite (l.start + offset) data))

/-- The only extra premise of a byte copy is separation of the accessed
ranges. Two views may share the same owner. -/
def separate (l : Loan) (a : Access) (m : Loan) (b : Access) : Bool :=
  l.owner != m.owner || a.bytes == 0 || b.bytes == 0 ||
  l.start + a.offset + a.bytes ≤ m.start + b.offset ||
  m.start + b.offset + b.bytes ≤ l.start + a.offset

def copy (t : Table) (args : List Loan) (src dst : Access) : Result Table := do
  let (l,_) ← resolve t args src .read
  let (m,_) ← resolve t args dst .write
  unless src.bytes == dst.bytes do throw .bounds
  unless separate l src m dst do throw .alias
  let bytes ← load t args src
  store t args dst.parameter dst.offset bytes

/-- The host supplies the outcome of the allocation attempt. An empty
allocation needs no host call and still consumes a fresh identity. -/
def allocate (t : Table) (id : Nat) (s : Scalar) (count : Nat) (available : Bool) : Result Table := do
  let .fresh := t.slots id | throw .handle
  if id ≥ 4096 then throw .handle
  let size := count * s.bytes
  if size ≥ 2^63 then throw .bounds
  if size + t.used > t.budget || (size != 0 && !available) then throw .allocation
  return { t.replace id (.live { extent := size }) with used := t.used + size }

def release (t : Table) (id : Nat) : Result Table := do
  let .live r := t.slots id | throw .handle
  return { t.replace id .dropped with used := t.used - r.extent }

/-- The original state remains observable on failure. -/
def commit (t : Table) : Result Table → Table
  | .ok u => u
  | .error _ => t

theorem release_once {t : Table} {id u} (h : release t id = .ok u) :
    release u id = .error .handle := by
  cases e : t.slots id <;>
    simp [release, e, throw, pure, Except.pure] at h
  subst u
  simp [release, Table.replace]
  rfl

/-- A region event after integer expressions and branch choices have been
evaluated. A write carries the exact bytes to be initialized. Allocation and
release operate on the arena's own slots, never on a borrowed address. -/
inductive Event where
  | read (src : Access)
  | write (dst offset : Nat) (data : List UInt8)
  | transfer (src dst : Access)
  | alloc (id : Nat) (scalar : Scalar) (count : Nat) (available : Bool)
  | free (id : Nat)
  deriving Repr

def Event.step (t : Table) (args : List Loan) : Event → Result Table
  | .read a => do
    let _ ← load t args a
    return t
  | .write param offset data => store t args param offset data
  | .transfer src dst => copy t args src dst
  | .alloc id s n avail => allocate t id s n avail
  | .free id => release t id

def run (args : List Loan) (t : Table) : List Event → Result Table
  | [] => .ok t
  | e :: es => do run args (← e.step t args) es

/-- The same expression over mathematical naturals and over the instruction
builder. The latter uses it only after size and overflow preflight. -/
def endCell {α : Type} [OfNat α 1] [Sub α] [Mul α] [Add α] (rows cols ld : α) : α :=
  (cols - 1) * ld + rows

def cellOffset {α : Type} [Mul α] [Add α] (i j rowStep colStep width : α) : α :=
  (i * rowStep + j * colStep) * width

end Memory
end Vastitas.Runtime
