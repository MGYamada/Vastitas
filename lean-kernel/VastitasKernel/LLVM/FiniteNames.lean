set_option autoImplicit false

/-! Name tables of finite LLVM modules that the Lean kernel can evaluate. A
name's key is a number whose base-256 digits, least significant first, are its
UTF-8 bytes, above a leading one. A binary trie on the bits of the key, least
significant first, holds the rows. Every operation descends one level per bit
and uses only `/ 2`, `% 2`, `= 0`, `* 256` and `+`, which the kernel evaluates
on literals. A lookup costs time proportional to the bytes of its name and
never needs a hash. -/
namespace VastitasKernel.LLVM.FiniteNames

inductive Trie (α : Type) where
  | empty
  | node (here : Option α) (zero one : Trie α)
  deriving Inhabited

namespace Trie
variable {α : Type}

def get? : Trie α → Nat → Option α
  | .empty, _ => none
  | .node here zero one, k =>
    if k = 0 then here else if k % 2 = 0 then get? zero (k / 2) else get? one (k / 2)

/-- The row and both subtries; `empty` has none. -/
def parts : Trie α → Option α × Trie α × Trie α
  | .empty => (none, .empty, .empty)
  | .node here zero one => (here, zero, one)

/-- Descend through the bits of `k`, at most `fuel` levels. Each level matches
its subtrie once: the kernel reduces by name, so a subtrie used through several
projections would be reduced again for each, exponentially in the nesting of
inserts. -/
def insertAt (v : α) : Nat → Trie α → Nat → Trie α
  | 0, t, _ => t
  | fuel + 1, .empty, k =>
    if k = 0 then .node (some v) .empty .empty
    else if k % 2 = 0 then .node none (insertAt v fuel .empty (k / 2)) .empty
    else .node none .empty (insertAt v fuel .empty (k / 2))
  | fuel + 1, .node here zero one, k =>
    if k = 0 then .node (some v) zero one
    else if k % 2 = 0 then .node here (insertAt v fuel zero (k / 2)) one
    else .node here zero (insertAt v fuel one (k / 2))

theorem insertAt_succ (v : α) (fuel : Nat) (t : Trie α) (k : Nat) :
    insertAt v (fuel + 1) t k =
      if k = 0 then .node (some v) t.parts.2.1 t.parts.2.2
      else if k % 2 = 0 then .node t.parts.1 (insertAt v fuel t.parts.2.1 (k / 2)) t.parts.2.2
      else .node t.parts.1 t.parts.2.1 (insertAt v fuel t.parts.2.2 (k / 2)) := by
  cases t <;> rfl

/-- Replace any row at `k`, given `k < 2 ^ bits`. The fuel is the bound on the
bits, not the key, so that it stays small. -/
def insert (t : Trie α) (k : Nat) (bits : Nat) (v : α) : Trie α := insertAt v (bits + 1) t k

theorem get?_parts (t : Trie α) (k : Nat) :
    t.get? k = (Trie.node t.parts.1 t.parts.2.1 t.parts.2.2).get? k := by
  cases t with
  | empty => simp only [parts, get?]; split <;> (try split) <;> rfl
  | node => rfl

theorem get?_insertAt (v : α) :
    ∀ (fuel : Nat) (t : Trie α) (k k' : Nat), k < 2 ^ fuel →
      (insertAt v (fuel + 1) t k).get? k' = if k' = k then some v else t.get? k'
  | fuel, t, k, k', h => by
    rw [get?_parts t k', insertAt_succ]
    by_cases k0 : k = 0
    · subst k0
      by_cases k'0 : k' = 0 <;> simp [get?, k'0]
    · cases fuel with
      | zero => simp at h; omega
      | succ fuel =>
      have half : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at h; omega
      by_cases k'0 : k' = 0
      · subst k'0
        by_cases even : k % 2 = 0 <;> simp [get?, k0, Ne.symm k0, even]
      · by_cases even : k % 2 = 0
        · by_cases even' : k' % 2 = 0
          · have same : (k' = k) ↔ (k' / 2 = k / 2) := by omega
            simp [get?, k0, k'0, even, even', get?_insertAt v fuel _ _ _ half, same]
          · have differ : k' ≠ k := by omega
            simp [get?, k0, k'0, even, even', differ]
        · by_cases even' : k' % 2 = 0
          · have differ : k' ≠ k := by omega
            simp [get?, k0, k'0, even, even', differ]
          · have same : (k' = k) ↔ (k' / 2 = k / 2) := by omega
            simp [get?, k0, k'0, even, even', get?_insertAt v fuel _ _ _ half, same]

theorem get?_insert (t : Trie α) (k bits k' : Nat) (v : α) (bound : k < 2 ^ bits) :
    (t.insert k bits v).get? k' = if k' = k then some v else t.get? k' :=
  get?_insertAt v bits t k k' bound

@[simp] theorem get?_empty (k : Nat) : (Trie.empty : Trie α).get? k = none := rfl

end Trie

/-- The base-256 digits of the key are the bytes, first byte least significant. -/
def bytesKey (bytes : List UInt8) : Nat := bytes.foldr (fun b key => key * 256 + b.toNat) 1

theorem bytesKey_pos (bytes : List UInt8) : 0 < bytesKey bytes := by
  induction bytes with
  | nil => decide
  | cons b bs ih => simp only [bytesKey, List.foldr_cons] at *; omega

theorem bytesKey_lt (bytes : List UInt8) : bytesKey bytes < 2 ^ (8 * bytes.length + 1) := by
  induction bytes with
  | nil => decide
  | cons b bs ih =>
    have hb := UInt8.toNat_lt b
    have exp : 8 * (bs.length + 1) + 1 = (8 * bs.length + 1) + 8 := by omega
    simp only [bytesKey, List.foldr_cons, List.length_cons] at *
    rw [exp, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := by decide
    omega

theorem bytesKey_inj : ∀ {l l' : List UInt8}, bytesKey l = bytesKey l' → l = l'
  | [], [], _ => rfl
  | [], b :: bs, h => by
    have := bytesKey_pos bs
    simp only [bytesKey, List.foldr_cons, List.foldr_nil] at h this ⊢
    omega
  | b :: bs, [], h => by
    have := bytesKey_pos bs
    simp only [bytesKey, List.foldr_cons, List.foldr_nil] at h this ⊢
    omega
  | b :: bs, c :: cs, h => by
    have hb := UInt8.toNat_lt b
    have hc := UInt8.toNat_lt c
    simp only [bytesKey, List.foldr_cons] at h
    have byte : b.toNat = c.toNat := by omega
    have rest : bytesKey bs = bytesKey cs := by simp only [bytesKey]; omega
    rw [UInt8.toNat_inj.mp byte, bytesKey_inj rest]

def nameKey (s : String) : Nat := bytesKey s.toUTF8.data.toList

/-- The key of `s` has fewer bits than this bound. -/
def nameBits (s : String) : Nat := 8 * s.toUTF8.size + 1

theorem nameKey_lt (s : String) : nameKey s < 2 ^ nameBits s := by
  have size : s.toUTF8.size = s.toUTF8.data.toList.length := rfl
  unfold nameKey nameBits
  rw [size]
  exact bytesKey_lt _

theorem nameKey_inj {s t : String} : nameKey s = nameKey t ↔ s = t := by
  constructor
  · intro h
    have bytes := bytesKey_inj h
    rcases s with ⟨⟨⟨a⟩⟩, _⟩
    rcases t with ⟨⟨⟨b⟩⟩, _⟩
    simp only [String.toUTF8_eq_toByteArray] at bytes
    cases bytes
    rfl
  · rintro rfl
    rfl

/-- A trie on name keys, and the names in the order of their first insertion. -/
structure NameMap (α : Type) where
  table : Trie α
  keys : List String

namespace NameMap
variable {α : Type}

def empty : NameMap α := ⟨.empty, []⟩
instance : EmptyCollection (NameMap α) := ⟨empty⟩
instance : Inhabited (NameMap α) := ⟨empty⟩

def get? (m : NameMap α) (k : String) : Option α := m.table.get? (nameKey k)
def getD (m : NameMap α) (k : String) (d : α) : α := (m.get? k).getD d
def contains (m : NameMap α) (k : String) : Bool := (m.get? k).isSome

def insert (m : NameMap α) (k : String) (v : α) : NameMap α :=
  let key := nameKey k
  ⟨m.table.insert key (nameBits k) v, if (m.table.get? key).isSome then m.keys else k :: m.keys⟩

/-- Names with rows; each occurs once. -/
def size (m : NameMap α) : Nat := m.keys.length

/-- The rows in the order of their first insertion. -/
def toList (m : NameMap α) : List (String × α) :=
  m.keys.reverse.filterMap fun k => (m.get? k).map (k, ·)

def filter (m : NameMap α) (p : String → α → Bool) : NameMap α :=
  (m.toList.filter fun (k, v) => p k v).foldl (fun acc (k, v) => acc.insert k v) empty

def fold {β : Type} (m : NameMap α) (f : β → String → α → β) (init : β) : β :=
  m.toList.foldl (fun acc (k, v) => f acc k v) init

@[simp] theorem get?_empty (k : String) : (∅ : NameMap α).get? k = none := rfl

@[simp] theorem get?_insert (m : NameMap α) (k k' : String) (v : α) :
    (m.insert k v).get? k' = if k' = k then some v else m.get? k' := by
  simp only [get?, insert, Trie.get?_insert _ _ _ _ _ (nameKey_lt k), nameKey_inj]

@[simp] theorem contains_iff (m : NameMap α) (k : String) :
    m.contains k = (m.get? k).isSome := rfl

end NameMap

end VastitasKernel.LLVM.FiniteNames
