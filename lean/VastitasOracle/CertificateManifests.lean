import VastitasKernel.PhysicalSources
import Std.Data.TreeSet.Lemmas

set_option autoImplicit false

namespace VastitasOracle.CertificateManifests
open VastitasKernel.PhysicalSources

/-- An actual physical path fragment, including its check for a zero UTF-8 byte. -/
abbrev PathPart := {s : String // (s.isEmpty || s.toUTF8.data.contains 0) = false}

def appendPath (a b : PathPart) : PathPart := by
  have ha := Bool.or_eq_false_iff.mp a.property
  have hb := Bool.or_eq_false_iff.mp b.property
  refine ⟨a.val ++ b.val, Bool.or_eq_false_iff.mpr ⟨?_, ?_⟩⟩
  · apply String.isEmpty_eq_false_iff.mpr
    exact fun h => (String.isEmpty_eq_false_iff.mp ha.1) (String.append_eq_empty_iff.mp h).1
  · rw [String.toUTF8_eq_toByteArray, String.toByteArray_append, ByteArray.data_append, Array.contains_append]
    exact Bool.or_eq_false_iff.mpr ⟨ha.2, hb.2⟩

/-- Base 256 with a leading one preserves the length and all the bytes,
including zero bytes at either end. -/
def encode : List UInt8 → Nat
  | [] => 1
  | b :: bs => 256 * encode bs + b.toNat

private theorem positive (bs : List UInt8) : 0 < encode bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => simp only [encode]; omega

private theorem encode_injective {xs ys : List UInt8} (h : encode xs = encode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := positive ys; simp only [encode] at h; omega
  | cons x xs ih =>
    cases ys with
    | nil => have := positive xs; simp only [encode] at h; omega
    | cons y ys =>
      simp only [encode] at h
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      have elem : x.toNat = y.toNat := by omega
      have tail : encode xs = encode ys := by omega
      rw [UInt8.toNat_inj.mp elem, ih tail]

def key (s : String) : Nat := encode s.toByteArray.data.toList

private theorem key_eq {s t : String} : key s = key t ↔ s = t := by
  constructor
  · intro h
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (encode_injective h)))
  · intro h; rw [h]

/-- A numerical set tracks membership in the actual string-keyed checker
state. Each lookup and removal in the physical scan still uses its exact path. -/
def Tracks (names : ManifestSet) (keys : Std.TreeSet Nat) : Prop :=
  ∀ name, name ∈ names ↔ key name ∈ keys

theorem empty : Tracks ∅ ∅ := by intro name; simp

theorem insert {names keys} (h : Tracks names keys) {name n} (hn : key name = n) :
    Tracks (names.insert name) (keys.insert n) := by
  subst n
  intro other
  simp only [Std.TreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq, key_eq, h other]

theorem erase {names keys} (h : Tracks names keys) {name n} (hn : key name = n) :
    Tracks (names.erase name) (keys.erase n) := by
  subst n
  intro other
  simp only [Std.TreeSet.mem_erase, ne_eq, Std.LawfulEqCmp.compare_eq_iff_eq, key_eq, h other]

theorem contains {names keys} (h : Tracks names keys) {name n} (hn : key name = n) :
    names.contains name = keys.contains n := by
  apply Bool.eq_iff_iff.mpr
  simpa only [Std.TreeSet.contains_iff_mem, ← hn] using h name

theorem isEmpty {names keys} (h : Tracks names keys) (done_ : keys.isEmpty = true) :
    names.isEmpty = true := by
  rw [Std.TreeSet.isEmpty_iff_forall_not_mem] at done_ ⊢
  exact fun name mem => done_ (key name) ((h name).mp mem)

end VastitasOracle.CertificateManifests
