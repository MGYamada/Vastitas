import VastitasOracle.FlowOriginBoundsNames
import VastitasOracle.FlowData

set_option autoImplicit false
namespace VastitasOracle.FlowOriginMarks
open VastitasKernel LLVM LLVM.ExactFlow Framing FlowData

/-- Ordinary fragments are ASCII. Any occurrence of the first character of a
reserved token must diverge from that token within the fragment. -/
def allowed (a : Char) (xs : List Char) : Bool :=
  a.val ≤ 127 && a != '\n' &&
  (a != '@' || (xs.head?.any (· != 'm'))) &&
  (a != ';' || decide ([' ','p'] <+: xs ∨ [' ','s'] <+: xs ∨ [' ','t'] <+: xs ∨ [' ','f','i'] <+: xs))

def clean : List Char → Bool
  | [] => true
  | a :: xs => allowed a xs && clean xs

def OK (s : String) : Prop := clean s.toList = true
instance (s : String) : Decidable (OK s) := inferInstanceAs (Decidable (clean s.toList = true))

theorem clean_append {xs ys : List Char} (a : clean xs) (b : clean ys) : clean (xs ++ ys) := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    simp only [List.cons_append,clean,allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at a ⊢
    refine ⟨⟨⟨a.1.1.1,?_⟩,?_⟩,ih a.2⟩
    · cases xs <;> simp_all only [List.nil_append,List.cons_append,List.head?_cons,List.head?_nil,
        Option.any_none,Bool.false_eq_true,or_false,true_or]
    · rcases a.1.2 with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl (h.trans (List.prefix_append ..)))
      · exact .inr (.inr (.inl (h.trans (List.prefix_append ..))))
      · exact .inr (.inr (.inr (.inl (h.trans (List.prefix_append ..)))))
      · exact .inr (.inr (.inr (.inr (h.trans (List.prefix_append ..)))))

theorem OK.append {s t : String} (hs : OK s) (ht : OK t) : OK (s ++ t) := by
  unfold OK
  rw [String.toList_append]
  exact clean_append hs ht

theorem OK.none {s : String} (ascii : ∀ c ∈ s.toList, c.val ≤ 127)
    (nl : '\n' ∉ s.toList) (atSign : '@' ∉ s.toList) (semi : ';' ∉ s.toList) : OK s := by
  unfold OK
  generalize s.toList = cs at *
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at nl atSign semi
    simp only [clean,allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
    exact ⟨⟨⟨⟨ascii c (.head ..), Ne.symm nl.1⟩, .inl (Ne.symm atSign.1)⟩, .inl (Ne.symm semi.1)⟩,
      ih (fun _ h => ascii _ (.tail _ h)) nl.2 atSign.2 semi.2⟩

theorem number (n : Nat) : OK (toString n) := by
  apply OK.none
  · intro c hc
    have d := digits _ _ hc
    simp [Char.isDigit] at d
    exact UInt32.le_trans d.2 (by decide)
  all_goals exact decimal_safe (by decide) n

theorem integer (n : Int) : OK (toString n) := by
  cases n with
  | ofNat n => exact number n
  | negSucc n => exact OK.append (s := "-") (by decide) (number (n+1))

theorem escaped (bs : Octets) : OK (escapeText bs) := by
  have one : ∀ i : Fin 16, OK (String.singleton (hexChar i)) := by decide +kernel
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have lt : b.toNat < 256 := b.toNat_lt_size
    rw [escapeText]
    exact OK.append (by decide) (OK.append (one ⟨b.toNat/16, by omega⟩)
      (OK.append (one ⟨b.toNat%16, by omega⟩) ih))

theorem primitive (call : Indexed.Core.Semantics.PrimitiveCall) : OK call.encode := by
  unfold Indexed.Core.Semantics.PrimitiveCall.encode
  suffices ∀ xs : List Int, OK (" ".intercalate (xs.map toString)) from this _
  intro xs
  induction xs with
  | nil => exact by decide +kernel
  | cons x xs ih =>
    cases xs with
    | nil => simpa using integer x
    | cons y ys =>
      rw [List.map_cons,List.map_cons,String.intercalate_cons_cons]
      exact OK.append (OK.append (integer x) (by decide +kernel)) ih

def L (l : Line) := OK l.text
def LS (ls : List Line) := ∀ l ∈ ls, L l

theorem L.nil : L [] := by rfl
theorem L.cons {s : String} {ss : Line} (h : OK s) (t : L ss) : L (s :: ss) := by
  unfold L Line.text
  rw [String.join_cons]
  exact h.append t

theorem L.app {xs ys : Line} (a : L xs) (b : L ys) : L (xs ++ ys) := by
  unfold L Line.text
  rw [String.join_append]
  exact OK.append a b

theorem LS.map {α : Type} {xs : List α} {f : α → Line} (h : ∀ x, L (f x)) :
    LS (xs.map f) := by
  intro l hl
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
  exact h x

theorem LS.flatMap {α : Type} {xs : List α} {f : α → List Line} (h : ∀ x, LS (f x)) :
    LS (xs.flatMap f) := by
  intro l hl
  obtain ⟨x,_,hl⟩ := List.mem_flatMap.mp hl
  exact h x l hl

theorem L.flatMap {α : Type} {xs : List α} {f : α → Line} (h : ∀ x, L (f x)) :
    L (xs.flatMap f) := by
  induction xs with
  | nil => exact L.nil
  | cons x xs ih => exact L.app (h x) ih

theorem LS.nil : LS [] := by simp [LS]

theorem LS.cons {l : Line} {ls : List Line} (h : L l) (t : LS ls) : LS (l :: ls) := by
  simp only [LS,List.forall_mem_cons]
  exact ⟨h,t⟩

theorem LS.app {xs ys : List Line} (a : LS xs) (b : LS ys) : LS (xs ++ ys) := by
  simp only [LS,List.mem_append,or_imp,forall_and]
  exact ⟨a,b⟩

theorem L.sep {s : String} {xs : List Line} (h : OK s) (all : LS xs) : L (separated s xs) := by
  induction xs with
  | nil => exact L.nil
  | cons x xs ih =>
    have head := all x (by simp)
    cases xs with
    | nil => exact head
    | cons y ys => exact L.app head (L.cons h (ih fun _ h => all _ (.tail _ h)))

theorem L.rep {x : String} {n : Nat} (h : OK x) : L (List.replicate n x) := by
  induction n with
  | zero => exact L.nil
  | succ n ih => exact L.cons h ih

theorem LS.rep {x : Line} {n : Nat} (h : L x) : LS (List.replicate n x) := by
  intro y hy
  have eq := (List.mem_replicate.mp hy).2
  exact eq.symm ▸ h

theorem ident {s : String} (h : Checker.Internal.validName s = true) : OK s := by
  unfold Checker.Internal.validName at h
  have valid : ∀ x ∈ s.toList, (x.isAlphanum && x.toNat < 128 || x == '_') = true := by
    cases e : s.toList with
    | nil => simp
    | cons a xs =>
      rw [e] at h
      simp only [Bool.and_eq_true,List.all_eq_true] at h
      intro x hx
      cases List.mem_cons.mp hx with
      | inl eq =>
        rw [eq]
        simp only [Char.isAlphanum,Bool.and_eq_true,Bool.or_eq_true] at *
        exact h.1.imp_left fun p => ⟨.inl p.1, p.2⟩
      | inr t => exact h.2 x t
  apply OK.none
  · intro c hc
    have v := valid c hc
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    rcases v with v | rfl
    · have : c.val.toNat < 128 := v.2
      change c.val.toNat ≤ 127
      omega
    · decide
  all_goals intro p; exact absurd (valid _ p) (by decide +kernel)

theorem kind (k : ExactLibrary.Kind) : OK k.name := by
  cases k <;> first | decide +kernel | (rename_i x; cases x <;> decide +kernel)

theorem abi (k : ExactLibrary.Kind) : OK k.abi := by
  cases k <;> first | decide +kernel | (rename_i x; cases x <;> decide +kernel)

theorem fmt (f : BinaryFloat.Format) : OK (realType f) := abi (.real f)

open MidIR in
theorem pred (c : Comparison) : OK (realPredicate c) := by cases c <;> decide +kernel

open MidIR in
theorem realOp (a : Arithmetic) : OK a.name := by cases a <;> decide +kernel

theorem callee (c : MidIR.StorageEffects.Callee) : OK c.name := by cases c <;> decide +kernel

theorem stepAbi (s : ExactLibrary.Step) : OK s.abi := by unfold ExactLibrary.Step.abi; split <;> decide +kernel

open MidIR in
theorem comparison (op : Comparison) : OK (Registry.Comparison.short op) := by cases op <;> decide +kernel

theorem lookup (k : ExactLibrary.Kind) : OK ((primitiveResults.lookup k).getD "") := by
  cases k <;> first | decide +kernel | (rename_i x; cases x <;> decide +kernel)

theorem numeric (x : UInt64) : OK (toString x) := number x.toNat

theorem step_name (s : ExactLibrary.Step) : L (stepName s) := by
  cases s with
  | compare sort op a b =>
    cases sort <;> exact L.cons (by decide +kernel) (L.cons (comparison op) L.nil)
  | apply op args =>
    cases op <;> simp only [stepName,ExactLibrary.Step.callee]
    all_goals try exact L.cons (by decide +kernel) (L.cons (realOp _) L.nil)
    all_goals apply L.cons _ L.nil
    all_goals first | decide +kernel | (rename_i x; cases x <;> decide +kernel) | (rename_i x y; cases x <;> cases y <;> decide +kernel)
  | _ => simp only [stepName,ExactLibrary.Step.callee]; exact L.cons (by decide +kernel) L.nil

end VastitasOracle.FlowOriginMarks
