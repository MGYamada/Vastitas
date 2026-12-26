import VastitasOracle.FlowPrelude

set_option autoImplicit false
namespace VastitasKernel.LLVM.ExactFlow
open ExactLibrary
namespace Framing

inductive Functions : Nat → List Octets → List Func → Prop
  | nil {i} : Functions i [] []
  | cons {i s f xs fs} : Section i s f → Functions (i+1) xs fs →
      Functions i (utf s :: xs) (f :: fs)

theorem Functions.length {i : Nat} {xs : List Octets} {fs : List Func}
    (h : Functions i xs fs) : xs.length = fs.length := by
  induction h <;> simp_all

def one (v : Octets × Nat) : Option Func := do readFunction (← text v.1) v.2

theorem functions_iff (i : Nat) (xs : List Octets) (fs : List Func) :
    (xs.zipIdx i).mapM one = some fs ↔ Functions i xs fs := by
  induction xs generalizing i fs with
  | nil =>
    constructor
    · intro h
      cases Option.some.inj h
      exact .nil
    · intro h; cases h; rfl
  | cons b xs ih =>
    rw [List.zipIdx_cons, List.mapM_cons]
    constructor
    · intro h
      obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail,ht,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,hs,hf⟩ := Option.bind_eq_some_iff.mp hf
      have hb : utf s = b := utf_text hs
      have he : f :: tail = fs := Option.some.inj h
      rw [← hb,← he]
      exact .cons ((readFunction_iff ..).mp hf) ((ih _ _).mp ht)
    · intro h
      cases h with
      | @cons _ s f _ tail hf ht =>
        have ho : one (utf s,i) = some f := by
          unfold one
          simp only [text_utf, bind, Option.bind_some]
          exact (readFunction_iff ..).mpr hf
        rw [ho, (ih _ _).mpr ht]
        rfl

/-- The process suffix has exactly one call site. A library has no suffix. -/
def Entry (main : List Octets) (entry : Option Nat) : Prop :=
  match main with
  | [] => none = entry
  | [bytes] => ∃ s head tail digits rest i, utf s = bytes ∧
      s.splitOn " @vq_f" = [head,tail] ∧ tail.splitOn "(" = digits :: rest ∧
      indexOf digits "" = some i ∧ some i = entry
  | _ => False

def finish (h : TargetHeader) (p : String) (fs : List Func) (entry : Option Nat) : Option Code := do
  return ⟨h,fs.toArray,entry,← readOutputs p,← readPrimitives p,← readTables p,← readDiagonals p⟩

def suffix (main : List Octets) (k : Option Nat → Option Code) : Option Code := do
  let entry ← match main with
    | [] => some none
    | [main] => do
      let [_,tail] := (← text main).splitOn " @vq_f" | none
      let entry :: _ := tail.splitOn "(" | none
      some (some (← indexOf entry ""))
    | _ => none
  k entry

theorem suffix_iff (main : List Octets) (k : Option Nat → Option Code) (c : Code) :
    suffix main k = some c ↔ ∃ e, Entry main e ∧ k e = some c := by
  match main with
  | [] => simp [suffix, Entry]
  | [b] =>
    constructor
    · intro h
      obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split at h
        · obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
          exact ⟨_,⟨s,_,_,_,_,_,utf_text hs,by assumption,by assumption,hi,rfl⟩,h⟩
        · contradiction
      · contradiction
    · rintro ⟨e,⟨s,head,tail,digits,rest,i,rfl,hs,ht,hi,rfl⟩,h⟩
      simp [suffix, text_utf, hs,ht,hi,h]
  | _ :: _ :: _ => simp [suffix, Entry]

def Prelude (p : String) (c : Code) : Prop :=
  let lines := p.splitOn "\n"
  Steps outputStep lines #[] c.outputs ∧ Steps primitiveStep lines #[] c.primitives ∧
    (∃ t, Steps tableStep lines (#[],none,none) t ∧ t.1 = c.tables) ∧
    Steps diagonalStep lines #[] c.diagonals

theorem finish_iff (c : Code) (p : String) (fs : List Func) (e : Option Nat) :
    finish c.header p fs e = some c ↔ fs = c.functions.toList ∧ e = c.entry ∧ Prelude p c := by
  unfold finish Prelude
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    outputs_iff, primitives_iff, tables_iff, diagonals_iff]
  constructor
  · rintro ⟨o,ho,pr,hp,ts,ht,d,hd,he⟩
    cases c
    cases he
    exact ⟨List.toList_toArray.symm,rfl,ho,hp,ht,hd⟩
  · rintro ⟨rfl,rfl,ho,hp,ht,hd⟩
    exact ⟨_,ho,_,hp,_,ht,_,hd,by rw [Array.toArray_toList]⟩

def mainMark := utf "define i32 @main() {"
def flowMark := utf "; flow -> "
def body (c : Code) := utf ("\n" ++ String.intercalate "\n" (c.bodyLines.map Line.text) ++ "\n")

/-- The scanner conditions at their individual boundaries. This predicate
uses no module or function reader. The block and line decoder transitions
are discharged from static model invariants in FlowCompleteness. -/
def Components (c : Code) : Prop :=
  ∃ prefixBytes main p sections,
    Layout mainMark (body c) (prefixBytes :: main) ∧
    Layout flowMark prefixBytes (utf p :: sections) ∧
    Functions 0 sections c.functions.toList ∧ Entry main c.entry ∧ Prelude p c

theorem Components.outputs_bound {c : Code} (h : Components c) : c.outputs.size ≤ 4096 := by
  obtain ⟨_,_,_,_,_,_,_,_,p⟩ := h
  exact p.1.outputs_bound (by decide)

def contents (h : TargetHeader) (part : Octets) (sections main : List Octets) : Option Code := do
  guard (sections.length ≤ 4096)
  let p ← text part
  let fs ← sections.zipIdx.mapM one
  suffix main (finish h p fs)

theorem contents_iff (c : Code) (part : Octets) (sections main : List Octets) :
    contents c.header part sections main = some c ↔
    c.functions.size ≤ 4096 ∧ ∃ p, utf p = part ∧ Functions 0 sections c.functions.toList ∧
      Entry main c.entry ∧ Prelude p c := by
  constructor
  · intro h
    unfold contents at h
    obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs,hfs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,he,h⟩ := (suffix_iff ..).mp h
    obtain ⟨rfl,rfl,ht⟩ := (finish_iff ..).mp h
    have hf := (functions_iff ..).mp hfs
    have le : sections.length ≤ 4096 := by
      unfold guard at hg
      split at hg <;> first | assumption | contradiction
    rw [hf.length,Array.length_toList] at le
    exact ⟨le,p,utf_text hp,hf,he,ht⟩
  · rintro ⟨le,p,rfl,hf,he,ht⟩
    have bound : sections.length ≤ 4096 := by rwa [hf.length,Array.length_toList]
    unfold contents
    rw [(functions_iff ..).mpr hf, text_utf]
    simp only [guard, bound, ↓reduceIte, bind, Option.bind_some, pure]
    exact (suffix_iff ..).mpr ⟨_,he,(finish_iff ..).mpr ⟨rfl,rfl,ht⟩⟩

theorem readModule_parts (c : Code) {b p : Octets} {main sections : List Octets}
    (size : c.print.length ≤ maxBytes)
    (hm : Layout mainMark (body c) (b :: main)) (hf : Layout flowMark b (p :: sections)) :
    readModule c.print = contents c.header p sections main := by
  obtain ⟨pre,rest⟩ := header_window c.header (body c)
  have printed : c.print = c.header.print ++ body c := rfl
  unfold readModule
  rw [guard, ite_eq_left size, pure_bind, printed, pre]
  simp only [bind, Option.bind_some]
  rw [rest]
  have m := (cut_iff (by decide : mainMark ≠ [])).mpr hm
  have f := (cut_iff (by decide : flowMark ≠ [])).mpr hf
  unfold mainMark utf at m
  unfold flowMark utf at f
  rw [m]
  dsimp only
  rw [f]
  rfl

end Framing

open Framing

theorem readModule_size {bytes : List UInt8} {c : Code} (h : readModule bytes = some c) :
    bytes.length ≤ maxBytes := by
  unfold readModule at h
  obtain ⟨_,hg,_⟩ := Option.bind_eq_some_iff.mp h
  unfold guard at hg
  split at hg <;> first | assumption | contradiction

theorem readModule_iff_components (c : Code) :
    readModule c.print = some c ↔
      c.print.length ≤ maxBytes ∧ c.functions.size ≤ 4096 ∧ Components c := by
  constructor
  · intro h
    have size := readModule_size h
    obtain ⟨b,main,hm⟩ := Layout.exists (by decide : mainMark ≠ []) (body c)
    obtain ⟨p,sections,hf⟩ := Layout.exists (by decide : flowMark ≠ []) b
    rw [readModule_parts c size hm hf, contents_iff] at h
    obtain ⟨le,s,rfl,fs,e,pre⟩ := h
    exact ⟨size,le,_,_,_,_,hm,hf,fs,e,pre⟩
  · rintro ⟨size,le,b,main,p,sections,hm,hf,fs,e,pre⟩
    rw [readModule_parts c size hm hf, contents_iff]
    exact ⟨le,p,rfl,fs,e,pre⟩

theorem Code.function_bound {c : Code} (v : c.valid = true) : c.functions.size ≤ 4096 := by
  simp only [Code.valid, Code.validFrame, Bool.and_eq_true, decide_eq_true_eq] at v
  exact v.1.1.1.1.1.2

theorem readModule_of_components {c : Code} (v : c.valid = true) (size : c.print.length ≤ maxBytes)
    (parts : Components c) : readModule c.print = some c :=
  (readModule_iff_components c).mpr ⟨size,Code.function_bound v,parts⟩

theorem parse_of_components {c : Code} (v : c.valid = true) (size : c.print.length ≤ maxBytes)
    (parts : Components c) : parse c.print = some c := by
  unfold parse
  rw [readModule_of_components v size parts]
  exact ite_eq_left ⟨v,rfl⟩

theorem parse_iff_components (bytes : List UInt8) (c : Code) :
    parse bytes = some c ↔ c.valid = true ∧ bytes = c.print ∧
      c.print.length ≤ maxBytes ∧ Components c := by
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := parse_sound h
    have read : readModule c.print = some c := by
      unfold parse at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h
      assumption
    obtain ⟨size,_,parts⟩ := (readModule_iff_components c).mp read
    exact ⟨v,rfl,size,parts⟩
  · rintro ⟨v,rfl,size,parts⟩
    exact parse_of_components v size parts

theorem reject_oversize {c : Code} (h : maxBytes < c.print.length) :
    parse c.print = none := by
  have fail : readModule c.print = none := by
    cases he : readModule c.print with
    | none => rfl
    | some m => exact (Nat.not_le.mpr h (readModule_size he)).elim
  simp [parse,fail]

theorem reject_many_outputs {c : Code} (h : 4096 < c.outputs.size) :
    parse c.print ≠ some c :=
  fun p => Nat.not_le.mpr h ((parse_iff_components ..).mp p).2.2.2.outputs_bound

end VastitasKernel.LLVM.ExactFlow
