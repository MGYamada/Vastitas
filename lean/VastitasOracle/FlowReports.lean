import VastitasOracle.FlowDataTables

set_option autoImplicit false

/-! The report of an `expect` is a constant in the heading of its function. Its
text has the places of the source, and the reader returns the same places. -/
namespace VastitasOracle.FlowReports
open VastitasKernel LLVM ExactFlow Framing FlowData
open VastitasKernel.MidIR.StorageEffects (SourcePlace)

/-- Every report of the function has valid places. -/
def Placed (f : Func) : Prop :=
  ∀ b ∈ f.blocks.toList, ∀ call, b.exit.call? = some call → ∀ p ∈ call.places, p.valid = true

theorem placed {f : Func} {count : Nat} {tables : Array FiniteTable} {diagonals : Array (List UInt64)}
    (vd : f.validData count tables diagonals = true) : Placed f := by
  intro b hb call hc p hp
  have data := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp vd b hb)).2
  cases e : b.exit <;> rw [e] at hc data <;> cases hc
  have site := (Bool.and_eq_true_iff.mp data).1
  simp only [Option.any_eq_true,StorageCall.site,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at site
  obtain ⟨_,⟨_,_,rfl⟩,ok⟩ := site
  simp only [MidIR.StorageEffects.Site.valid,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.1.2 p hp

theorem all_placed {c : Code} (v : c.valid = true) : ∀ f ∈ c.functions.toList, Placed f := fun f hf =>
  placed (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 f hf)).1

/-- The characters of the name of a function, a module or a package. -/
def nameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'

structure Spelled (p : SourcePlace) : Prop where
  line : p.line < 2^32
  column : p.column < 2^32
  path : p.function ≠ []
  chars : ∀ part ∈ p.function, ∀ c ∈ part.toList, nameChar c = true

theorem spelled {p : SourcePlace} (h : p.valid = true) : Spelled p := by
  simp only [SourcePlace.valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨line,column⟩,path⟩,chars⟩,_⟩ := h
  exact ⟨line,column,by intro e; simp [e] at path,fun part hp => (chars part hp).2⟩

def text (p : SourcePlace) : String :=
  (toString p.line ++ ":" ++ toString p.column) ++ " in " ++ String.intercalate "::" p.function

theorem place_text (p : SourcePlace) : (placeText p).text = text p := by
  simp [placeText,Line.text,text,join_separated,Function.comp_def,String.append_assoc]

theorem report_text (ps : List SourcePlace) :
    (reportText ps).text = String.intercalate ", called at " (ps.map text) := by
  rw [reportText,Line.text,join_separated,List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => place_text p

theorem name_safe {p : SourcePlace} (h : Spelled p) {c : Char} (no : nameChar c = false)
    (sep : c ∉ "::".toList) : c ∉ (String.intercalate "::" p.function).toList := by
  apply intercalate_safe sep
  intro x hx hit
  rw [h.chars x hx c hit] at no
  contradiction

theorem text_safe {p : SourcePlace} (h : Spelled p) {c : Char} (no : nameChar c = false)
    (sep : c ∉ ":: in ".toList) : c ∉ (text p).toList := by
  have digit : c.isDigit = false := by
    simp only [nameChar,Char.isAlphanum,Bool.or_eq_false_iff] at no
    exact no.1.1.1.2
  have d := decimal_safe digit
  have name := name_safe h no (fun x => sep (by simp at x ⊢; simp [x]))
  simp only [text,String.toList_append,List.mem_append,d,name,or_false,false_or]
  intro bad
  exact sep (bad.elim (fun h => (by decide : ":".toList ⊆ ":: in ".toList) h)
    (fun h => (by decide : " in ".toList ⊆ ":: in ".toList) h))

theorem report_safe {ps : List SourcePlace} (h : ∀ p ∈ ps, p.valid = true) {c : Char}
    (no : nameChar c = false) (sep : c ∉ ":: in ".toList) (mark : c ∉ ", called at ".toList) :
    c ∉ (reportText ps).text.toList := by
  rw [report_text]
  apply intercalate_safe mark
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact text_safe (spelled (h p hp)) no sep

theorem position (n : Nat) (h : n < 2^32) : readPosition (toString n) = some n := by
  have size : (toString n).length ≤ 10 := (Nat.length_repr_le_iff (by decide : 0 < 10)).mpr (Nat.lt_trans h (by decide))
  simp only [readPosition,guard,size,↓reduceIte,bind,pure,Option.bind_some,decimal_toNat]

def readPlace (place : String) : Option SourcePlace := do
  let [position,name] := place.splitOn " in " | none
  let [line,column] := position.splitOn ":" | none
  return ⟨← readPosition line, ← readPosition column, name.splitOn "::"⟩

theorem place_read {p : SourcePlace} (h : Spelled p) : readPlace (text p) = some p := by
  have space := decimal_safe (c := ' ') rfl
  have colon := decimal_safe (c := ':') rfl
  have outer : (text p).splitOn " in " =
      [toString p.line ++ ":" ++ toString p.column,String.intercalate "::" p.function] := by
    apply FlowSplit.splitOn_simple _ _ _ ' ' "in ".toList rfl
    · simp only [String.toList_append,List.mem_append,space,or_false,false_or]
      decide
    · exact name_safe h (by decide) (by decide)
  have inner := FlowSplit.splitOn_simple (toString p.line) ":" (toString p.column) ':' [] rfl
    (colon _) (colon _)
  have name := FlowSplit.splitOn_intercalate_fresh "::" p.function h.path ':' [':'] rfl fun x hx hit => by
    have bad := h.chars x hx _ hit
    exact absurd bad (by decide)
  simp only [readPlace,outer,inner,name,position _ h.line,position _ h.column,bind,Option.bind_some,pure]

theorem places_read {ps : List SourcePlace} (h : ∀ p ∈ ps, p.valid = true) :
    (ps.map text).mapM readPlace = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.mapM_cons,place_read (spelled (h _ (.head _))),ih (fun x hx => h x (.tail _ hx))]
    rfl

def constant (i : Nat) (ps : List SourcePlace) : Line :=
  reportName i ++ [" = private constant [", toString (((reportText ps).map String.utf8ByteSize).sum + 1),
    " x i8] c\""] ++ reportText ps ++ ["\\00\""]

theorem line_some {i : Nat} {call : StorageCall} {l : Line} (h : reportLine i call = some l) :
    call.places ≠ [] ∧ l = constant i call.places := by
  unfold reportLine at h
  split at h
  · contradiction
  · rename_i some_
    exact ⟨fun e => some_ (by simp [e]),(Option.some.inj h).symm⟩

theorem line_none {i : Nat} {call : StorageCall} (h : reportLine i call = none) : call.places = [] := by
  unfold reportLine at h
  split at h
  · rename_i e; exact List.isEmpty_iff.mp e
  · contradiction

/-- The size of a report as its line prints it. -/
def size (ps : List SourcePlace) := toString (((reportText ps).map String.utf8ByteSize).sum + 1)

theorem constant_text (i : Nat) (ps : List SourcePlace) :
    (constant i ps).text = ("@vq_at" ++ toString i ++ " = private constant [" ++ size ps) ++ " x i8] c\"" ++
      ((reportText ps).text ++ "\\00\"") := by
  simp [constant,reportName,Line.text,size,String.append_assoc]

theorem constant_start (i : Nat) (ps : List SourcePlace) : (constant i ps).text.startsWith "@vq_at" := by
  rw [constant_text]
  simp

theorem report_read (i : Nat) {ps : List SourcePlace} (ne : ps ≠ []) (h : ∀ p ∈ ps, p.valid = true) :
    readReport (constant i ps).text = some ps := by
  have digit := decimal_safe (c := 'x') rfl
  have split := split_before ("@vq_at" ++ toString i ++ " = private constant [" ++ size ps) " x i8] c\""
    ((reportText ps).text ++ "\\00\"") ' ' 'x' " i8] c\"".toList rfl (by decide) (by
      simp only [size,String.toList_append,List.mem_append,digit,or_false]
      decide) (by
      intro hit
      have bad := hit.subset (by decide : ']' ∈ " x i8] c\"".toList)
      simp only [String.toList_append,List.mem_append,
        report_safe h (c := ']') (by decide) (by decide) (by decide),false_or] at bad
      revert bad
      decide)
  have back := strip "" (reportText ps).text "\\00\""
  rw [String.empty_append] at back
  have parts : (reportText ps).text.splitOn ", called at " = ps.map text := by
    rw [report_text]
    apply FlowSplit.splitOn_intercalate _ _ (by simp [ne]) ⟨',',_,rfl,by decide⟩
    intro x hx hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact text_safe (spelled (h p hp)) (c := ',') (by decide) (by decide) (hit.subset (by decide))
  rw [constant_text]
  simp only [readReport,split,back,parts,bind,Option.bind_some]
  exact places_read h

theorem index_read (i : Nat) (hi : i < 100000) {ps : List SourcePlace} (h : ∀ p ∈ ps, p.valid = true) :
    ∃ rest, (constant i ps).text.splitOn " = " = ("@vq_at" ++ toString i) :: rest ∧
      ExactLibrary.indexOf ("@vq_at" ++ toString i) "@vq_at" = some i := by
  have digit := decimal_safe (c := '=') rfl
  refine ⟨["private constant [" ++ size ps ++ " x i8] c\"" ++ ((reportText ps).text ++ "\\00\"")],?_,
    indexOf _ _ hi⟩
  · have split := split_second ("@vq_at" ++ toString i) " = "
      ("private constant [" ++ size ps ++ " x i8] c\"" ++ ((reportText ps).text ++ "\\00\"")) ' ' '=' [' '] rfl
      (by decide) (by
        simp only [String.toList_append,List.mem_append,digit,or_false]
        decide) (by
        simp only [size,String.toList_append,List.mem_append,digit,
          report_safe h (c := '=') (by decide) (by decide) (by decide),or_false,false_or]
        decide)
    rw [← split,constant_text]
    simp only [String.append_assoc]
    rfl

end VastitasOracle.FlowReports
