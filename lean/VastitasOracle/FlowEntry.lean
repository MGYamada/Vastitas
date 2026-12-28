import VastitasOracle.FlowPieces
import VastitasOracle.FlowData

set_option autoImplicit false
set_option maxRecDepth 4096
namespace VastitasOracle.FlowEntry
open VastitasKernel LLVM ExactFlow Framing FlowPieces FlowSplit

theorem entry_lt (c : Code) (v : c.valid = true) {i} (e : c.entry = some i) :
    i < 4096 := by
  have bound := Code.function_bound v
  simp only [Code.valid,Code.validFrame,e,Bool.and_eq_true] at v
  have h := v.1.1.1.1.2.1
  unfold Code.validEntry at h
  cases he : c.functions[i]? with
  | none => simp [he, Id.run] at h
  | some f => exact Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp he).choose bound

private def headText (start prim effects status exchange : Bool) : String :=
  "\nentry:\n" ++ (if start then
    "  call void " ++ (if prim then "@vastitas_initialize_v1()"
     else "@vastitas_initialize_primitives_v1()") ++ "\n" else "") ++
  (if effects then "  %arena = call ptr @vq_storage_new(i64 " ++ toString Storage.byteLimit ++
    ")\n  %created = icmp ne ptr %arena, null\n  br i1 %created, label %run, label %failed\nrun:\n" ++
      (if exchange then "  %xfer = alloca [16 x i8], align 16\n" else "")
    else "") ++ (if status then "  %status = call i32" else "  %result = call ptr")

private def tailText (effects status empty exchange : Bool) : String :=
  (if effects then "ptr %arena" ++ (if exchange then ", ptr %xfer" else "") ++ ")\n  call void @vstorage_delete(ptr %arena)\n" ++
    (if status then "" else "  %done = icmp ne ptr %result, null\n  br i1 %done, label %exit, label %failed\nexit:\n")
    else ")\n") ++
  (if status then "" else "  %status = call i32 @vastitas_exit_status_v1(ptr %result)\n") ++
  (if empty then "  ret i32 %status\n" else
    "  %final = call i32 @vastitas_output_finish_v1(i32 %status)\n  ret i32 %final\n") ++
  (if effects then "failed:\n  ret i32 1\n" else "") ++ "}\n"

private def after (i : Nat) (eff st empty exchange : Bool) := toString i ++ "(" ++ tailText eff st empty exchange

private theorem render_cons (l : Line) (ls : List Line) :
    render (l :: ls) = l.text ++ "\n" ++ render ls := by
  simp only [render, List.map_cons, String.join_cons]

private theorem render_nil : render [] = "" := rfl

private theorem main_shape (c : Code) {i} (e : c.entry = some i) :
    closing c = [utf (headText (c.boxed || !c.outputs.isEmpty) c.primitives.isEmpty
      (c.functions[i]?.any Func.effects) (c.printsStatus i) (c.functions[i]?.any Func.exchanges) ++ " @vq_f" ++
      after i (c.functions[i]?.any Func.effects) (c.printsStatus i) c.outputs.isEmpty (c.functions[i]?.any Func.exchanges))] := by
  unfold closing Code.mainLines
  rw [e]
  simp only [Option.map_some, Option.getD_some,initializer]
  cases c.functions[i]?.any Func.effects <;> cases c.printsStatus i <;>
    cases c.functions[i]?.any Func.exchanges <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.tail_cons,
      render_append, apply_ite render, render_cons, render_nil, Line.text, fnName, String.join_cons,
      String.join_nil, String.append_empty, headText, tailText, after, String.append_assoc] <;> rfl

/-- To find the entry call, it suffices to distinguish `vq_f` from the
single possible use of `vq_storage_new`. Skip every prefix without `q`. -/
private theorem skip {a b : List Char} (ha : 'q' ∉ a)
    (h : ['q', '_', 'f'] <:+: a ++ b) : ['q', '_', 'f'] <:+: b := by
  induction a with
  | nil => exact h
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at ha
    apply ih ha.2
    exact (List.infix_cons_iff.mp h).resolve_left fun p => ha.1 (List.cons_prefix_cons.mp p).1

private theorem storage_safe {t : List Char} (ht : 'q' ∉ t) :
    ¬ ['q', '_', 'f'] <:+: "  %arena = call ptr @vq_storage_new(i64 ".toList ++ t := by
  intro h
  have h' : ['q', '_', 'f'] <:+: 'q' :: '_' :: 's' :: ("torage_new(i64 ".toList ++ t) :=
    skip (a := "  %arena = call ptr @v".toList)
      (b := 'q' :: '_' :: 's' :: ("torage_new(i64 ".toList ++ t)) (by decide) h
  have nh := (List.infix_cons_iff.mp h').resolve_left (by simp)
  have rest : 'q' ∉ '_' :: 's' :: ("torage_new(i64 ".toList ++ t) := by simp [ht]
  exact rest (nh.subset (by decide))

private theorem mem_ite {p : Prop} [Decidable p] {a b : String} :
    'q' ∈ (if p then a else b).toList ↔ (p ∧ 'q' ∈ a.toList) ∨ (¬ p ∧ 'q' ∈ b.toList) := by
  by_cases hp : p <;> simp [hp]

private theorem safe_head (a b c d x : Bool) :
    ¬ " @vq_f".toList <:+: (headText a b c d x).toList := by
  intro h
  have m := (show ['q', '_', 'f'] <:+: " @vq_f".toList from ⟨" @v".toList, [], rfl⟩).trans h
  simp only [headText, String.toList_append, List.append_assoc] at m
  have m' := skip (by decide +kernel) m
  have m'' := skip (by simp [mem_ite]) m'
  cases c with
  | true =>
    simp only [↓reduceIte, String.toList_append, List.append_assoc] at m''
    refine storage_safe ?_ m''
    simp [mem_ite]
    simpa using FlowData.decimal_safe (c := 'q') rfl Storage.byteLimit
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, String.toList_empty, List.nil_append] at m''
    have hq : 'q' ∉ (if d then "  %status = call i32" else "  %result = call ptr").toList := by
      simp [mem_ite]
    exact hq (m''.subset (by decide))

private theorem safe_tail (i : Nat) (a b empty x : Bool) :
    ¬ " @vq_f".toList <:+: (after i a b empty x).toList := by
  have safe : 'q' ∉ (after i a b empty x).toList := by
    simp [after, tailText, mem_ite]
    simpa using FlowData.decimal_safe (c := 'q') rfl i
  exact fun h => safe (h.subset (by decide))

theorem main_entry (c : Code) (v : c.valid = true) : Entry (closing c) c.entry := by
  cases e : c.entry with
  | none => simp [closing,e,Entry]
  | some i =>
    rw [main_shape c e]
    have hi := entry_lt c v e
    let eff := c.functions[i]?.any Func.effects
    let status := c.printsStatus i
    obtain ⟨rest,h⟩ := splitOn_first (toString i) "(" (tailText eff status c.outputs.isEmpty (c.functions[i]?.any Func.exchanges))
      ⟨'(',[],rfl,by simp⟩ (fun k => FlowData.decimal_safe (c := '(') rfl i (k.subset (by decide)))
    refine ⟨_,_,_,_,rest,i,rfl,splitOn_pair _ _ _ (by decide)
      (clear_of_unbordered _ ⟨' ',"@vq_f".toList,rfl,by decide⟩ (safe_head _ _ _ _ _)) (safe_tail _ _ _ _ _),h,?_,rfl⟩
    simpa only [String.empty_append] using FlowData.indexOf "" i (by omega)
end VastitasOracle.FlowEntry
