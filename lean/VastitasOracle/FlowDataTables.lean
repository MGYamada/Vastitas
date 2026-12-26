import VastitasOracle.FlowData

set_option autoImplicit false

namespace VastitasOracle.FlowData
open VastitasKernel.LLVM ExactFlow Framing

/-- Incompatible prefixes cannot both start the same physical line. -/
def Distinct (a b : String) : Prop := ¬ (a.toList <+: b.toList ∨ b.toList <+: a.toList)
instance (a b : String) : Decidable (Distinct a b) := by unfold Distinct; infer_instance

theorem apart {line a : String} (h : line.startsWith a) (b : String)
    (d : Distinct a b) : line.startsWith b = false := by
  rw [String.startsWith_string_eq_false_iff]
  exact fun p => d (List.prefix_or_prefix_of_prefix (String.startsWith_string_iff.mp h) p)

theorem text_prefix (a : String) (xs : List String) : (Line.text (a :: xs)).startsWith a := by
  simp [Line.text]

theorem join_separated (sep : String) (xs : List Line) :
    String.join (separated sep xs) = String.intercalate sep (xs.map String.join) := by
  induction xs with
  | nil => simp [separated]
  | cons x xs ih =>
    cases xs with
    | nil => simp [separated]
    | cons y ys =>
      rw [separated,String.join_append,String.join_cons,ih,List.map_cons,List.map_cons,List.map_cons,
        String.intercalate_cons_cons,String.append_assoc]
      simp

theorem read_indices (p : String) (xs : List Nat) (h : ∀ x ∈ xs, x < 100000) :
    (xs.map (fun x => p ++ toString x)).mapM (ExactLibrary.indexOf · p) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,indexOf p x (h x (.head _)),ih (fun y hy => h y (.tail _ hy))]
    rfl

def dimensions (xs : List Nat) : Line := "; table" :: xs.flatMap fun n => [" ", toString n]

theorem dimension_text (xs : List Nat) :
    Line.text (dimensions xs) = "; table" ++ String.intercalate " " ("" :: xs.map toString) := by
  rw [dimensions,Line.text,String.join_cons]
  congr 1
  induction xs with
  | nil => simp
  | cons n ns ih =>
    rw [List.flatMap_cons,String.join_append,ih,List.map_cons,String.intercalate_cons_cons]
    simp only [String.join_cons,String.join_nil,String.append_empty,String.empty_append]
    cases ns with
    | nil => simp
    | cons m ms => simp [String.intercalate_cons_cons,String.append_assoc]

theorem dimensions_step (ts : Array FiniteTable) (xs : List Nat) (h : ∀ x ∈ xs, x < 100000) :
    tableStep (Line.text (dimensions xs)) (ts,none,none) = some (.yield (ts,some xs,none)) := by
  have head := text_prefix "; table" (dimensions xs).tail
  change (Line.text (dimensions xs)).startsWith "; table" at head
  have back := strip "; table" (String.intercalate " " ("" :: xs.map toString)) ""
  rw [String.append_empty,← dimension_text] at back
  have split := FlowSplit.splitOn_intercalate " " ("" :: xs.map toString) (by simp)
    ⟨' ',[],rfl,by simp⟩ (by
      intro x hx hin
      have ex := hin.subset (show ' ' ∈ " ".toList by decide)
      rcases List.mem_cons.mp hx with rfl | hx
      · simp at ex
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact decimal_safe rfl i ex)
  have read := read_indices "" xs h
  simp only [String.empty_append] at read
  simp only [tableStep,head,↓reduceIte,back,bind,Option.bind_some,split,List.tail_cons,read,pure]

def cell (n : Nat) : String := "i32 " ++ toString n

def wideRow (id : Nat) (rows : List Nat) : Line :=
  let cells := TableLoad.cells rows
  tableName id ++ [" = private unnamed_addr constant [", toString cells.length, " x i32] ["] ++
    separated ", " (cells.map fun n => ["i32 ", toString n]) ++ ["]"]

def wideHead (id n : Nat) : String :=
  "@vq_t" ++ toString id ++ " = private unnamed_addr constant [" ++ toString n

theorem wide_text (id : Nat) (rows : List Nat) :
    Line.text (wideRow id rows) = wideHead id (TableLoad.cells rows).length ++ " x i32] [" ++
      (String.intercalate ", " ((TableLoad.cells rows).map cell) ++ "]") := by
  simp only [Line.text,wideRow,String.join_append,join_separated,List.map_map]
  simp [wideHead,tableName,Function.comp_def,String.append_assoc]
  rfl

/-- A wide table ends with a sentinel for missing rows. The reader drops
this cell before applying the five-digit limit to the actual ordinals. -/
theorem wide_step (ts : Array FiniteTable) (id : Nat) (dims rows : List Nat)
    (small : ts.size < 4096) (h : ∀ x ∈ rows, x < 100000) :
    tableStep (Line.text (wideRow id rows)) (ts,some dims,none) =
      some (.yield (ts.push ⟨dims,rows⟩,none,none)) := by
  let cells := TableLoad.cells rows
  let rhs := String.intercalate ", " (cells.map cell)
  have start : (Line.text (wideRow id rows)).startsWith "@vq_t" := by
    rw [wide_text]
    simp [wideHead]
  have nope := apart start "; table" (by decide)
  have split := split_second (wideHead id cells.length) " x i32] [" (rhs ++ "]")
    ' ' 'x' " i32] [".toList rfl (by decide) (by
      simp only [wideHead,String.toList_append,List.mem_append,decimal_safe (c := 'x') rfl,or_false]
      decide) (by
      rw [String.toList_append,List.mem_append,not_or]
      refine ⟨intercalate_safe (by decide) ?_,by decide⟩
      intro x hx
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
      simp only [cell,String.toList_append,List.mem_append,decimal_safe (c := 'x') rfl,or_false]
      decide)
  have back := strip "" rhs "]"
  rw [String.empty_append] at back
  have parts := FlowSplit.splitOn_intercalate ", " (cells.map cell)
    (by simp [cells, TableLoad.cells]) ⟨',',[' '],rfl,by decide⟩ (by
      intro x hx hin
      have ex := hin.subset (show ',' ∈ ", ".toList by decide)
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
      revert ex
      simp only [cell,String.toList_append,List.mem_append,decimal_safe (c := ',') rfl,or_false]
      decide)
  have header := wide_text id rows
  change _ = wideHead id cells.length ++ " x i32] [" ++ (rhs ++ "]") at header
  rw [← header] at split
  change rhs.splitOn ", " = _ at parts
  have last : (cells.map cell).dropLast = rows.map cell := by
    simp [cells,TableLoad.cells]
  have indices : (rows.map cell).mapM (ExactLibrary.indexOf · "i32 ") = some rows :=
    read_indices _ _ h
  simp only [tableStep,nope,start,Bool.false_eq_true,↓reduceIte,split,guard,small,bind,Option.bind_some,
    back,parts,last,indices,pure]

def TableIdle (p : String) := Distinct p "; table" ∧ Distinct p "@vq_t" ∧
  Distinct p "define internal i32 @vq_t"
instance (p : String) : Decidable (TableIdle p) := by unfold TableIdle; infer_instance

theorem table_idle {line a : String} (head : line.startsWith a) (idle : TableIdle a)
    (ts : Array FiniteTable) (dims : Option (List Nat)) :
    tableStep line (ts,dims,none) = some (.yield (ts,dims,none)) := by
  simp only [tableStep,apart head _ idle.1,apart head _ idle.2.1,apart head _ idle.2.2,Bool.false_eq_true,
    ↓reduceIte]
  rfl

def ScanIdle (p : String) := TableIdle p ∧ Distinct p "miss:" ∧ Distinct p "  ret i32 "
instance (p : String) : Decidable (ScanIdle p) := by unfold ScanIdle; infer_instance

theorem scan_idle {line a : String} (head : line.startsWith a) (idle : ScanIdle a)
    (ts : Array FiniteTable) (dims : List Nat) (rows : Array Nat) :
    tableStep line (ts,some dims,some rows) = some (.yield (ts,some dims,some rows)) := by
  have ne : (line == "miss:") = false := by
    have e := apart head _ idle.2.1
    apply beq_eq_false_iff_ne.mpr
    intro eq
    simp [eq] at e
  simp only [tableStep,apart head _ idle.1.1,apart head _ idle.1.2.1,apart head _ idle.1.2.2,
    ne,apart head _ idle.2.2,Bool.false_eq_true,↓reduceIte]
  rfl

def defineRow (id : Nat) : Line := "define internal i32 " :: tableName id ++ ["(i32 %row) {"]
def rowCase (item : Nat × Nat) : Line :=
  ["    i32 ", toString item.1, ", label %r", toString item.1]
def returnRow (item : Nat × Nat) : List Line :=
  [["r", toString item.1, ":"], ["  ret i32 ", toString item.2]]

theorem define_step (ts : Array FiniteTable) (id : Nat) (dims : List Nat)
    (small : ts.size < 4096) :
    tableStep (Line.text (defineRow id)) (ts,some dims,none) =
      some (.yield (ts,some dims,some #[])) := by
  have head : (Line.text (defineRow id)).startsWith "define internal i32 @vq_t" := by
    simp only [Line.text,defineRow,tableName,List.cons_append,List.nil_append,String.join_cons]
    rw [← String.append_assoc]
    exact String.startsWith_string_iff.mpr (by
      rw [String.toList_append]
      exact ⟨_,rfl⟩)
  simp only [tableStep,apart head "; table" (by decide),apart head "@vq_t" (by decide),
    head,Bool.false_eq_true,↓reduceIte,guard,small]
  rfl

theorem ret_step (ts : Array FiniteTable) (dims : List Nat) (rows : Array Nat)
    (ord : Nat) (h : ord < 100000) :
    tableStep (Line.text ["  ret i32 ",toString ord]) (ts,some dims,some rows) =
      some (.yield (ts,some dims,some (rows.push ord))) := by
  have head := text_prefix "  ret i32 " [toString ord]
  have ne : (Line.text ["  ret i32 ",toString ord] == "miss:") = false := by
    have e := apart head "miss:" (by decide)
    apply beq_eq_false_iff_ne.mpr
    intro eq
    rw [eq] at e; simp at e
  have back := indexOf "  ret i32 " ord h
  have spell : Line.text ["  ret i32 ",toString ord] = "  ret i32 " ++ toString ord := by simp [Line.text]
  rw [← spell] at back
  simp only [tableStep,apart head "; table" (by decide),apart head "@vq_t" (by decide),
    apart head "define internal i32 @vq_t" (by decide),head,ne,Bool.false_eq_true,↓reduceIte,back]
  rfl

theorem narrow_rows (ts : Array FiniteTable) (dims : List Nat) (rows : Array Nat)
    (cases : List (Nat × Nat)) (h : ∀ x ∈ cases, x.2 < 100000) :
    Steps tableStep ((cases.flatMap returnRow).map Line.text) (ts,some dims,some rows)
      (ts,some dims,some (rows.toList ++ cases.map Prod.snd).toArray) := by
  induction cases generalizing rows with
  | nil => simp only [List.map_nil,List.flatMap_nil,List.append_nil,Array.toArray_toList]; exact .nil
  | cons x xs ih =>
    have t := ih (rows.push x.2) (fun y hy => h y (.tail _ hy))
    rw [Array.toList_push,List.append_assoc,List.singleton_append] at t
    exact .cons (scan_idle (text_prefix "r" [toString x.1,":"]) (by decide) _ _ _)
      (.cons (ret_step _ _ _ _ (h _ (.head _))) t)

theorem miss_step (ts : Array FiniteTable) (dims : List Nat) (rows : Array Nat) :
    tableStep "miss:" (ts,some dims,some rows) =
      some (.yield (ts.push ⟨dims,rows.toList⟩,none,none)) := by
  simp only [tableStep,show "miss:".startsWith "; table" = false by decide,
    show "miss:".startsWith "@vq_t" = false by rw [String.startsWith_string_eq_false_iff]; decide,
    show "miss:".startsWith "define internal i32 @vq_t" = false by decide,
    beq_self_eq_true,Bool.false_eq_true,↓reduceIte]
  rfl

/-- The narrow printer emits a switch. The reader collects each return
value up to the miss label, then ignores the fallback return. -/
theorem narrow_step (ts : Array FiniteTable) (id : Nat) (t : FiniteTable)
    (small : ts.size < 4096) (hd : ∀ x ∈ t.dims, x < 100000)
    (hr : ∀ x ∈ t.rows, x < 100000) :
    Steps tableStep ((tableLines true id t).map Line.text)
      (ts,none,none) (ts.push t,none,none) := by
  let cases := TableLoad.cases t.rows
  have cases_eq : cases.map Prod.snd = t.rows := by
    simp [cases,TableLoad.cases,Function.comp_def]
  have rows := narrow_rows ts t.dims #[] cases (fun x hx => hr x.2 (cases_eq ▸ List.mem_map_of_mem hx))
  rw [cases_eq,Array.toList_empty,List.nil_append] at rows
  have branches : Steps tableStep ((cases.map rowCase).map Line.text)
      (ts,some t.dims,some #[]) (ts,some t.dims,some #[]) := by
    apply steps_skip
    intro x hx
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp hxs
    exact scan_idle (text_prefix "    i32 " [toString item.1,", label %r",toString item.1]) (by decide) _ _ _
  have miss := miss_step ts t.dims t.rows.toArray
  rw [List.toList_toArray] at miss
  change Steps tableStep (([dimensions t.dims,defineRow id,["  switch i32 %row, label %miss ["]] ++
    cases.map rowCase ++ [["  ]"]] ++ cases.flatMap returnRow ++
    [["miss:"],["  ret i32 ",toString TableLoad.missing],["}"]]).map Line.text) _ _
  simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  refine .cons (dimensions_step _ _ hd) (.cons (define_step _ _ _ small)
    (.cons (scan_idle (text_prefix "  switch i32 %row, label %miss [" []) (by decide) _ _ _) ?_))
  rw [List.append_assoc,List.append_assoc]
  refine steps_append branches (.cons (scan_idle (text_prefix "  ]" []) (by decide) _ _ _) ?_)
  change Steps tableStep (((cases.flatMap returnRow).map Line.text) ++
    [Line.text ["miss:"],Line.text ["  ret i32 ",toString TableLoad.missing],Line.text ["}"]]) _ _
  refine steps_append rows (.cons miss ?_)
  exact .cons (table_idle (text_prefix "  ret i32 " _) (by decide) _ _)
    (.cons (table_idle (text_prefix "}" []) (by decide) _ _) .nil)

theorem table_step (ts : Array FiniteTable) (narrow : Bool) (id : Nat) (t : FiniteTable)
    (small : ts.size < 4096) (valid : t.valid = true) :
    Steps tableStep ((tableLines narrow id t).map Line.text)
      (ts,none,none) (ts.push t,none,none) := by
  simp only [FiniteTable.valid,Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
  have hd : ∀ x ∈ t.dims, x < 100000 := fun x hx => Nat.lt_of_le_of_lt (valid.1.1.2 x hx) (by decide)
  have hr : ∀ x ∈ t.rows, x < 100000 := fun x hx => Nat.lt_trans (valid.1.2 x hx) (by decide)
  cases narrow with
  | false => exact .cons (dimensions_step _ _ hd) (.cons (wide_step _ id _ _ small hr) .nil)
  | true => exact narrow_step _ _ _ small hd hr

theorem tables_steps (narrow : Bool) (id : Nat) (ts : Array FiniteTable) (xs : List FiniteTable)
    (small : ts.size + xs.length ≤ 4096) (valid : ∀ t ∈ xs, t.valid = true) :
    Steps tableStep ((tablesLines narrow xs id).map Line.text) (ts,none,none)
      ((ts.toList ++ xs).toArray,none,none) := by
  induction xs generalizing id ts with
  | nil => simp only [tablesLines,List.map_nil,List.append_nil,Array.toArray_toList]; exact .nil
  | cons t xs ih =>
    rw [List.length_cons] at small
    have rest := ih (id+1) (ts.push t) (by rw [Array.size_push]; omega)
      (fun x hx => valid x (.tail _ hx))
    rw [Array.toList_push,List.append_assoc,List.singleton_append] at rest
    rw [tablesLines,List.map_append]
    exact steps_append (table_step _ _ _ _ (by omega) (valid t (.head _))) rest

def OutputIdle (p : String) := Distinct p "; println " ∧ Distinct p "@show"
instance (p : String) : Decidable (OutputIdle p) := by unfold OutputIdle; infer_instance

def OtherIdle (p : String) := OutputIdle p ∧ Distinct p "@p" ∧ Distinct p "@vq_diag"
instance (p : String) : Decidable (OtherIdle p) := by unfold OtherIdle; infer_instance

def Tagged (P : String → Prop) (s : String) := ∃ a : String, s.startsWith a = true ∧ P a

theorem tag {P : String → Prop} {a : String} {xs : List String} (h : P a) : Tagged P (Line.text (a :: xs)) :=
  ⟨a,text_prefix a xs,h⟩

theorem table_tags (narrow : Bool) (id : Nat) (t : FiniteTable)
    (x : Line) (hx : x ∈ tableLines narrow id t) : Tagged OtherIdle (Line.text x) := by
  cases narrow with
  | false =>
    change x ∈ [dimensions t.dims,wideRow id t.rows] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact tag (a := "; table") (by decide)
    · obtain rfl := List.mem_singleton.mp hx
      exact tag (a := "@vq_t") (by decide)
  | true =>
    let cases := TableLoad.cases t.rows
    change x ∈ [dimensions t.dims,defineRow id,["  switch i32 %row, label %miss ["]] ++
      cases.map rowCase ++ [["  ]"]] ++ cases.flatMap returnRow ++
      [["miss:"],["  ret i32 ",toString TableLoad.missing],["}"]] at hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_flatMap,returnRow] at hx
    rcases hx with (((((rfl | rfl | rfl) | ⟨_,_,rfl⟩) | rfl) | ⟨_,_,rfl | rfl⟩) | rfl | rfl | rfl)
    all_goals apply tag; decide

theorem tables_tags (narrow : Bool) (id : Nat) (xs : List FiniteTable)
    (x : Line) (hx : x ∈ tablesLines narrow xs id) : Tagged OtherIdle (Line.text x) := by
  induction xs generalizing id with
  | nil => simp [tablesLines] at hx
  | cons t xs ih =>
    rw [tablesLines] at hx
    exact (List.mem_append.mp hx).elim (table_tags narrow id t x) (ih (id+1))

end VastitasOracle.FlowData
