import VastitasOracle.FlowSections

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFlow.Framing
open ExactLibrary Indexed.Core.Semantics

abbrev Outputs := Array (Nat × Option String)
abbrev Calls := Array PrimitiveCall
abbrev Tables := Array FiniteTable × Option (List Nat) × Option (Array Nat)
abbrev Diagonals := Array (List UInt64)

/-- The four transition functions below must agree definitionally with the
four loops in the implementation. Their equations are checked by reflexivity. -/
def outputStep (line : String) (outputs : Outputs) : Option (ForInStep Outputs) := do
  let finish (out : Outputs) : Option (ForInStep Outputs) := do
    guard (out.size ≤ 4096)
    return .yield out
  if line.startsWith "; println " then
    finish (outputs.push (← indexOf line "; println ", none))
  else if line.startsWith "@show" then
    let [name, rhs] := line.splitOn " = private constant [" | none
    let [_, quoted] := rhs.splitOn " x i8] c\"" | none
    let data := (← strip quoted "" "\"").toUTF8
    guard (data.size % 3 == 0)
    let mut bytes := ByteArray.empty
    for i in [:data.size / 3] do
      guard (data[3*i]? == some 92)
      bytes := bytes.push (← Bytes.parseByte (← data[3*i+1]?) (← data[3*i+2]?))
    finish (outputs.push (← indexOf name "@show", some (← String.fromUTF8? bytes)))
  else finish outputs

def primitiveStep (line : String) (calls : Calls) : Option (ForInStep Calls) := do
  if line.startsWith "@p" then
    let [_,quoted] := line.splitOn " x i8] c\"" | none
    guard (calls.size < 4096)
    return .yield (calls.push (← PrimitiveCall.decode (← strip quoted "" "\\00\"")))
  else return .yield calls

def tableStep (line : String) (s : Tables) : Option (ForInStep Tables) := do
  let (tables,dims,returned) := s
  if line.startsWith "; table" then
    return .yield (tables,some (← ((← strip line "; table" "").splitOn " ").tail.mapM (indexOf · "")),returned)
  else if line.startsWith "@vq_t" then
    let [_,cells] := line.splitOn " x i32] [" | none
    guard (tables.size < 4096)
    let rows := ((← strip cells "" "]").splitOn ", ").dropLast
    return .yield (tables.push ⟨← dims, ← rows.mapM (indexOf · "i32 ")⟩,none,returned)
  else if line.startsWith "define internal i32 @vq_t" then
    guard (tables.size < 4096)
    return .yield (tables,dims,some #[])
  else if let some rows := returned then
    if line == "miss:" then return .yield (tables.push ⟨← dims, rows.toList⟩,none,none)
    else if line.startsWith "  ret i32 " then
      return .yield (tables,dims,some (rows.push (← indexOf line "  ret i32 ")))
    else return .yield s
  else return .yield s

def diagonalStep (line : String) (tables : Diagonals) : Option (ForInStep Diagonals) := do
  if line.startsWith "@vq_diag" then
    return .yield (tables.push (← DiagonalConstant.readLine tables.size line))
  else return .yield tables

theorem output_eq (p : String) :
    readOutputs p = (forIn (p.splitOn "\n") #[] outputStep >>= fun t => pure t) := by rfl

theorem primitive_eq (p : String) :
    readPrimitives p = (forIn (p.splitOn "\n") #[] primitiveStep >>= fun t => pure t) := by rfl

theorem table_eq (p : String) :
    readTables p = (do let t ← forIn (p.splitOn "\n") (#[],none,none) tableStep; pure t.1) := by rfl

theorem diagonal_eq (p : String) :
    readDiagonals p = (forIn (p.splitOn "\n") #[] diagonalStep >>= fun t => pure t) := by rfl

private theorem output_bound (x : String) (s : Outputs) (t : ForInStep Outputs)
    (h : outputStep x s = some t) : ∃ o, t = .yield o ∧ o.size ≤ 4096 := by
  unfold outputStep at h
  dsimp only at h
  simp only [bind, Option.bind, pure, guard] at h
  repeat' first | contradiction | cases h | dsimp only at h | split at h
  all_goals simp_all

private theorem output_next (x : String) (s t : Outputs) (h : outputStep x s = some (.done t)) : False := by
  obtain ⟨_,he,_⟩ := output_bound _ _ _ h
  contradiction

private theorem primitive_next (x : String) (s t : Calls) : primitiveStep x s = some (.done t) → False := by
  intro h
  unfold primitiveStep at h
  simp only [bind, Option.bind, pure] at h
  repeat' first | contradiction | cases h | dsimp only at h | split at h

private theorem table_next (x : String) (s t : Tables) : tableStep x s = some (.done t) → False := by
  intro h
  obtain ⟨a,b,c⟩ := s
  unfold tableStep at h
  dsimp only at h
  simp only [bind, Option.bind, pure] at h
  repeat' first | contradiction | cases h | dsimp only at h | split at h

private theorem diagonal_next (x : String) (s t : Diagonals) : diagonalStep x s = some (.done t) → False := by
  intro h
  unfold diagonalStep at h
  simp only [bind, Option.bind, pure] at h
  repeat' first | contradiction | cases h | dsimp only at h | split at h

theorem outputs_iff (p : String) (o : Outputs) :
    readOutputs p = some o ↔ Steps outputStep (p.splitOn "\n") #[] o := by
  rw [output_eq, bind_pure, steps_iff _ output_next]

theorem primitives_iff (p : String) (o : Calls) :
    readPrimitives p = some o ↔ Steps primitiveStep (p.splitOn "\n") #[] o := by
  rw [primitive_eq, bind_pure, steps_iff _ primitive_next]

theorem tables_iff (p : String) (o : Array FiniteTable) :
    readTables p = some o ↔ ∃ t, Steps tableStep (p.splitOn "\n") (#[],none,none) t ∧ t.1 = o := by
  rw [table_eq]
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, steps_iff _ table_next]

theorem diagonals_iff (p : String) (o : Diagonals) :
    readDiagonals p = some o ↔ Steps diagonalStep (p.splitOn "\n") #[] o := by
  rw [diagonal_eq, bind_pure, steps_iff _ diagonal_next]

theorem Steps.outputs_bound {xs : List String} {s t : Outputs}
    (h : Steps outputStep xs s t) (init : s.size ≤ 4096) : t.size ≤ 4096 := by
  induction h with
  | nil => exact init
  | cons h _ ih =>
    obtain ⟨_,he,b⟩ := output_bound _ _ _ h
    cases he
    exact ih b

end VastitasKernel.LLVM.ExactFlow.Framing
