import VastitasKernel.MidIR.StorageGuards
import VastitasKernel.MidIR.StorageShaped

set_option autoImplicit false

/-! The guards and the actions of storage with run-time extents in MidIR.

The optimization phase tests the guards of the symbolic storage checker with
operations on unbounded integers. The tests of a guard give its value at every
valuation of the extents (`guard_tests`), a test keeps its value without the
comparisons that no run can change (`simplify_eval`), and an effect at the
extents of a run is the action of the checker (`effect_action`). The run of a
published module compares the same facts for its own extents. -/
namespace VastitasOracle.StorageShaped
open VastitasKernel VastitasKernel.Storage VastitasKernel.Storage.Shapes
open VastitasKernel.MidIR.StorageShaped

private theorem closed_eval (values other : Symbol → Int) : ∀ q : Quantity, q.closed = true → q.eval values = q.eval other
  | .extent (.literal _), _ => rfl
  | .extent (.slot _), h => by cases h
  | .apply op a b, h => by
    simp only [Quantity.closed, Bool.and_eq_true] at h
    cases op <;> simp only [Quantity.eval, closed_eval values other a h.1, closed_eval values other b h.2]

private theorem numbers_self (kind : MidIR.Comparison) (n m : Int) : kind.numbers n n = kind.numbers m m := by
  cases kind <;> simp [MidIR.Comparison.numbers]

/-- A test without the comparisons that no run can change has its value for all
extents. -/
theorem simplify_eval (values : Symbol → Int) (t : Test) : t.simplify.eval values = t.eval values := by
  induction t with
  | constant => rfl
  | compare kind a b =>
    simp only [Test.simplify]
    split
    next closed =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at closed
      rcases closed with rfl | closed
      · exact numbers_self kind _ _
      · simp only [Test.eval, closed_eval _ values a closed.1, closed_eval _ values b closed.2]
    next => rfl
  | and a b left right =>
    rw [Test.eval, ← left, ← right]
    simp only [Test.simplify]
    split <;> simp_all [Test.eval]
  | or a b left right =>
    rw [Test.eval, ← left, ← right]
    simp only [Test.simplify]
    split <;> simp_all [Test.eval]

theorem all_eval (values : Symbol → Int) : ∀ ts : List Test, (Test.all ts).eval values = ts.all (·.eval values)
  | [] => rfl
  | [t] => by simp [Test.all]
  | t :: u :: rest => by
    rw [Test.all, Test.eval, all_eval values (u :: rest)]
    · rfl
    · exact List.cons_ne_nil _ _

/-- The one test that a block makes for a list of conditions is their
conjunction. -/
theorem condition_eval (values : Symbol → Int) (ts : List Test) :
    (Test.all ts.eraseDups).simplify.eval values = ts.all (·.eval values) := by
  rw [simplify_eval, all_eval, Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_eraseDups]

private theorem narrow_range (n : Int) :
    (decide (0 ≤ n) && decide (n ≤ (byteLimit : Int))) = (narrowInt n).isSome := by
  unfold narrowInt narrowNat
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  repeat' split
  all_goals simp <;> omega

/-- The tests of the range of an extent accept the integers that the checker
narrows to a size. -/
theorem range_tests (values : Symbol → Int) (name : Symbol) :
    (rangeTests name).all (·.eval values) = (narrowInt (values name)).isSome := by
  simp only [rangeTests, List.all_cons, List.all_nil, Test.le, Test.eval, Quantity.eval, Quantity.literal,
    MidIR.Comparison.numbers, Bool.and_true]
  exact narrow_range _

private theorem extent_eval (values : Valuation) (e : Extent) :
    (Quantity.extent e).eval (fun name => (values name : Int)) = (e.eval values : Int) := by cases e <;> rfl

private theorem width_pos (scalar : Scalar) : 0 < scalar.width := by cases scalar <;> decide

private theorem literal_eval (values : Symbol → Int) (n : Nat) : (Quantity.literal n).eval values = n := rfl

private theorem compare_eval (values : Symbol → Int) (kind : MidIR.Comparison) (a b : Quantity) :
    (Test.compare kind a b).eval values = kind.numbers (a.eval values) (b.eval values) := rfl

private theorem last_byte (width rows columns leading : Nat) (some : rows ≠ 0) :
    (rows - 1) * width + (columns - 1) * (leading * width) + width = ((columns - 1) * leading + rows) * width := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

private theorem reach (width rows columns leading elements : Nat) (positive : 0 < width) (some : columns ≠ 0) :
    ((columns : Int) - 1) * leading + rows ≤ elements ↔
      ((columns - 1) * leading + rows) * width ≤ elements * width := by
  rw [Nat.mul_le_mul_right_iff positive]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some
  simp only [Nat.succ_eq_add_one, Int.natCast_add, Int.natCast_one, Int.add_sub_cancel, Nat.add_sub_cancel]
  rw [← Int.natCast_mul, ← Int.natCast_add, Int.ofNat_le]

/-- The tests of a guard give its value at every valuation of the extents. -/
theorem guard_tests (values : Valuation) (g : Guard) :
    (guardTests g).all (·.eval fun name => (values name : Int)) = g.eval values := by
  rw [Bool.eq_iff_iff]
  cases g with
  | bound size maximum =>
    simp [guardTests, Test.le, compare_eval, extent_eval, literal_eval, MidIR.Comparison.numbers, Guard.eval]
  | equal left right =>
    simp [guardTests, Test.eq, compare_eval, extent_eval, MidIR.Comparison.numbers, Guard.eval]
    omega
  | cell layout row column =>
    simp only [guardTests, List.all_cons, List.all_nil, Test.le, compare_eval, extent_eval, literal_eval,
      MidIR.Comparison.numbers, Guard.eval, Storage.Layout.InDomain, Storage.Layout.logicalRows,
      Storage.Layout.logicalColumns, Shapes.Layout.eval, Shapes.Layout.logicalRows, Shapes.Layout.logicalColumns]
    obtain ⟨rows, columns, leading, transposed⟩ := layout
    cases transposed <;> simp <;> omega
  | layout scalar elements layout =>
    simp only [guardTests, List.all_cons, List.all_nil, Test.le, Test.eq, extent_eval, literal_eval,
      MidIR.Comparison.numbers, Guard.eval, checkLayout, Storage.Layout.Valid, Shapes.Layout.eval,
      Storage.Layout.endByte, Storage.Layout.empty, Test.eval, Quantity.eval, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, and_true, beq_iff_eq, Int.ofNat_le, Int.natCast_inj, Nat.zero_mod, or_true, true_and,
      Nat.zero_le, Nat.zero_add]
    rw [Nat.le_div_iff_mul_le (width_pos scalar)]
    generalize layout.rows.eval values = rows
    generalize layout.columns.eval values = columns
    generalize layout.leading.eval values = leading
    generalize elements.eval values = size
    by_cases noRows : rows = 0
    · simp [noRows] <;> omega
    by_cases noColumns : columns = 0
    · simp [noColumns] <;> omega
    have far := reach scalar.width rows columns leading size (width_pos scalar) noColumns
    simp only [Int.natCast_one] at far ⊢
    simp only [noRows, noColumns, or_self, ite_false, false_or, last_byte _ _ _ _ noRows, ← far]
    omega

/-- The layouts that an effect keeps make it the action of the symbolic checker
at the extents of every run. -/
theorem effect_action (values : Valuation) (frame : Shapes.Frame) (action : Shapes.Action)
    {layouts : List Shapes.Layout} (read : views frame action = some layouts)
    (product : Option Shapes.Numerical.Product) :
    (⟨action, layouts, product⟩ : Effect).at values = Shapes.action values frame action := by
  cases action with
  | borrow name source access =>
    simp only [Effect.at, Shapes.action, Storage.Action.borrow.injEq, true_and, and_true]
    cases source with
    | owner name =>
      obtain ⟨allocation, found, rfl⟩ := Option.map_eq_some_iff.mp read
      simp [found]
    | loan name =>
      obtain ⟨layout, found, rfl⟩ := Option.map_eq_some_iff.mp read
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨loan, held, allocation, found, rfl⟩ := found
      simp [held, found]
  | _ => rfl

end VastitasOracle.StorageShaped
