import VastitasKernel.LLVM.ExactFlowExecution
import VastitasOracle.FiniteLookupLayout
import VastitasOracle.FiniteOpposite

set_option autoImplicit false

/-! The instructions that read a finite table compute the row of the table. The
model of an instruction uses the words of LLVM, so an argument outside its axis
and a product above 2^32 are covered. -/
namespace VastitasOracle.TableLoad
open VastitasKernel VastitasKernel.Indexed VastitasKernel.LLVM
open LLVM.TableLoad
open Indexed.FiniteLookup (Layout decodeKey)

/-- Word-level address arithmetic, with one unsigned range check per coordinate. -/
def wordAddress : UInt32 → List Nat → List UInt32 → Option UInt32
  | acc, [], [] => some acc
  | acc, w :: ws, d :: ds =>
    if d < w.toUInt32 then wordAddress (acc * w.toUInt32 + d) ws ds else none
  | _, _, _ => none

private theorem address_bound (dims digits : List Nat) {n : Nat}
    (ok : (Layout.ofWidths dims).address digits = some n) : n < dims.prod := by
  induction dims generalizing digits n with
  | nil => cases digits <;> simp_all [Layout.ofWidths, Layout.address]
  | cons w ws ih =>
    cases digits with
    | nil => simp [Layout.ofWidths,Layout.address] at ok
    | cons d ds =>
      by_cases h : d < w
      · cases tail : (Layout.ofWidths ws).address ds with
        | none => simp [Layout.ofWidths,Layout.address,h,tail,guard] at ok
        | some k =>
          have b := ih ds tail
          simp [Layout.ofWidths,Layout.address,h,tail,guard] at ok
          subst n
          have le := Nat.mul_le_mul_right ws.prod (show d+1 ≤ w from h)
          simp only [List.prod_cons]
          rw [Nat.add_mul, Nat.one_mul] at le
          omega
      · simp [Layout.ofWidths,Layout.address,h,guard,failure] at ok

private theorem wordAddress_eq (dims : List Nat) (digits : List UInt32) (acc : UInt32)
    (bounds : ∀ w ∈ dims, w ≤ 4096) :
    wordAddress acc dims digits =
      ((Layout.ofWidths dims).address (digits.map UInt32.toNat)).map
        (fun n => acc * dims.prod.toUInt32 + n.toUInt32) := by
  induction dims generalizing digits acc with
  | nil => cases digits <;> simp [wordAddress,Layout.ofWidths,Layout.address]
  | cons w ws ih =>
    cases digits with
    | nil => rfl
    | cons d ds =>
      have cap := bounds w (by simp)
      have small : w.toUInt32.toNat = w := Nat.mod_eq_of_lt (by omega)
      by_cases inside : d.toNat < w
      · have h : d < w.toUInt32 := by simpa [UInt32.lt_iff_toNat_lt,small] using inside
        simp only [wordAddress, h, ite_true]
        rw [ih _ _ (fun k mem => bounds k (by simp [mem]))]
        cases addr : (Layout.ofWidths ws).address (ds.map UInt32.toNat) with
        | none => simp [Layout.ofWidths,Layout.address,inside,guard,addr]
        | some n =>
          simp [Layout.ofWidths,Layout.address,inside,guard,addr, UInt32.ofNat_add, UInt32.ofNat_mul,
            UInt32.add_mul, UInt32.mul_assoc, UInt32.add_assoc]
      · have h : ¬d < w.toUInt32 := by simpa [UInt32.lt_iff_toNat_lt,small] using inside
        simp [wordAddress,h,Layout.ofWidths,Layout.address,inside,guard,failure]

theorem word_address_exact (dims : List Nat) (digits : List UInt32) (widths : ∀ w ∈ dims, w ≤ 4096)
    (rows : dims.prod ≤ 4096) :
    (wordAddress 0 dims digits).map UInt32.toNat =
      (Layout.ofWidths dims).address (digits.map UInt32.toNat) := by
  rw [wordAddress_eq _ _ _ widths]
  cases found : (Layout.ofWidths dims).address (digits.map UInt32.toNat) with
  | none => rfl
  | some n =>
    have hn := address_bound _ _ found
    have small : n.toUInt32.toNat = n := Nat.mod_eq_of_lt (by omega)
    simp [small]

/-! ## Registers -/

private def assigned (regs : Registers) (dst : Reg) (v : LLVM.TableLoad.Value) : Registers :=
  fun r => if r = dst then some v else regs r

private theorem write_fresh {regs : Registers} {dst : Reg} (v : LLVM.TableLoad.Value) (fresh : regs dst = none) :
    write regs dst v = some (assigned regs dst v) := by
  simp [write, fresh]; rfl

private theorem read_set {args : List UInt32} {regs : Registers} {dst : Reg} {a : LLVM.TableLoad.Operand}
    {v u : LLVM.TableLoad.Value} (fresh : regs dst = none) (found : operand args regs a = some v) :
    operand args (assigned regs dst u) a = some v := by
  cases a with
  | arg _ | word _ => exact found
  | reg r =>
    have other : r ≠ dst := fun same => by
      subst same
      simp [operand, fresh] at found
    simpa [operand, assigned, other] using found

private theorem read_here (args : List UInt32) (regs : Registers) (dst : Reg) (v : LLVM.TableLoad.Value) :
    operand args (assigned regs dst v) (.reg dst) = some v := by simp [operand, assigned]

private theorem steps_append (args : List UInt32) (ys : List Instr) : ∀ (xs : List Instr) (regs : Registers),
    steps args regs (xs ++ ys) = (steps args regs xs).bind (steps args · ys)
  | [], _ => rfl
  | x :: xs, regs => by
    simp only [List.cons_append, steps]
    cases step args regs x with
    | none => rfl
    | some regs => simpa using steps_append args ys xs regs

/-- The registers of the axes from `axis` on, and the one of the row, are free. -/
private def Free (regs : Registers) (axis : Nat) : Prop :=
  regs .row = none ∧ ∀ j, axis ≤ j →
    regs (.ok j) = none ∧ regs (.inside j) = none ∧ regs (.base j) = none ∧ regs (.index j) = none

private theorem word_of {args : List UInt32} {regs : Registers} {a : LLVM.TableLoad.Operand} {n : UInt32}
    (h : operand args regs a = some (.word n)) : readWord args regs a = some n := by simp [readWord, h]

private theorem bit_of {args : List UInt32} {regs : Registers} {a : LLVM.TableLoad.Operand} {b : Bool}
    (h : operand args regs a = some (.bit b)) : readBit args regs a = some b := by simp [readBit, h]

/-- The four instructions of an axis. -/
private theorem push_step {args : List UInt32} {start regs : Registers} {a : Address} {width axis : Nat}
    {inside : Bool} {n d : UInt32} (ran : steps args start a.instrs = some regs)
    (bit : operand args regs a.inside = some (.bit inside)) (word : operand args regs a.index = some (.word n))
    (arg : args[axis]? = some d) (free : Free regs axis) :
    ∃ regs', steps args start (a.push width axis).instrs = some regs' ∧
      operand args regs' (a.push width axis).inside = some (.bit (inside && decide (d < width.toUInt32))) ∧
      operand args regs' (a.push width axis).index = some (.word (n * width.toUInt32 + d)) ∧ Free regs' (axis + 1) := by
  obtain ⟨noRow, none_⟩ := free
  obtain ⟨noOk, noInside, noBase, noIndex⟩ := none_ axis (Nat.le_refl _)
  let r1 := assigned regs (.ok axis) (.bit (decide (d < width.toUInt32)))
  let r2 := assigned r1 (.inside axis) (.bit (inside && decide (d < width.toUInt32)))
  let r3 := assigned r2 (.base axis) (.word (n * width.toUInt32))
  let r4 := assigned r3 (.index axis) (.word (n * width.toUInt32 + d))
  have f2 : r1 (.inside axis) = none := by simp [r1, assigned, noInside]
  have f3 : r2 (.base axis) = none := by simp [r2, r1, assigned, noBase]
  have f4 : r3 (.index axis) = none := by simp [r3, r2, r1, assigned, noIndex]
  have argument (s : Registers) : readWord args s (.arg axis) = some d := word_of (by simp [operand, arg])
  have size (s : Registers) : readWord args s (.word width) = some width.toUInt32 := word_of rfl
  have s1 : step args regs (.below (.ok axis) (.arg axis) (.word width)) = some r1 := by
    simp [step, argument, size, write_fresh _ noOk, r1]
  have s2 : step args r1 (.both (.inside axis) a.inside (.reg (.ok axis))) = some r2 := by
    simp [step, bit_of (read_set noOk bit), bit_of (read_here args regs _ _), write_fresh _ f2, r1, r2]
  have s3 : step args r2 (.mul (.base axis) a.index (.word width)) = some r3 := by
    simp [step, word_of (read_set f2 (read_set noOk word)), size, write_fresh _ f3, r1, r2, r3]
  have s4 : step args r3 (.add (.index axis) (.reg (.base axis)) (.arg axis)) = some r4 := by
    simp [step, word_of (read_here args r2 _ _), argument, write_fresh _ f4, r3, r4]
  refine ⟨r4, ?_, ?_, read_here .., ?_, fun j later => ?_⟩
  · simp only [Address.push, steps_append, ran, Option.bind_some, steps, s1, s2, s3, s4]
  · exact read_set f4 (read_set f3 (read_here ..))
  · simp [r4, r3, r2, r1, assigned, noRow]
  · obtain ⟨a, b, c, d⟩ := none_ j (by omega)
    have other : j ≠ axis := by omega
    simp [r4, r3, r2, r1, assigned, other, a, b, c, d]

private theorem extend_steps {args : List UInt32} {start : Registers} : ∀ (widths : List Nat) (digits : List UInt32)
    (axis : Nat) (a : Address) (regs : Registers) (inside : Bool) (n : UInt32),
    steps args start a.instrs = some regs → operand args regs a.inside = some (.bit inside) →
    operand args regs a.index = some (.word n) → Free regs axis → digits.length = widths.length →
    (∀ k d, digits[k]? = some d → args[axis + k]? = some d) →
    ∃ regs' inside' n', steps args start (Address.extend a widths axis).instrs = some regs' ∧
      operand args regs' (Address.extend a widths axis).inside = some (.bit inside') ∧
      operand args regs' (Address.extend a widths axis).index = some (.word n') ∧ regs' .row = none ∧
      (if inside' then some n' else none) = if inside then wordAddress n widths digits else none
  | [], [], _, _, regs, inside, n, ran, bit, word, free, _, _ =>
    ⟨regs, inside, n, ran, bit, word, free.1, by simp [wordAddress]⟩
  | width :: widths, d :: digits, axis, a, regs, inside, n, ran, bit, word, free, count, given => by
    obtain ⟨regs', ran', bit', word', free'⟩ :=
      push_step (width := width) ran bit word (by simpa using given 0 d rfl) free
    obtain ⟨last, inside', n', all, bits, words, row, same⟩ := extend_steps widths digits (axis + 1) _ regs' _ _
      ran' bit' word' free' (by simpa using count)
      (fun k e at_ => by simpa [Nat.add_assoc, Nat.add_comm 1] using given (k + 1) e (by simpa using at_))
    refine ⟨last, inside', n', all, bits, words, row, same.trans ?_⟩
    cases inside <;> by_cases h : d < width.toUInt32 <;> simp [wordAddress, h]
  | [], _ :: _, _, _, _, _, _, _, _, _, _, count, _ => by simp at count
  | _ :: _, [], _, _, _, _, _, _, _, _, _, count, _ => by simp at count

/-! ## The value of a read -/

/-- The ordinal of the row of the argument words, and the missing ordinal
outside the domain. -/
def value (dims rows : List Nat) (words : List UInt32) : Nat :=
  (((Layout.ofWidths dims).address (words.map UInt32.toNat)).bind (rows[·]?)).getD missing

private theorem small {n : Nat} (h : n ≤ 4096) : n.toUInt32.toNat = n := Nat.mod_eq_of_lt (by omega)

/-- The instructions of a operand, run on any words, load the row that the model of
a finite table gives. No intermediate value wraps to another row. -/
theorem run_exact {dims rows : List Nat} (count : rows.length = dims.prod) (rowsBound : rows.length ≤ 4096)
    (widths : ∀ w ∈ dims, w ≤ 4096) {words : List UInt32} (arity : words.length = dims.length) :
    LLVM.TableLoad.run dims rows words = some (value dims rows words).toUInt32 := by
  cases dims with
  | nil =>
    obtain rfl : words = [] := List.eq_nil_of_length_eq_zero arity
    obtain ⟨row, rfl⟩ := List.length_eq_one_iff.mp (by simpa using count)
    simp [LLVM.TableLoad.run, address, steps, readWord, operand, cells, value, Layout.ofWidths, Layout.address]
  | cons first rest =>
    obtain ⟨x, digits, rfl⟩ : ∃ x digits, words = x :: digits := by
      cases words with
      | nil => simp at arity
      | cons x digits => exact ⟨x, digits, rfl⟩
    let begin_ : Registers := assigned (fun _ => none) (.ok 0) (.bit (decide (x < first.toUInt32)))
    obtain ⟨regs, inside, n, ran, bit, word, noRow, same⟩ := extend_steps (args := x :: digits)
      (start := fun _ => none) rest digits 1
      ⟨[.below (.ok 0) (.arg 0) (.word first)], .reg (.ok 0), .arg 0⟩ begin_ (decide (x < first.toUInt32)) x
      (by simp [steps, step, readWord, operand, write, begin_]; rfl) (read_here ..) (by simp [operand])
      ⟨by simp [begin_, assigned], fun j later => by
        have other : j ≠ 0 := by omega
        simp [begin_, assigned, other]⟩
      (by simpa using arity) (fun k d at_ => by simpa [Nat.add_comm 1] using at_)
    have exact := word_address_exact (first :: rest) (x :: digits) widths (count ▸ rowsBound)
    have selected : (if inside then some n else none) = wordAddress 0 (first :: rest) (x :: digits) := by
      rw [same]
      by_cases h : x < first.toUInt32 <;> simp [wordAddress, h]
    let row : UInt32 := if inside then n else (first * rest.prod).toUInt32
    have last : steps (x :: digits) (fun _ => none) (address (first :: rest)).1 =
        some (assigned regs .row (.word row)) := by
      simp only [address, steps_append, ran, Option.bind_some, steps, step, bit_of bit, word_of word,
        word_of (show operand (x :: digits) regs (.word (first * rest.prod)) = some (.word _) from rfl),
        write_fresh _ noRow, bind, row]
    have loaded : LLVM.TableLoad.run (first :: rest) rows (x :: digits) =
        ((cells rows)[row.toNat]?).map Nat.toUInt32 := by
      simp only [LLVM.TableLoad.run, arity, ne_eq, not_true_eq_false, ite_false, last, bind, Option.bind_some,
        word_of (read_here (x :: digits) regs .row (.word row)), show (address (first :: rest)).2 = .reg .row from rfl]
      cases (cells rows)[row.toNat]? <;> rfl
    rw [loaded]
    cases inside with
    | true =>
      simp only [ite_true] at selected
      rw [← selected] at exact
      have hit : (Layout.ofWidths (first :: rest)).address ((x :: digits).map UInt32.toNat) = some n.toNat := by
        simpa using exact.symm
      have low : n.toNat < rows.length := count ▸ address_bound _ _ hit
      have same : value (first :: rest) rows (x :: digits) = rows[n.toNat] := by
        unfold value
        rw [hit]
        simp [List.getElem?_eq_getElem low]
      rw [same]
      simp [row, cells, List.getElem?_append_left low, List.getElem?_eq_getElem low]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at selected
      rw [← selected] at exact
      have miss : (Layout.ofWidths (first :: rest)).address ((x :: digits).map UInt32.toNat) = none := by
        simpa using exact.symm
      have end_ : (first * rest.prod).toUInt32.toNat = rows.length := by
        rw [count, List.prod_cons]
        exact small (by rw [← List.prod_cons, ← count]; exact rowsBound)
      have same : value (first :: rest) rows (x :: digits) = missing := by
        unfold value
        rw [miss]
        rfl
      rw [same]
      simp only [row, Bool.false_eq_true, ite_false, end_, cells]
      simp

private theorem cases_lookup (row : Nat) : ∀ (rows : List Nat) (start : Nat), start ≤ row →
    ((rows.zipIdx start).map fun (ordinal, i) => (i, ordinal)).lookup row = rows[row - start]?
  | [], _, _ => rfl
  | n :: rows, start, low => by
    simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons]
    by_cases same : row = start
    · subst same
      simp
    · have next : row - start = (row - (start + 1)) + 1 := by omega
      rw [beq_eq_false_iff_ne.mpr same, cases_lookup row rows (start + 1) (by omega), next]
      rfl

/-- The function of a table gives the cell that the array holds at the same row.
So a read has one result on every target, whatever the index width of its
pointers is. -/
theorem run_switch {dims rows : List Nat} {args : List UInt32} {word : UInt32}
    (loaded : run dims rows args = some word) : runSwitch dims rows args = some word := by
  unfold run at loaded
  unfold runSwitch
  split at loaded
  · cases loaded
  next arity =>
    rw [ite_eq_right arity]
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at loaded ⊢
    obtain ⟨regs, ran, n, read, cell, at_, same⟩ := loaded
    refine ⟨regs, ran, n, read, ?_⟩
    rw [← same]
    congr 1
    have found : (cases rows).lookup n.toNat = rows[n.toNat]? := by
      simpa [cases] using cases_lookup n.toNat rows 0 (Nat.zero_le _)
    unfold switched
    rw [found]
    unfold cells at at_
    rcases Nat.lt_or_ge n.toNat rows.length with low | high
    · rw [List.getElem?_append_left low] at at_
      rw [at_]
      rfl
    · rw [List.getElem?_append_right high] at at_
      rw [List.getElem?_eq_none high]
      cases rest : n.toNat - rows.length with
      | zero => simpa [rest] using at_
      | succ k => simp [rest] at at_

/-- Every word outside the domain gives the missing ordinal. -/
theorem run_missing {dims rows : List Nat} (count : rows.length = dims.prod) (rowsBound : rows.length ≤ 4096)
    (widths : ∀ w ∈ dims, w ≤ 4096) {words : List UInt32} (arity : words.length = dims.length)
    (outside : (Layout.ofWidths dims).address (words.map UInt32.toNat) = none) :
    LLVM.TableLoad.run dims rows words = some 0xffffffff := by
  rw [run_exact count rowsBound widths arity]
  simp [value, outside, missing]

/-- The read of a table of a valid module computes the model of the lookup. -/
theorem lookup_exact {t : ExactFlow.FiniteTable} (valid : t.valid = true) {words : List UInt32}
    (arity : words.length = t.dims.length) :
    ∃ n : UInt32, LLVM.TableLoad.run t.dims t.rows words = some n ∧
      t.lookup (words.map fun w => .natural w.toNat) = some (.natural n.toNat) := by
  simp only [ExactFlow.FiniteTable.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at valid
  obtain ⟨⟨⟨⟨count, bound⟩, widths⟩, tags⟩, _⟩ := valid
  refine ⟨_, run_exact count bound widths arity, ?_⟩
  have fits : (value t.dims t.rows words).toUInt32.toNat = value t.dims t.rows words := by
    unfold value
    cases found : ((Layout.ofWidths t.dims).address (words.map UInt32.toNat)).bind (t.rows[·]?) with
    | none => rfl
    | some row =>
      obtain ⟨i, _, at_⟩ := Option.bind_eq_some_iff.mp found
      exact small (Nat.le_of_lt (tags row (List.mem_of_getElem? at_)))
  have ordinals : (words.map fun w => Core.Semantics.Value.natural w.toNat).mapM ExactFlow.ordinal? = some (words.map UInt32.toNat) := by
    generalize words = ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [List.mapM_cons, ExactFlow.ordinal?, ih]
  rw [fits]
  simp only [ExactFlow.FiniteTable.lookup, ordinals, bind, Option.bind_some, pure]
  rfl

private theorem decoded_words : ∀ {domains : List (List String)} {digits : List Nat} {key : List String},
    decodeKey domains digits = some key → (∀ d ∈ domains, d.length ≤ 4096) →
      digits.length = domains.length ∧ (digits.map Nat.toUInt32).map UInt32.toNat = digits
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | domain :: domains, i :: digits, key, h, bounds => by
    simp only [decodeKey, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, first, _, rest, _⟩ := h
    obtain ⟨count, same⟩ := decoded_words rest fun d mem => bounds d (List.mem_cons_of_mem _ mem)
    have low := (List.getElem?_eq_some_iff.mp first).1
    have limit := bounds domain List.mem_cons_self
    exact ⟨by simp [count], by simp only [List.map_cons, same, small (Nat.le_of_lt (Nat.lt_of_lt_of_le low limit))]⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [decodeKey] at h

/-- For every tuple of nominal input tags, the instructions load the ordinal of
its output tag. The result applies to ordinary finite tables and dependent Hom
maps. -/
theorem lookup_loads {env : Environment} {site : FiniteLookup} (plan : FiniteLookup.Plan env site)
    {rows : List Nat} (dense : plan.dense? = some rows)
    (valid : (ExactFlow.FiniteTable.mk (plan.domains.map List.length) rows).valid = true) {digits : List Nat}
    {key : List String} {tag : String} {out : Nat} (input : decodeKey plan.domains digits = some key)
    (row : plan.atKey key = some tag) (ordinal : plan.range.idxOf? tag = some out) :
    LLVM.TableLoad.run (plan.domains.map List.length) rows (digits.map Nat.toUInt32) = some out.toUInt32 := by
  simp only [ExactFlow.FiniteTable.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at valid
  obtain ⟨⟨⟨⟨count, bound⟩, widths⟩, _⟩, _⟩ := valid
  obtain ⟨arity, same⟩ := decoded_words input fun d mem => widths _ (List.mem_map_of_mem mem)
  have h := FiniteLookup.dense_atKey plan digits key tag rows input row dense
  rw [ordinal] at h
  rw [run_exact count bound widths (by simpa using arity)]
  unfold value
  rw [same, h]
  rfl

/-- The instructions that read an opposite-category table load the ordinal of
the mathematical opposite composite for each in-domain pair. The selected public
category owns the Hom fibers and the base composition. -/
theorem opposite_loads {p : Source.Program} (checked : Source.CheckedDeclarations p)
    {base owner table : DeclId} {m : FiniteHom.Model checked.resolved.declarations.indexed base}
    (named : lookup checked.resolved.declarations.indexed owner = some (.finiteOpposite m.schema base))
    {x y z : String} (g : FiniteCategoryExecution.Opposite.Hom m.toView y z)
    (f : FiniteCategoryExecution.Opposite.Hom m.toView x y)
    (plan : FiniteLookup.Plan checked.resolved.declarations.indexed
      ⟨table, some owner, [.hom owner y z, .hom owner x y], .hom owner x z⟩)
    {rows : List Nat} (dense : plan.dense? = some rows)
    (valid : (ExactFlow.FiniteTable.mk (plan.domains.map List.length) rows).valid = true)
    {digits : List Nat} (input : decodeKey plan.domains digits = some [g.tag,f.tag]) :
    ∃ out, plan.range.idxOf? (FiniteCategoryExecution.Opposite.compose checked g f).tag = some out ∧
      LLVM.TableLoad.run (plan.domains.map List.length) rows (digits.map Nat.toUInt32) = some out.toUInt32 := by
  obtain ⟨tag, member, row⟩ := FiniteLookup.decoded_total plan input
  have direct : FiniteCategories.view checked.resolved.declarations.indexed base = some (.finiteCategory m.schema m.fields) := by
    simp [FiniteCategories.view, m.declared]
  have baseRow := FiniteOpposite.plan_reverses named direct m.selected plan row
  have same := Option.some.inj (baseRow.symm.trans (FiniteCategoryExecution.Opposite.compose_row checked g f))
  subst tag
  obtain ⟨out, ordinal⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr member)
  exact ⟨out, ordinal, lookup_loads plan dense valid input row ordinal⟩

end VastitasOracle.TableLoad
