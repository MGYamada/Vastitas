import cli.Runtime.Memory

/-! Guarantees of the memory semantics. They concern successful byte events,
including all intermediate states of a trace. A separate theorem concerns
the static checks made by the renderer. Refinement of native execution to
such a trace is a testing boundary. -/
namespace Vastitas.Runtime.Memory

private theorem grant {given held need : Right}
    (a : given.allows held = true) (b : held.allows need = true) :
    given.allows need = true := by
  revert a b
  cases given <;> cases held <;> cases need <;> decide

/-- A caller may give more rights or a longer loan than a callee requests.
If the caller supplies a live region covering the declared extent at this
offset, a valid fixed claim resolves, without a bound premise for the
individual access. Contents and dynamic extents need separate checks. -/
theorem Claim.Valid.resolve_fixed {c : Claim} {t : Table} {args : List Loan}
    {param offset n : Nat} {l : Loan} {r : Region}
    (checked : c.Valid) (fixed : c.limit = some n)
    (parameter : args[param]? = some l) (live : t.slots l.owner = .live r)
    (right : l.right.allows c.held = true) (extent : offset + n ≤ l.extent)
    (within : l.start + l.extent ≤ r.extent) :
    resolve t args ⟨param,offset,c.stop⟩ c.need c.promises = .ok (l,r) := by
  obtain ⟨allowed, promises, bound⟩ := checked
  have h := bound n fixed
  have endByte : offset + c.stop ≤ l.extent := by omega
  have granted := grant right allowed
  simp [resolve, parameter, live, Claim.check, permit, promises, Promises.valid,
    granted, Nat.not_lt.mpr endByte, within, bind, Except.bind, pure, Except.pure]

def Within (t : Table) (args : List Loan) (a : Access) (right : Right) : Prop :=
  ∃ l r, args[a.parameter]? = some l ∧ t.slots l.owner = .live r ∧
    l.right.allows right = true ∧ a.offset + a.bytes ≤ l.extent ∧
    l.start + a.offset + a.bytes ≤ r.extent ∧
    (right = .read → ∀ i < a.bytes, (r.byte (l.start + a.offset + i)).isSome)

private theorem initialized {xs : List Nat} {f : Nat → Option UInt8} {ys}
    (h : xs.mapM f = some ys) : ys.length = xs.length ∧ ∀ i ∈ xs, (f i).isSome := by
  induction xs generalizing ys with
  | nil => simp at h; simp [← h]
  | cons x xs ih =>
    cases hx : f x <;> cases hs : xs.mapM f <;> simp [hx, hs] at h
    obtain ⟨hlen, hmem⟩ := ih hs
    subst ys
    simpa [hx, hlen] using hmem

theorem load_safe {t args a data} (h : load t args a = .ok data) :
    Within t args a .read ∧ data.length = a.bytes := by
  unfold load at h
  cases hr : resolve t args a .read with
  | error => simp [hr, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨l, r⟩ := pair
    obtain ⟨ha, ht, hp, _, hb, he⟩ := resolve_safe hr
    simp [hr, bind, Except.bind, pure, Except.pure, throw, throwThe] at h
    split at h
    · rename_i bytes hm
      obtain ⟨hlen, hmem⟩ := initialized hm
      simp at h
      subst data
      exact ⟨⟨l, r, ha, ht, hp, hb, he, fun _ i hi => hmem i (List.mem_range.mpr hi)⟩,
        by simpa using hlen⟩
    · contradiction

theorem store_safe {t args param offset data u} (h : store t args param offset data = .ok u) :
    Within t args ⟨param,offset,data.length⟩ .write ∧
    ∀ l, args[param]? = some l → ∀ k, k ≠ l.owner → u.slots k = t.slots k := by
  unfold store at h
  cases hr : resolve t args ⟨param, offset, data.length⟩ .write with
  | error => simp [hr, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨l, r⟩ := pair
    obtain ⟨ha, ht, hp, _, hb, he⟩ := resolve_safe hr
    refine ⟨⟨l,r,ha,ht,hp,hb,he,by simp⟩, ?_⟩
    simp [hr, bind, Except.bind, pure, Except.pure] at h
    subst u
    intro m hm k hk
    have : l = m := Option.some.inj (ha.symm.trans hm)
    subst m
    simp [Table.replace, Ne.symm hk]

/-- This includes holes in a strided region. Only the written bytes
become initialized, and the extent of the allocation stays fixed. -/
theorem store_bytes {t args param offset data u} (h : store t args param offset data = .ok u) :
    ∃ l r r', args[param]? = some l ∧ t.slots l.owner = .live r ∧
      u.slots l.owner = .live r' ∧ r'.extent = r.extent ∧
      (∀ i < data.length, r'.byte (l.start + offset + i) = data[i]?) ∧
      ∀ i, i < l.start + offset ∨ l.start + offset + data.length ≤ i → r'.byte i = r.byte i := by
  unfold store at h
  cases hr : resolve t args ⟨param, offset, data.length⟩ .write with
  | error => simp [hr, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨l, r⟩ := pair
    obtain ⟨ha, ht, _⟩ := resolve_safe hr
    simp [hr, bind, Except.bind, pure, Except.pure] at h
    subst u
    refine ⟨l, r, r.overwrite (l.start + offset) data, ha, ht, ?_, rfl, ?_, ?_⟩
    · simp [Table.replace]
    · intro i hi
      simp [Region.overwrite, hi]
    · intro i hi
      simp [Region.overwrite, show ¬(l.start + offset ≤ i ∧ i < l.start + offset + data.length) by omega]

private theorem atIndex {xs : List Nat} {f : Nat → Option UInt8} {ys}
    (h : xs.mapM f = some ys) (i : Nat) : ys[i]? = xs[i]?.bind f := by
  induction xs generalizing ys i with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    cases hx : f x <;> cases hs : xs.mapM f <;> simp [hx, hs] at h
    subst ys
    cases i <;> simp [hx, ih hs]

theorem load_bytes {t args a data l r} (h : load t args a = .ok data)
    (hr : resolve t args a .read = .ok (l,r)) :
    ∀ i < a.bytes, data[i]? = r.byte (l.start + a.offset + i) := by
  unfold load at h
  simp [hr, bind, Except.bind, pure, Except.pure, throw, throwThe] at h
  split at h
  · rename_i bytes hm
    simp at h
    subst data
    intro i hi
    simpa [List.getElem?_range hi] using atIndex hm i
  · contradiction

private theorem copy_steps {t args a b u} (h : copy t args a b = .ok u) :
    a.bytes = b.bytes ∧ ∃ l r m s data,
      resolve t args a .read = .ok (l,r) ∧ resolve t args b .write = .ok (m,s) ∧
      separate l a m b ∧ load t args a = .ok data ∧
      store t args b.parameter b.offset data = .ok u := by
  unfold copy at h
  cases ha : resolve t args a .read with
  | error => simp [ha, bind, Except.bind] at h
  | ok x =>
    cases hb : resolve t args b .write with
    | error => simp [ha, hb, bind, Except.bind] at h
    | ok y =>
      obtain ⟨l, r⟩ := x
      obtain ⟨m, s⟩ := y
      by_cases hn : a.bytes = b.bytes <;> cases hd : separate l a m b <;>
        cases hread : load t args a <;>
        simp [ha, hb, hn, hd, hread, bind, Except.bind, throw, throwThe] at h
      exact ⟨hn,l,r,m,s,_,rfl,rfl,hd,rfl,h⟩

theorem copy_safe {t args a b u} (h : copy t args a b = .ok u) :
    Within t args a .read ∧ Within t args b .write ∧
    a.bytes = b.bytes ∧ ∃ l m, args[a.parameter]? = some l ∧
      args[b.parameter]? = some m ∧ separate l a m b := by
  obtain ⟨hn,l,r,m,s,_,ha,hb,hd,hread,_⟩ := copy_steps h
  obtain ⟨hl, _⟩ := resolve_safe ha
  obtain ⟨hm, ht, hp, _, bound, he⟩ := resolve_safe hb
  exact ⟨(load_safe hread).1, ⟨m,s,hm,ht,hp,bound,he,by simp⟩, hn, l, m, hl, hm, hd⟩

/-- Every destination byte equals the corresponding source byte in the
original table. Padding keeps its value or its uninitialized state. This
also covers separate views within the same allocation. -/
theorem copy_bytes {t args a b u} (h : copy t args a b = .ok u) :
    ∃ l r m s s', args[a.parameter]? = some l ∧ t.slots l.owner = .live r ∧
      args[b.parameter]? = some m ∧ t.slots m.owner = .live s ∧ u.slots m.owner = .live s' ∧
      (∀ i < b.bytes, s'.byte (m.start + b.offset + i) = r.byte (l.start + a.offset + i)) ∧
      ∀ i, i < m.start + b.offset ∨ m.start + b.offset + b.bytes ≤ i → s'.byte i = s.byte i := by
  obtain ⟨hn,l,r,_,_,data,ha,_,_,hr,hw⟩ := copy_steps h
  obtain ⟨hl, ht, _⟩ := resolve_safe ha
  obtain ⟨m,s,s',hm,hs,hu,_,put,frame⟩ := store_bytes hw
  have len := (load_safe hr).2.trans hn
  rw [len] at put frame
  refine ⟨l,r,m,s,s',hl,ht,hm,hs,hu,?_,frame⟩
  intro i hi
  exact (put i hi).trans (load_bytes hr ha i (by omega))

def Event.Safe (t : Table) (args : List Loan) : Event → Prop
  | .read a => Within t args a .read
  | .write k off bytes => Within t args ⟨k,off,bytes.length⟩ .write
  | .transfer a b => Within t args a .read ∧ Within t args b .write ∧
    a.bytes = b.bytes ∧ ∃ l m, args[a.parameter]? = some l ∧
      args[b.parameter]? = some m ∧ separate l a m b
  | .alloc id s n _ => id < 4096 ∧ t.slots id = .fresh ∧ n*s.bytes < 2^63 ∧ n*s.bytes + t.used ≤ t.budget
  | .free id => ∃ r, t.slots id = .live r

theorem Event.safe {e : Event} {t args u} (h : e.step t args = .ok u) : e.Safe t args := by
  cases e with
  | read a =>
    cases hr : load t args a with
    | error => simp [step, hr, bind, Except.bind] at h
    | ok => exact (load_safe hr).1
  | write => exact (store_safe h).1
  | transfer => exact copy_safe h
  | alloc id s n avail =>
    cases ht : t.slots id <;> simp [step, allocate, ht, throw, throwThe] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i hn
      simp at hn
      exact ⟨by omega, ht, by omega, hn.1⟩
  | free id =>
    cases ht : t.slots id <;> simp [step, release, ht, throw, throwThe] at h
    exact ⟨_, ht⟩

/-- Accesses in a successful trace are checked in the state in which they
occur. In particular a later read cannot rely on a future store. -/
inductive SafeTrace (args : List Loan) : Table → List Event → Prop
  | nil : SafeTrace args t []
  | cons : e.Safe t args → e.step t args = .ok u → SafeTrace args u es → SafeTrace args t (e :: es)

theorem run_safe {args t es u} (h : run args t es = .ok u) : SafeTrace args t es := by
  induction es generalizing t with
  | nil => exact .nil
  | cons e es ih =>
    cases he : e.step t args with
    | error => simp [run, he, bind, Except.bind] at h
    | ok v =>
      refine .cons (Event.safe he) he (ih ?_)
      simpa [run, he, bind, Except.bind] using h

/-- At a failed operation the earlier effects still form a safe trace.
The event that failed sees the state left by exactly that prefix. -/
theorem run_error {t args es status} (h : run args t es = .error status) :
    ∃ pre e post u, es = pre ++ e :: post ∧ SafeTrace args t pre ∧
      run args t pre = .ok u ∧ e.step u args = .error status := by
  induction es generalizing t with
  | nil => simp [run] at h
  | cons e es ih =>
    cases he : e.step t args with
    | error err =>
      simp [run, he, bind, Except.bind] at h
      subst err
      exact ⟨[], e, es, t, rfl, .nil, rfl, he⟩
    | ok v =>
      have rest : run args v es = .error status := by
        simpa [run, he, bind, Except.bind] using h
      obtain ⟨pre, bad, post, u, split, safe, ran, failed⟩ := ih rest
      exact ⟨e :: pre, bad, post, u, by simp [split], .cons (Event.safe he) he safe,
        by simpa [run, he, bind, Except.bind] using ran, failed⟩

/-- For a nonempty view the end of every full element is bounded by the
exclusive end used by dense preflight, including the transposed case. -/
theorem cell_in_view {rows cols ld i j width off capacity : Nat}
    (hi : i < rows) (hj : j < cols)
    (h : off + endCell rows cols ld * width ≤ capacity) :
    off + cellOffset i j 1 ld width + width ≤ capacity ∧
    off + cellOffset j i ld 1 width + width ≤ capacity := by
  have hj' : j * ld ≤ (cols - 1) * ld := Nat.mul_le_mul_right ld (by omega)
  have he : i + j*ld + 1 ≤ endCell rows cols ld := by unfold endCell; omega
  have hm := Nat.mul_le_mul_right width he
  rw [Nat.add_mul, Nat.one_mul] at hm
  simp only [cellOffset, Nat.mul_one, Nat.add_comm (j*ld) i]
  omega

/-- An adjoint writes two adjacent complex binary32 cells at a time
in one destination column. The second row gives the end of the store. -/
theorem complex_pair_in_view {rows cols ld off capacity k j : Nat}
    (hk : k < rows / 2) (hj : j < cols)
    (h : off + endCell rows cols ld * 8 ≤ capacity) :
    k * 2 + 1 < rows ∧ off + j * ld * 8 + k * 16 + 16 ≤ capacity := by
  have hi : k * 2 + 1 < rows := by omega
  have bound := (cell_in_view hi hj h).1
  simp only [cellOffset, Nat.mul_one] at bound
  exact ⟨hi, by omega⟩

/-- When the row count is odd the scalar tail begins exactly at the
end of the last vector and ends at the last active byte. -/
theorem complex_tail (rows : Nat) (odd : rows % 2 = 1) :
    rows > 0 ∧ (rows - 1) * 8 = rows / 2 * 16 ∧ (rows - 1) * 8 + 8 = rows * 8 := by
  omega

/-- The dimensions checked by prepare_dense bound both products before
scaling. The division guard then keeps the byte end in signed range. -/
theorem dense_word_bounds {rows cols ld off width : Nat}
    (hr : rows ≤ 2147483647) (hc : cols ≤ 2147483647) (hl : ld ≤ 2147483647)
    (ho : off < 2^63) (hw : width > 0)
    (h : endCell rows cols ld ≤ (2^63 - 1 - off) / width) :
    rows * cols < 2^62 ∧ endCell rows cols ld < 2^62 ∧
    off + endCell rows cols ld * width < 2^63 := by
  have hc' : cols - 1 ≤ 2147483647 := by omega
  have h1 := Nat.mul_le_mul hr hc
  have h2 := Nat.mul_le_mul hc' hl
  have h3 := (Nat.le_div_iff_mul_le hw).mp h
  unfold endCell at *
  omega

end Vastitas.Runtime.Memory
