import VastitasOracle.ExactFlow
import VastitasOracle.HostRun
import VastitasOracle.PrimitiveCall
import VastitasOracle.FiniteLookupLayout

set_option autoImplicit false

/-! The control-flow model computes what the execution phase computes.

`LLVM.ExactFlow.translate` maps each function of an execution module to one
function of the LLVM model. The model holds a finite value as its ordinal and
an object, an indexed value or a package as its runtime value (`Represents`).
Every other value stays as it is. For every call depth and all argument
values, a result of an execution function is represented by the result of its
translation. For a module without runtime calls, each result of the
translation also represents a result of the execution function. The evaluator
of the compiler (`Code.evaluate`) returns only values of this model: its limits
turn a value into an error, never into another value.

The entry of a resource program also calls the storage runtime. `hostBlocks`
runs the model under any runtime (`HostRun`), and the model performs the calls
of the execution phase in the same order. -/
namespace VastitasOracle.FlowRefinement
open VastitasKernel VastitasKernel.LLVM
open VastitasKernel.LLVM.ExactFlow (Op Block Func Code Exit Edge FiniteTable evalOp branchEdge translateOp
  translateBlock translateFn translate slotOf flowKind StorageCall)
open HostRun (Host Outcome accept)
open VastitasKernel.MidIR.Evaluation (Cells noCells transfer payload)
open VastitasOracle.StorageEntry (observed)
open VastitasKernel.Indexed (Environment FiniteSort)
open VastitasKernel.Indexed.Core.Semantics

/-! ## Results that agree -/

/-- Each result on the left has a related result on the right. When `exact`
holds, each result on the right also has one on the left. -/
structure Agree {α β : Type} (exact : Prop) (R : α → β → Prop) (x : Option α) (y : Option β) : Prop where
  forward : ∀ a, x = some a → ∃ b, y = some b ∧ R a b
  back : exact → ∀ b, y = some b → ∃ a, x = some a ∧ R a b

namespace Agree
variable {α β γ δ : Type} {exact : Prop} {R : α → β → Prop} {S : γ → δ → Prop}

theorem none : Agree exact R none none := ⟨nofun, fun _ => nofun⟩

theorem some {a : α} {b : β} (h : R a b) : Agree exact R (some a) (some b) :=
  ⟨fun _ e => ⟨b, rfl, Option.some.inj e ▸ h⟩, fun _ _ e => ⟨a, rfl, Option.some.inj e ▸ h⟩⟩

theorem bind {x : Option α} {y : Option β} {f : α → Option γ} {g : β → Option δ} (h : Agree exact R x y)
    (next : ∀ a b, R a b → Agree exact S (f a) (g b)) : Agree exact S (x.bind f) (y.bind g) := by
  constructor
  · intro c e
    obtain ⟨a, ea, ec⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b, eb, rel⟩ := h.forward a ea
    obtain ⟨d, ed, out⟩ := (next a b rel).forward c ec
    exact ⟨d, by rw [eb]; exact ed, out⟩
  · intro ok d e
    obtain ⟨b, eb, ed⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨a, ea, rel⟩ := h.back ok b eb
    obtain ⟨c, ec, out⟩ := (next a b rel).back ok d ed
    exact ⟨c, by rw [ea]; exact ec, out⟩

theorem map {x : Option α} {y : Option β} {f : α → γ} {g : β → δ} (h : Agree exact R x y)
    (k : ∀ a b, R a b → S (f a) (g b)) : Agree exact S (x.map f) (y.map g) := by
  rw [Option.map_eq_bind, Option.map_eq_bind]
  exact h.bind fun a b rel => .some (k a b rel)

theorem mono {R' : α → β → Prop} {x : Option α} {y : Option β} (h : Agree exact R x y)
    (weaker : ∀ a b, R a b → R' a b) : Agree exact R' x y :=
  ⟨fun a e => (h.forward a e).imp fun _ => .imp_right (weaker _ _),
    fun ok b e => (h.back ok b e).imp fun _ => .imp_right (weaker _ _)⟩

end Agree

/-! ## Representation of values -/

/-- A value that only the runtime of the primitives opens. -/
def Opaque : Value → Prop
  | .object _ | .indexed _ | .package .. => True
  | _ => False

/-- The model holds the runtime value of `v`. -/
def Erased (v w : Value) : Prop := ∃ r, erasePrimitiveValue v = some r ∧ w = r.represent

/-- The model value `w` stands for the execution value `v` of a type. A scalar
type relates each value to itself, also a value of another type. -/
def Represents (env : Environment) : VastitasKernel.MidIR.Ty → Value → Value → Prop
  | .unit, v, w => v = .unit ∧ w = .unit
  | .finite sort, v, w => ∃ tags tag n, FiniteSort.tags env sort = some tags ∧ v = .finiteTag sort tag ∧
      tags.idxOf? tag = some n ∧ w = .natural n
  | .indexed _, v, w | .object .., v, w | .package _, v, w => Erased v w
  | _, v, w => v = w ∨ (Opaque v ∧ Erased v w)

/-- One representation for each listed type. -/
inductive Values (env : Environment) : List VastitasKernel.MidIR.Ty → List Value → List Value → Prop
  | nil : Values env [] [] []
  | cons {t ts v vs w ws} : Represents env t v w → Values env ts vs ws →
      Values env (t :: ts) (v :: vs) (w :: ws)

namespace Values
variable {env : Environment}

theorem length {ts vs ws} (h : Values env ts vs ws) : vs.length = ts.length ∧ ws.length = ts.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

theorem get {ts vs ws} (h : Values env ts vs ws) : ∀ {i : Nat} {t}, ts[i]? = some t →
    ∃ v w, vs[i]? = some v ∧ ws[i]? = some w ∧ Represents env t v w := by
  induction h with
  | nil => intro i t h; simp at h
  | @cons _ _ v _ w _ head _ ih =>
    intro i t h
    cases i with
    | zero => cases Option.some.inj h; exact ⟨v, w, rfl, rfl, head⟩
    | succ i => simpa using ih (by simpa using h)

theorem append {ts vs ws ts' vs' ws'} (h : Values env ts vs ws) (h' : Values env ts' vs' ws') :
    Values env (ts ++ ts') (vs ++ vs') (ws ++ ws') := by
  induction h with
  | nil => exact h'
  | cons head _ ih => exact .cons head ih

/-- Equal values represent themselves at the types of scalars. -/
theorem refl : ∀ {ts : List VastitasKernel.MidIR.Ty} {vs : List Value}, vs.length = ts.length →
    (∀ t ∈ ts, ∀ v, Represents env t v v) → Values env ts vs vs
  | [], [], _, _ => .nil
  | t :: ts, v :: vs, len, scalar =>
    .cons (scalar t List.mem_cons_self v) (refl (by simpa using len) fun t h => scalar t (List.mem_cons_of_mem _ h))

end Values

theorem erased_opaque {v w : Value} (h : Erased v w) (o : Opaque v) : Opaque w := by
  obtain ⟨r, erased, rfl⟩ := h
  cases v with
  | object => cases erased; trivial
  | indexed value => cases value <;> cases erased <;> trivial
  | package witness fields =>
    simp only [erasePrimitiveValue, Option.map_eq_some_iff] at erased
    obtain ⟨_, _, rfl⟩ := erased
    trivial
  | _ => exact o.elim

/-- A runtime value of a scalar is the scalar. -/
theorem erased_scalar {v w : Value} (h : Erased v w) : v = w ∨ (Opaque v ∧ Erased v w) := by
  obtain ⟨r, erased, rfl⟩ := h
  cases v with
  | natural | integer | boolean | pairInt => cases erased; exact .inl rfl
  | object | indexed | package => exact .inr ⟨trivial, r, erased, rfl⟩
  | _ => cases erased

/-- The runtime value of a representation is that of the represented value. -/
theorem represents_erase {env : Environment} {t v w r} (h : Represents env t v w)
    (erased : erasePrimitiveValue v = some r) : erasePrimitiveValue w = some r := by
  have strict (h : Erased v w) : erasePrimitiveValue w = some r := by
    obtain ⟨r', e, rfl⟩ := h
    rw [erased] at e
    cases Option.some.inj e
    exact PrimitiveRuntimeValue.erase_represent r
  cases t with
  | unit => obtain ⟨rfl, _⟩ := h; cases erased
  | finite => obtain ⟨_, _, _, _, rfl, _⟩ := h; cases erased
  | indexed | object | package => exact strict h
  | _ =>
    rcases h with rfl | ⟨_, h⟩
    · exact erased
    · exact strict h

theorem values_erase {env : Environment} {ts vs ws} (h : Values env ts vs ws) :
    ∀ {rs}, vs.mapM erasePrimitiveValue = some rs → ws.mapM erasePrimitiveValue = some rs := by
  induction h with
  | nil => exact id
  | cons head _ ih =>
    intro rs e
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at e ⊢
    obtain ⟨r, first, rest, tail, rfl⟩ := e
    exact ⟨r, represents_erase head first, rest, ih tail, rfl⟩

/-- A call renames the object references of the types. The representation does
not depend on them. -/
theorem represents_rename {env : Environment} (t : VastitasKernel.MidIR.Ty)
    (substitution : List (Indexed.ObjectRef × Indexed.ObjectRef)) (v w : Value) :
    Represents env (t.rename substitution) v w ↔ Represents env t v w := by
  cases t <;> exact Iff.rfl

theorem values_rename {env : Environment} {substitution : List (Indexed.ObjectRef × Indexed.ObjectRef)} :
    ∀ {ts : List VastitasKernel.MidIR.Ty} {vs ws}, Values env (ts.map (·.rename substitution)) vs ws →
      Values env ts vs ws
  | [], _, _, h => by cases h; exact .nil
  | t :: ts, _, _, h => by
    cases h with
    | cons head tail => exact .cons ((represents_rename t substitution _ _).mp head) (values_rename tail)

/-! ## Operations -/

section Operations
open VastitasKernel.MidIR (ExactOp Comparison RealOp Opcode CallTarget)
open VastitasKernel.MidIR.Evaluation (exactValue compareValues realResult lookupKey lookupValue denote Resolver indexedValue)
variable {env : Environment}

private theorem opaque_cases {v : Value} (o : Opaque v) :
    (∃ x, v = .object x) ∨ (∃ x, v = .indexed x) ∨ ∃ x fields, v = .package x fields := by
  cases v with
  | object x => exact .inl ⟨x, rfl⟩
  | indexed x => exact .inr (.inl ⟨x, rfl⟩)
  | package x fields => exact .inr (.inr ⟨x, fields, rfl⟩)
  | _ => exact o.elim

/-- A function of two scalars has equal results on both representations. -/
private theorem scalars_same {α : Type} (f : Value → Value → Option α)
    (first : ∀ v u, Opaque v → f v u = none) (second : ∀ v u, Opaque u → f v u = none) {a b x y : Value}
    (ha : a = x ∨ (Opaque a ∧ Erased a x)) (hb : b = y ∨ (Opaque b ∧ Erased b y)) : f a b = f x y := by
  rcases ha with rfl | ⟨oa, ea⟩
  · rcases hb with rfl | ⟨ob, eb⟩
    · rfl
    · rw [second _ _ ob, second _ _ (erased_opaque eb ob)]
  · rw [first _ _ oa, first _ _ (erased_opaque ea oa)]

private theorem scalar_same {α : Type} (f : Value → Option α) (none : ∀ v, Opaque v → f v = none) {a x : Value}
    (ha : a = x ∨ (Opaque a ∧ Erased a x)) : f a = f x := by
  rcases ha with rfl | ⟨oa, ea⟩
  · rfl
  · rw [none _ oa, none _ (erased_opaque ea oa)]

/-- Exact operations read only scalars. -/
theorem exact_same (op : ExactOp) {xs ws : List Value} (h : Values env op.operands xs ws) :
    exactValue op xs = exactValue op ws := by
  have two (op : ExactOp) (first : ∀ v u, Opaque v → exactValue op [v, u] = none)
      (second : ∀ v u, Opaque u → exactValue op [v, u] = none) {a b x y : Value}
      (ha : a = x ∨ (Opaque a ∧ Erased a x)) (hb : b = y ∨ (Opaque b ∧ Erased b y)) :
      exactValue op [a, b] = exactValue op [x, y] := scalars_same (fun v u => exactValue op [v, u]) first second ha hb
  have one (op : ExactOp) (none : ∀ v, Opaque v → exactValue op [v] = none) {a x : Value}
      (ha : a = x ∨ (Opaque a ∧ Erased a x)) : exactValue op [a] = exactValue op [x] :=
    scalar_same (fun v => exactValue op [v]) none ha
  cases op with
  | neg | natToInt =>
    obtain _ | ⟨a, ⟨⟩⟩ := h
    refine one _ (fun v o => ?_) a
    rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rfl
  | project e =>
    obtain _ | ⟨a, ⟨⟩⟩ := h
    refine one _ (fun v o => ?_) a
    rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases e <;> rfl
  | fault tag =>
    -- A constructor without a part reads nothing.
    cases tag
    case unexpectedEof | invalidInteger | outOfRange => cases h; rfl
    all_goals
      obtain _ | ⟨a, ⟨⟩⟩ := h
      refine one _ (fun v o => ?_) a
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rfl
  | faultTag | faultPart _ =>
    obtain _ | ⟨a, ⟨⟩⟩ := h
    refine one _ (fun v o => ?_) a
    rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rfl
  | pair e =>
    cases e <;>
    · obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := h
      refine two _ (fun v u o => ?_) (fun v u o => ?_) a b <;>
        rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> first | rfl | (cases v <;> rfl)
  | _ =>
    obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := h
    refine two _ (fun v u o => ?_) (fun v u o => ?_) a b <;>
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> first | rfl | (cases v <;> rfl)

theorem real_same (f : BinaryFloat.Format) (op : RealOp) {xs ws : List Value}
    (h : Values env (op.operands f) xs ws) : realResult f op xs = realResult f op ws := by
  cases op with
  | scalar k =>
    have one {xs ws : List Value} (x y : Value) (hx : xs = [x]) (hy : ws = [y])
        (related : x = y ∨ (Opaque x ∧ Erased x y)) : realResult f (.scalar k) xs = realResult f (.scalar k) ws := by
      subst xs ws
      refine scalar_same (fun v => realResult f (.scalar k) [v]) (fun v o => ?_) related
      rcases opaque_cases o with ⟨u,rfl⟩ | ⟨u,rfl⟩ | ⟨u,w,rfl⟩ <;> cases k <;> rfl
    cases k <;> obtain _ | ⟨a, ⟨⟩⟩ := h <;> exact one _ _ rfl rfl a
  | complex =>
    obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := h
    refine scalars_same (fun v u => realResult f .complex [v, u]) (fun v u o => ?_) (fun v u o => ?_) a b <;>
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> first | rfl | (cases v <;> rfl)
  | neg =>
    obtain _ | ⟨a, ⟨⟩⟩ := h
    refine scalar_same (fun v => realResult f .neg [v]) (fun v o => ?_) a
    rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rfl
  | binary op =>
    obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := h
    refine scalars_same (fun v u => realResult f (.binary op) [v, u]) (fun v u o => ?_) (fun v u o => ?_) a b <;>
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> first | rfl | (cases v <;> rfl)

theorem compare_same (k : Comparison) {t : VastitasKernel.MidIR.Ty} (scalar : t = .nat ∨ t = .int ∨ ∃ f, t = .real f)
    {a b x y : Value} (ha : Represents env t a x) (hb : Represents env t b y) :
    compareValues k t a b = compareValues k t x y := by
  rcases scalar with rfl | rfl | ⟨f, rfl⟩ <;>
  · refine scalars_same (compareValues k _) (fun v u o => ?_) (fun v u o => ?_) ha hb <;>
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> first | rfl | (cases v <;> rfl)

/-- A comparison of two strings reads only scalars. -/
theorem text_compare_same (k : Comparison) {a b x y : Value} (ha : Represents env .string a x)
    (hb : Represents env .string b y) : compareValues k .string a b = compareValues k .string x y := by
  refine scalars_same (compareValues k _) (fun v u o => ?_) (fun v u o => ?_) ha hb <;>
    rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> first | rfl | (cases v <;> rfl)

/-- Distinct tags of a sort have distinct ordinals. -/
theorem tags_equal {sort : FiniteSort} {a b x y : Value} (ha : Represents env (.finite sort) a x)
    (hb : Represents env (.finite sort) b y) :
    ∃ s t n m, a = .finiteTag sort s ∧ b = .finiteTag sort t ∧ x = .natural n ∧ y = .natural m ∧
      (s == t) = (n == m) := by
  obtain ⟨tags, s, n, known, rfl, atN, rfl⟩ := ha
  obtain ⟨tags', t, m, known', rfl, atM, rfl⟩ := hb
  cases Option.some.inj (known.symm.trans known')
  refine ⟨s, t, n, m, rfl, rfl, rfl, rfl, ?_⟩
  obtain ⟨inN, isS, _⟩ := List.idxOf?_eq_some_iff.mp atN
  obtain ⟨inM, isT, _⟩ := List.idxOf?_eq_some_iff.mp atM
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; exact Option.some.inj (atN.symm.trans atM)
  · rintro rfl; exact isS.symm.trans isT

/-- The operands of a finite lookup are in the domains of its table. -/
theorem lookup_operands {sorts : List FiniteSort} : ∀ {domains : List (List String)} {xs ws : List Value},
    sorts.mapM (FiniteSort.tags env) = some domains → Values env (sorts.map .finite) xs ws →
    ∃ key digits, lookupKey sorts xs = some key ∧ ws = digits.map .natural ∧
      Indexed.FiniteLookup.decodeKey domains digits = some key := by
  induction sorts with
  | nil =>
    intro domains xs ws found h
    cases h
    cases Option.some.inj found
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons sort sorts ih =>
    intro domains xs ws found h
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at found
    obtain ⟨tags, here, rest, others, rfl⟩ := found
    obtain _ | ⟨head, tail⟩ := h
    obtain ⟨tags', tag, n, known, rfl, position, rfl⟩ := head
    cases Option.some.inj (here.symm.trans known)
    obtain ⟨key, digits, read, rfl, decoded⟩ := ih others tail
    obtain ⟨inside, isTag, _⟩ := List.idxOf?_eq_some_iff.mp position
    refine ⟨tag :: key, n :: digits, by simp [lookupKey, guard, read], rfl, ?_⟩
    simp [Indexed.FiniteLookup.decodeKey, List.getElem?_eq_getElem inside, isTag, decoded]

theorem digits_back : ∀ digits : List Nat,
    (digits.map Value.natural).mapM LLVM.ExactFlow.ordinal? = some digits
  | [] => rfl
  | n :: rest => by simp [List.mapM_cons, LLVM.ExactFlow.ordinal?, digits_back rest]

/-- The model's table holds the ordinal of the tag that the checked table
gives. Each lookup of represented operands has a result. -/
theorem lookup_agrees {site : Indexed.FiniteLookup} {table : FiniteTable} {exact : Prop}
    (built : LLVM.ExactFlow.finiteTable? env site = some table) {xs ws : List Value}
    (h : Values env (site.inputs.map .finite) xs ws) :
    Agree exact (Represents env (.finite site.output)) (lookupValue env site xs) (table.lookup ws) := by
  simp only [LLVM.ExactFlow.finiteTable?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at built
  obtain ⟨plan, found, dense, made, rfl⟩ := built
  obtain ⟨key, digits, read, rfl, decoded⟩ := lookup_operands plan.fromInputs h
  have row := FiniteLookup.dense_refines plan made digits
  obtain ⟨tag, inRange, selected⟩ := FiniteLookup.decoded_total plan decoded
  obtain ⟨n, position⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr inRange)
  simp only [decoded, selected, position, Option.bind_some] at row
  have left : lookupValue env site xs = some (.finiteTag site.output tag) := by
    simp [lookupValue, found, read, selected]
  have right : FiniteTable.lookup ⟨plan.domains.map List.length, dense⟩ (digits.map .natural) =
      some (.natural n) := by
    simp only [FiniteTable.lookup, digits_back, Option.bind_eq_bind, Option.bind_some, row,
      Option.getD_some, Option.pure_def]
  rw [left, right]
  exact .some ⟨plan.range, tag, n, plan.toOutput, rfl, position, rfl⟩

/-- The constant data of the model that a table of positions names. -/
structure Data (m : VastitasKernel.MidIR.Module .execution) (c : Code) (table : LLVM.ExactFlow.Table) : Prop where
  declared : ∀ {declaration operands result slots op},
    translateOp (.primitive declaration operands result) slots table = some op →
    ∃ index inputs kind named call, op = .primitive index inputs kind slots ∧ flowKind result = some kind ∧
      m.primitives.find? (·.id == declaration) = some named ∧ named.binding.erasedCall? = some call ∧
      c.primitives[index]? = some call
  packages : ∀ {call index}, table.packages.lookup call = some index → c.primitives[index]? = some call
  lookups : ∀ {site index}, table.lookups.lookup site = some index →
    ∃ rows, LLVM.ExactFlow.finiteTable? m.env site = some rows ∧ c.tables[index]? = some rows
  diagonals : table.diagonals = c.diagonals

private theorem read_one {vs : Array Value} {a : Nat} {ws : List Value} (read : [a].mapM (vs[·]?) = some ws) :
    ∃ x, ws = [x] ∧ vs[a]? = some x := by
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at read
  obtain ⟨x, at_, _, rfl, rfl⟩ := read
  exact ⟨x, rfl, at_⟩

private theorem read_two {vs : Array Value} {a b : Nat} {ws : List Value}
    (read : [a, b].mapM (vs[·]?) = some ws) : ∃ x y, ws = [x, y] ∧ vs[a]? = some x ∧ vs[b]? = some y := by
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at read
  obtain ⟨x, atA, _, ⟨y, atB, _, rfl, rfl⟩, rfl⟩ := read
  exact ⟨x, y, rfl, atA, atB⟩

/-- Equal results at a scalar type. -/
private theorem scalar_agrees {exact : Prop} {t : VastitasKernel.MidIR.Ty} (scalar : ∀ v, Represents env t v v)
    {x y : Option Value} (same : x = y) : Agree exact (Represents env t) x y := by
  subst same
  cases x with
  | none => exact .none
  | some v => exact .some (scalar v)

/-- The payload of an option is a scalar of the exact runtime: a value stands
for itself, and both sides read the same default value. -/
private theorem boxed_payload {payload : VastitasKernel.MidIR.Ty} {kind : ExactLibrary.Kind}
    (found : LLVM.ExactFlow.flowKind payload = some kind) (boxed : kind.boxed = true) :
    (∀ v w, Represents env payload v w ↔ (v = w ∨ (Opaque v ∧ Erased v w))) ∧
    VastitasKernel.MidIR.Evaluation.defaultValue payload = kind.default := by
  cases payload with
  | option inner =>
    have opened : (LLVM.ExactFlow.flowKind inner).bind (fun k =>
        Option.bind (guard (k.boxed = true)) fun _ => some ExactLibrary.Kind.option) = some kind := found
    obtain ⟨k, _, rest⟩ := Option.bind_eq_some_iff.mp opened
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    exact ⟨fun _ _ => Iff.rfl, rfl⟩
  | result value error =>
    -- A result is no payload: its kind has no default value.
    have opened : (LLVM.ExactFlow.flowKind value).bind (fun k =>
        Option.bind (guard (k.boxed = true)) fun _ => (LLVM.ExactFlow.flowKind error).bind fun k =>
          Option.bind (guard (k.boxed = true)) fun _ => some ExactLibrary.Kind.outcome) = some kind := found
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp opened
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    cases boxed
  | nat | int | vec _ | ioError | string => cases found; exact ⟨fun _ _ => Iff.rfl, rfl⟩
  | pair e => cases e <;> (cases found; exact ⟨fun _ _ => Iff.rfl, rfl⟩)
  | _ => first | (cases found; cases boxed) | cases found

private theorem scalar_type {t : VastitasKernel.MidIR.Ty} {k : ExactLibrary.Kind}
    (kind : ExactLibrary.Kind.ofTy t = some k) (v : Value) : Represents env t v v := by
  cases t <;> first | exact .inl rfl | cases kind

/-- A Boolean function of two Boolean values. -/
private def both (f : Bool → Bool → Bool) : Value → Value → Option Value
  | .boolean p, .boolean q => some (.boolean (f p q))
  | _, _ => none

private theorem booleans {exact : Prop} (f : Bool → Bool → Bool) {vs : Array Value} {a b : Nat} {x y v u : Value}
    (atA : vs[a]? = some x) (atB : vs[b]? = some y) (ha : Represents env .bool v x) (hb : Represents env .bool u y)
    {out : Option Value} (is : out = both f v u) :
    Agree exact (Represents env .bool) out (LLVM.ExactFlow.boolean2 vs a b f) := by
  refine scalar_agrees (by intro v; exact Or.inl rfl) ?_
  have same : both f v u = both f x y := by
    refine scalars_same (both f) (fun v u o => ?_) (fun v u o => ?_) ha hb <;>
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> first | rfl | (cases v <;> rfl)
  rw [is, same]
  simp only [LLVM.ExactFlow.boolean2, atA, atB, Option.bind_eq_bind, Option.bind_some]
  cases x <;> first | rfl | (cases y <;> rfl)

private theorem ordinals {exact : Prop} {sort : FiniteSort} (f : Bool → Bool) {vs : Array Value} {a b : Nat}
    {x y v u : Value} (atA : vs[a]? = some x) (atB : vs[b]? = some y) (ha : Represents env (.finite sort) v x)
    (hb : Represents env (.finite sort) u y) (k : Comparison) (kind : ∀ e, k.equality e = some (f e)) :
    Agree exact (Represents env .bool) (compareValues k (.finite sort) v u)
      (LLVM.ExactFlow.ordinal2 vs a b fun n m => f (n == m)) := by
  obtain ⟨s, t, n, m, rfl, rfl, rfl, rfl, same⟩ := tags_equal ha hb
  refine scalar_agrees (by intro v; exact Or.inl rfl) ?_
  simp [compareValues, LLVM.ExactFlow.ordinal2, atA, atB, guard, kind, same]

/-- The runtime call of an instruction returns the runtime value of the
result. -/
theorem call_agrees {exact : Prop} {c : Code} (plain : exact → c.primitives = #[]) {R : Value → Value → Prop}
    {invoke : Nat → List Value → Option Value} {vs : Array Value} {slots : List Nat} {ws : List Value}
    (read : slots.mapM (vs[·]?) = some ws) {index : Nat} {call : PrimitiveCall}
    (entry : c.primitives[index]? = some call) (inputs : List ExactLibrary.Kind) (kind : ExactLibrary.Kind)
    {out : Option Value} (runs : ∀ v, out = some v → ∃ rs r, ws.mapM erasePrimitiveValue = some rs ∧
      call.run rs = some r ∧ R v r.represent) :
    Agree exact R out (evalOp invoke vs (.primitive index inputs kind slots) c.primitives c.tables) := by
  constructor
  · intro v e
    obtain ⟨rs, r, erased, ran, rel⟩ := runs v e
    refine ⟨r.represent, ?_, rel⟩
    simp [evalOp, LLVM.ExactFlow.primitiveOperands, entry, read, erased, ran, liftM, monadLift]
  · intro ok
    simp [plain ok] at entry

private theorem erased_fields : ∀ {fields : List Indexed.Application} {xs ws : List Value} {values : List IndexedValue},
    Values env (fields.map .indexed) xs ws → xs.mapM indexedValue = some values →
    ∃ erased, values.mapM eraseField = some erased ∧ ws.mapM erasePrimitiveValue = some (erased.map (·.value)) ∧
      (erased.map (·.value)).mapM PrimitiveRuntimeValue.field? = some erased
  | [], _, _, _, h, e => by
    cases h
    cases Option.some.inj e
    exact ⟨[], rfl, rfl, rfl⟩
  | _ :: fields, _, _, _, h, e => by
    obtain _ | ⟨head, tail⟩ := h
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at e
    obtain ⟨value, first, rest, others, rfl⟩ := e
    obtain ⟨erased, all, read, back⟩ := erased_fields tail others
    rename_i v _ w _
    cases v with
    | indexed payload =>
      cases Option.some.inj first
      have ⟨r, known, _⟩ := head
      have field := known
      rw [erase_field, Option.map_eq_some_iff] at field
      obtain ⟨entry, made, rfl⟩ := field
      refine ⟨entry :: erased, ?_, ?_, ?_⟩
      · simp [List.mapM_cons, made, all]
      · simp [List.mapM_cons, represents_erase head known, read]
      · simp [List.mapM_cons, PackageField.field_value, back]
    | _ => cases first

/-- One translated operation. Calls agree at the callee's types. -/
theorem op_agrees (cells : Cells) {m : VastitasKernel.MidIR.Module .execution} {c : Code} {table : LLVM.ExactFlow.Table}
    (data : Data m c table) {exact : Prop} (plain : exact → c.primitives = #[]) {resolver : Resolver}
    {invoke : Nat → List Value → Option Value} {code : Opcode .execution} {slots : List Nat} {op : Op}
    (lowered : translateOp code slots table = some op) (valid : code.valid m.env = true)
    (named : op.validPrimitive c.primitives.size c.tables = true)
    (primitives : resolver.primitive = VastitasKernel.MidIR.Evaluation.primitiveValue m)
    (calls : ∀ t, code.callee? = some t → ∀ xs ws, Values m.env t.params xs ws →
      Agree exact (Represents m.env t.result) (resolver.call t xs) (invoke t.symbol ws))
    {vs : Array Value} {xs ws : List Value} (read : slots.mapM (vs[·]?) = some ws)
    (h : Values m.env code.operands xs ws) :
    Agree exact (Represents m.env code.result) (denote m.env code xs resolver cells)
      (evalOp invoke vs op c.primitives c.tables cells) := by
  have origin := lowered
  unfold LLVM.ExactFlow.translateOp at lowered
  split at lowered
  · -- unit
    cases Option.some.inj lowered; cases h; exact .some ⟨rfl, rfl⟩
  · cases Option.some.inj lowered; cases h; exact .some (.inl rfl)
  · -- a literal of the process status or a boxed one
    cases Option.some.inj lowered; cases h; split <;> exact .some (.inl rfl)
  · -- exact arithmetic
    rename_i op
    cases Option.some.inj lowered
    refine scalar_agrees ?_ ?_
    · intro v
      cases op with
      | pair e | project e => cases e <;> exact .inl rfl
      | faultPart part => cases part <;> exact .inl rfl
      | _ => exact .inl rfl
    · simp only [denote, exact_same op h, evalOp, liftM, monadLift, read,
        Option.bind_eq_bind, Option.bind_some]
  · -- comparison of Nat
    rename_i k a b
    cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    refine scalar_agrees (by intro v; exact Or.inl rfl) ?_
    simp only [denote, compare_same k (.inl rfl) ha hb, evalOp, liftM, monadLift, atA, atB,
      Option.bind_eq_bind, Option.bind_some, VastitasKernel.MidIR.pairScalar]
  · rename_i k a b
    cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    refine scalar_agrees (by intro v; exact Or.inl rfl) ?_
    simp only [denote, compare_same k (.inr (.inl rfl)) ha hb, evalOp, liftM, monadLift, atA,
      atB, Option.bind_eq_bind, Option.bind_some, VastitasKernel.MidIR.pairScalar]
  · -- equality of Bool
    cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    refine booleans (· == ·) atA atB ha hb ?_
    rename_i v u
    cases v <;> first | rfl | (cases u <;> rfl)
  · cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    refine booleans (· != ·) atA atB ha hb ?_
    rename_i v u
    cases v <;> first | rfl | (cases u <;> rfl)
  · -- equality of strings
    rename_i a b
    cases Option.some.inj lowered
    have right : evalOp invoke vs (.text .equal [a, b]) c.primitives c.tables cells =
        LLVM.ExactFlow.textStepValue .equal ws := by
      simp only [evalOp, liftM, monadLift, read, Option.bind_eq_bind, Option.bind_some]
    rw [right]
    obtain ⟨x, y, rfl, _, _⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    exact scalar_agrees (t := .bool) (fun _ => Or.inl rfl) (text_compare_same .eq ha hb)
  · rename_i a b
    cases Option.some.inj lowered
    have right : evalOp invoke vs (.text .differ [a, b]) c.primitives c.tables cells =
        LLVM.ExactFlow.textStepValue .differ ws := by
      simp only [evalOp, liftM, monadLift, read, Option.bind_eq_bind, Option.bind_some]
    rw [right]
    obtain ⟨x, y, rfl, _, _⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    exact scalar_agrees (t := .bool) (fun _ => Or.inl rfl) (text_compare_same .ne ha hb)
  · -- a string literal
    cases Option.some.inj lowered; cases h; exact .some (.inl rfl)
  · -- A step on a string. Its operands are scalars of the exact runtime, so
    -- both sides compute on the same values.
    rename_i step
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj last
    have right : evalOp invoke vs (.text (.ofOp step) slots) c.primitives c.tables cells =
        VastitasKernel.MidIR.Evaluation.textValue step ws := by
      simp only [evalOp, liftM, monadLift, read, Option.bind_eq_bind, Option.bind_some]
      cases step <;> rfl
    rw [right]
    have first : ∀ (step : VastitasKernel.MidIR.TextOp) v u, Opaque v →
        VastitasKernel.MidIR.Evaluation.textValue step [v, u] = none := by
      intro step v u o
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases step <;> rfl
    have second : ∀ (step : VastitasKernel.MidIR.TextOp) v u, Opaque u →
        VastitasKernel.MidIR.Evaluation.textValue step [v, u] = none := by
      intro step v u o
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases step <;> cases v <;> rfl
    have one : ∀ (step : VastitasKernel.MidIR.TextOp) v, Opaque v →
        VastitasKernel.MidIR.Evaluation.textValue step [v] = none := by
      intro step v o
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases step <;> rfl
    cases step with
    | bytes =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := .nat) (fun _ => Or.inl rfl) (scalar_same _ (one .bytes) ha)
    | scalars =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := .nat) (fun _ => Or.inl rfl) (scalar_same _ (one .scalars) ha)
    | boundary =>
      obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
      exact scalar_agrees (t := .bool) (fun _ => Or.inl rfl)
        (scalars_same _ (first .boundary) (second .boundary) ha hb)
  · -- represented scalars
    cases Option.some.inj lowered; cases h; exact .some (.inl rfl)
  · rename_i f op
    cases Option.some.inj lowered
    refine scalar_agrees (by
      intro v
      cases op with
      | scalar k => cases k <;> exact Or.inl rfl
      | _ => exact Or.inl rfl) ?_
    simp only [denote, real_same f op h, evalOp, liftM, monadLift, read,
      Option.bind_eq_bind, Option.bind_some]
  · -- A step on an option. The payload is a scalar of the exact runtime, so
    -- both sides hold the same value and read the same default value.
    rename_i payload step a
    obtain ⟨kind, found, rest⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨_, guarded, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    have boxed : kind.boxed = true := by
      cases held : kind.boxed with
      | true => rfl
      | false => rw [held] at guarded; cases guarded
    obtain ⟨generic, fallback⟩ := boxed_payload (env := m.env) found boxed
    obtain ⟨x, rfl, atA⟩ := read_one read
    have right : evalOp invoke vs (.option kind step a) c.primitives c.tables cells =
        VastitasKernel.MidIR.Evaluation.optionValue kind.default step [x] := by
      simp only [evalOp, liftM, monadLift, atA, Option.bind_eq_bind, Option.bind_some]
    rw [right, ← fallback]
    have hidden : ∀ v, Opaque v → VastitasKernel.MidIR.Evaluation.optionValue
        (VastitasKernel.MidIR.Evaluation.defaultValue payload) step [v] = none := by
      intro v o
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases step <;> rfl
    cases step with
    | none =>
      obtain _ | ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := h
      exact .some (.inl rfl)
    | some =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := .option payload) (fun _ => Or.inl rfl) (scalar_same _ hidden ((generic _ _).mp ha))
    | isSome =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := .bool) (fun _ => Or.inl rfl) (scalar_same _ hidden ha)
    | get =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := payload) (fun v => (generic v v).mpr (Or.inl rfl)) (scalar_same _ hidden ha)
  · -- A step on a vector. Its operands are scalars of the exact runtime, so
    -- both sides compute on the same values.
    rename_i element step
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj last
    have right : evalOp invoke vs (.vec element step slots) c.primitives c.tables cells =
        VastitasKernel.MidIR.Evaluation.vecValue step ws := by
      simp only [evalOp, liftM, monadLift, read, Option.bind_eq_bind, Option.bind_some]
    rw [right]
    have first : ∀ (step : VastitasKernel.MidIR.VecOp) v u, Opaque v →
        VastitasKernel.MidIR.Evaluation.vecValue step [v, u] = none := by
      intro step v u o
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases step <;> rfl
    have second : ∀ (step : VastitasKernel.MidIR.VecOp) v u, Opaque u →
        VastitasKernel.MidIR.Evaluation.vecValue step [v, u] = none := by
      intro step v u o
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases step <;> cases v <;> rfl
    have one : ∀ (step : VastitasKernel.MidIR.VecOp) v, Opaque v → VastitasKernel.MidIR.Evaluation.vecValue step [v] = none := by
      intro step v o
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases step <;> rfl
    cases element
    cases step with
    | new =>
      obtain _ | ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := h
      exact .some (.inl rfl)
    | push =>
      obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
      exact scalar_agrees (t := .vec .int) (fun _ => Or.inl rfl) (scalars_same _ (first .push) (second .push) ha hb)
    | len =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := .nat) (fun _ => Or.inl rfl) (scalar_same _ (one .len) ha)
    | get =>
      obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
      exact scalar_agrees (t := .option .int) (fun _ => Or.inl rfl) (scalars_same _ (first .get) (second .get) ha hb)
  · -- A step on a result. The value and the error are scalars of the exact
    -- runtime, so both sides hold the same part and read the same default values.
    rename_i valueType errorType step a
    obtain ⟨valueKind, foundValue, rest⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨errorKind, foundError, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, guarded, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    have boxed : valueKind.boxed = true ∧ errorKind.boxed = true := by
      cases heldValue : valueKind.boxed <;> cases heldError : errorKind.boxed <;>
        first | exact ⟨rfl, rfl⟩ | (rw [heldValue, heldError] at guarded; cases guarded)
    obtain ⟨genericValue, fallbackValue⟩ := boxed_payload (env := m.env) foundValue boxed.1
    obtain ⟨genericError, fallbackError⟩ := boxed_payload (env := m.env) foundError boxed.2
    obtain ⟨x, rfl, atA⟩ := read_one read
    have right : evalOp invoke vs (.outcome valueKind errorKind step a) c.primitives c.tables cells =
        VastitasKernel.MidIR.Evaluation.resultValue valueKind.default errorKind.default step [x] := by
      simp only [evalOp, liftM, monadLift, atA, Option.bind_eq_bind, Option.bind_some]
    rw [right, ← fallbackValue, ← fallbackError]
    have hidden : ∀ v, Opaque v → VastitasKernel.MidIR.Evaluation.resultValue
        (VastitasKernel.MidIR.Evaluation.defaultValue valueType)
        (VastitasKernel.MidIR.Evaluation.defaultValue errorType) step [v] = none := by
      intro v o
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases step <;> rfl
    cases step with
    | ok =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := .result valueType errorType) (fun _ => Or.inl rfl)
        (scalar_same _ hidden ((genericValue _ _).mp ha))
    | err =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := .result valueType errorType) (fun _ => Or.inl rfl)
        (scalar_same _ hidden ((genericError _ _).mp ha))
    | isOk =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := .bool) (fun _ => Or.inl rfl) (scalar_same _ hidden ha)
    | getOk =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := valueType) (fun v => (genericValue v v).mpr (Or.inl rfl)) (scalar_same _ hidden ha)
    | getErr =>
      obtain _ | ⟨ha, ⟨⟩⟩ := h
      exact scalar_agrees (t := errorType) (fun v => (genericError v v).mpr (Or.inl rfl)) (scalar_same _ hidden ha)
  · -- A read has the exact bits in the selected cell log.
    rename_i s slot
    cases Option.some.inj lowered
    cases h
    refine scalar_agrees (by intro v; cases s <;> exact Or.inl rfl) rfl
  · -- A write checks its one scalar operand and returns Unit.
    rename_i s slot src
    cases Option.some.inj lowered
    obtain ⟨x, rfl, atA⟩ := read_one read
    obtain _ | ⟨ha, ⟨⟩⟩ := h
    have same : ∀ v, Opaque v → transfer cells s slot false [v] = none := by
      intro v hidden
      cases found : cells slot with
      | none => simp [transfer,found]
      | some y =>
        have different : v ≠ payload y := by
          rintro rfl
          cases y <;> exact hidden.elim
        simp [transfer,found,guard,different]
    rename_i v
    have eq := scalar_same (fun u => transfer cells s slot false [u]) same
      (a := v) (x := x) (by cases s <;> exact ha)
    have right : evalOp invoke vs (.transfer s slot (some src)) c.primitives c.tables cells =
        transfer cells s slot false [x] := by
      simp [evalOp, liftM, monadLift, atA]
    rw [right, ←eq]
    change Agree _ (Represents m.env .unit) (transfer cells s slot false [v]) _
    cases result : transfer cells s slot false [v] with
    | none => exact .none
    | some u =>
      have : u = .unit := by
        simp only [transfer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at result
        obtain ⟨_,_,_,_,_,_,rfl⟩ := result
        rfl
      exact .some ⟨this,this⟩
  · rename_i k f a b
    cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    refine scalar_agrees (by intro v; exact Or.inl rfl) ?_
    simp only [denote, compare_same k (.inr (.inr ⟨f, rfl⟩)) ha hb, evalOp, liftM, monadLift,
      atA, atB, Option.bind_eq_bind, Option.bind_some]
  · cases Option.some.inj lowered; cases h; exact .some (.inl rfl)
  · -- Boolean operations
    rename_i a
    cases Option.some.inj lowered
    obtain ⟨x, rfl, atA⟩ := read_one read
    obtain _ | ⟨ha, ⟨⟩⟩ := h
    refine scalar_agrees (by intro v; exact Or.inl rfl) ?_
    let g : Value → Option Value := fun | .boolean p => some (.boolean (!p)) | _ => none
    rename_i v
    have same : g v = g x := by
      refine scalar_same g (fun v o => ?_) ha
      rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rfl
    have left : denote (p := .execution) m.env .boolNot [v] resolver cells = g v := by cases v <;> rfl
    have right : evalOp invoke vs (.boolNot a) c.primitives c.tables cells = g x := by
      simp only [evalOp, liftM, monadLift, atA, Option.bind_eq_bind, Option.bind_some]
      cases x <;> rfl
    rw [left, same, right]
  · cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    refine booleans (· && ·) atA atB ha hb ?_
    rename_i v u
    cases v <;> first | rfl | (cases u <;> rfl)
  · cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    refine booleans (· || ·) atA atB ha hb ?_
    rename_i v u
    cases v <;> first | rfl | (cases u <;> rfl)
  · -- calls
    rename_i t
    cases Option.some.inj lowered
    have agree := calls t rfl xs ws h
    have right : evalOp invoke vs (.invoke t.symbol slots) c.primitives c.tables cells = invoke t.symbol ws := by
      simp only [evalOp, liftM, monadLift, read, Option.bind_eq_bind, Option.bind_some]
    rw [right]
    exact agree
  · rename_i t substitution
    cases Option.some.inj lowered
    have agree := (calls t rfl xs ws (values_rename h)).mono fun a b =>
      (represents_rename t.result substitution a b).mpr
    have right : evalOp invoke vs (.invoke t.symbol slots) c.primitives c.tables cells = invoke t.symbol ws := by
      simp only [evalOp, liftM, monadLift, read, Option.bind_eq_bind, Option.bind_some]
    rw [right]
    exact agree
  · rename_i t
    cases Option.some.inj lowered
    have agree := calls t rfl xs ws h
    have right : evalOp invoke vs (.invoke t.symbol slots) c.primitives c.tables cells = invoke t.symbol ws := by
      simp only [evalOp, liftM, monadLift, read, Option.bind_eq_bind, Option.bind_some]
    rw [right]
    exact agree
  · -- finite values
    rename_i sort n
    cases Option.some.inj lowered
    cases h
    simp only [Opcode.valid, Option.any_eq_true, beq_iff_eq] at valid
    obtain ⟨tags, known, tag, at_, position⟩ := valid
    have left : denote m.env (.finiteOrdinal sort n) [] resolver cells = some (.finiteTag sort tag) := by
      simp [denote, guard, known, at_]
    rw [left]
    exact .some ⟨tags, tag, n, known, rfl, position, rfl⟩
  · cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    exact ordinals id atA atB ha hb .eq fun _ => rfl
  · cases Option.some.inj lowered
    obtain ⟨x, y, rfl, atA, atB⟩ := read_two read
    obtain _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩ := h
    exact ordinals not atA atB ha hb .ne fun _ => rfl
  · cases Option.some.inj lowered
    obtain _ | ⟨⟨rfl, _⟩, _ | ⟨⟨rfl, _⟩, ⟨⟩⟩⟩ := h
    exact .some (.inl rfl)
  · cases Option.some.inj lowered
    obtain _ | ⟨⟨rfl, _⟩, _ | ⟨⟨rfl, _⟩, ⟨⟩⟩⟩ := h
    exact .some (.inl rfl)
  · -- finite tables
    rename_i site
    obtain ⟨index, at_, made⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj made
    obtain ⟨rows, built, entry⟩ := data.lookups at_
    have agree := lookup_agrees (exact := exact) built h
    have right : evalOp invoke vs (.lookup index slots) c.primitives c.tables cells = rows.lookup ws := by
      simp only [evalOp, liftM, monadLift, read, entry, Option.bind_eq_bind, Option.bind_some]
    rw [right]
    exact agree
  · -- views
    rename_i a
    cases Option.some.inj lowered
    obtain ⟨x, rfl, atA⟩ := read_one read
    obtain _ | ⟨⟨r, erased, rfl⟩, ⟨⟩⟩ := h
    rename_i v
    have right : evalOp invoke vs (.view a) c.primitives c.tables cells =
        (match r.represent with | .object object => some (.object object) | _ => none) := by
      simp only [evalOp, liftM, monadLift, atA, Option.bind_eq_bind, Option.bind_some]
      cases r <;> rfl
    rw [right]
    cases v with
    | object => cases erased; exact .some ⟨_, rfl, rfl⟩
    | indexed value => cases value <;> cases erased <;> exact .none
    | package witness fields =>
      simp only [erasePrimitiveValue, Option.map_eq_some_iff] at erased
      obtain ⟨_, _, rfl⟩ := erased
      exact .none
    | _ => cases erased <;> exact .none
  · -- declared primitives
    rename_i declaration operands result
    obtain ⟨index, inputs, kind, binding, call, rfl, kinded, found, selected, entry⟩ := data.declared origin
    refine call_agrees (invoke := invoke) plain read entry inputs kind fun v e => ?_
    simp only [denote, primitives, VastitasKernel.MidIR.Evaluation.primitiveValue, found, Option.bind_eq_bind,
      Option.bind_some] at e
    obtain ⟨rs, r, erased, out, ran⟩ := IndexedSemantics.primitive_runtime_erasure e
    refine ⟨rs, r, values_erase h erased, by rw [← Indexed.PrimitiveBinding.erasedCall_run selected]; exact ran, ?_⟩
    have value : Erased v r.represent := ⟨r, out, rfl⟩
    have known : (LLVM.ExactFlow.primitiveResults.lookup kind).isSome = true := by
      simp only [Op.validPrimitive, Bool.and_eq_true] at named
      exact named.2
    cases result with
    | unit | finite => cases Option.some.inj kinded; cases known
    | indexed | object | package => exact value
    | _ => exact erased_scalar value
  · -- packages
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      LLVM.ExactFlow.packageCall?] at lowered
    obtain ⟨_, rfl, index, at_, inputs, _, kind, _, rfl⟩ := lowered
    refine call_agrees (invoke := invoke) plain read (data.packages at_) inputs kind fun v e => ?_
    obtain _ | ⟨head, tail⟩ := h
    rename_i first _ _ _
    cases first with
    | object object =>
      simp only [denote, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨values, payloads, rfl⟩ := e
      obtain ⟨erased, all, reads, back⟩ := erased_fields tail payloads
      refine ⟨.object object.descriptor :: erased.map (·.value), .package object.descriptor erased, ?_, ?_,
        .package object.descriptor erased, ?_, rfl⟩
      · simp [List.mapM_cons, represents_erase head (r := .object object.descriptor) rfl, reads]
      · simp [PrimitiveCall.run, back]
      · simp [erasePrimitiveValue, all]
    | _ => cases e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      LLVM.ExactFlow.packageCall?] at lowered
    obtain ⟨_, rfl, index, at_, inputs, _, kind, _, rfl⟩ := lowered
    refine call_agrees (invoke := invoke) plain read (data.packages at_) inputs kind fun v e => ?_
    obtain _ | ⟨head, ⟨⟩⟩ := h
    rename_i first _
    cases first with
    | package object values =>
      cases Option.some.inj e
      obtain ⟨r, erased, rfl⟩ := head
      have shape := erased
      simp only [erasePrimitiveValue, Option.map_eq_some_iff] at shape
      obtain ⟨fields, _, rfl⟩ := shape
      exact ⟨[.package object.descriptor fields], .object object.descriptor,
        by simp [List.mapM_cons], rfl, .object object.descriptor, rfl, rfl⟩
    | _ => cases e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      LLVM.ExactFlow.packageCall?] at lowered
    obtain ⟨_, rfl, index, at_, inputs, _, kind, _, rfl⟩ := lowered
    refine call_agrees (invoke := invoke) plain read (data.packages at_) inputs kind fun v e => ?_
    obtain _ | ⟨head, _ | ⟨second, ⟨⟩⟩⟩ := h
    rename_i first _ witness _
    cases first with
    | package object values =>
      cases witness with
      | object opened =>
        simp only [denote, Option.map_eq_some_iff] at e
        obtain ⟨value, at_, rfl⟩ := e
        obtain ⟨r, erased, rfl⟩ := head
        obtain ⟨r', erased', rfl⟩ := second
        cases Option.some.inj erased'
        have shape := erased
        simp only [erasePrimitiveValue, Option.map_eq_some_iff] at shape
        obtain ⟨fields, all, rfl⟩ := shape
        obtain ⟨entry, position, made⟩ := Support.mapM_some_getElem? all at_
        exact ⟨[.package object.descriptor fields, .object opened.descriptor], entry.value,
          by simp [List.mapM_cons], by simp [PrimitiveCall.run, position], entry.value,
          by rw [erase_field, made]; rfl, rfl⟩
      | _ => cases e
    | _ => cases e
  · cases lowered

end Operations

/-! ## The model without limits -/

/-- The operations of a block, each appending its value. -/
def runOps (call : Nat → List Value → Option Value) (c : Code) : List Op → Array Value → optParam Cells noCells → Option (Array Value)
  | [], values, _ => some values
  | op :: ops, values, cells => (evalOp call values op c.primitives c.tables cells).bind fun v => runOps call c ops (values.push v) cells

/-- The value of a run in which every storage call succeeds. -/
def runBlocks (call : Nat → List Value → Option Value) (c : Code) (f : Func) :
    Nat → Nat → List Value → Option Value
  | 0, _, _ => none
  | fuel + 1, i, args => do
    let b ← f.blocks[i]?
    guard (args.length = b.params.length)
    let values ← runOps call c b.ops args.toArray
    let go (e : Edge) := (e.args.mapM (values[·]?)).bind (runBlocks call c f fuel e.dest)
    match b.exit with
    | .ret r => values[r]?
    | .jump e => go e
    | .invoke call e _ => (call.words values).bind fun _ => go e
    | .branch r yes no => (branchEdge values r yes no).bind go
    | .fail _ => none

/-- The physical call that a storage call of the model performs, from the values
of its block. -/
def physicalCall (c : Code) (call : StorageCall) (values : Array Value) :
    Option VastitasKernel.MidIR.StorageEffects.Call :=
  (call.words values).map fun words =>
    ⟨call.target, words, call.diagonals.map fun (i, uniform) => ⟨uniform, c.diagonals[i]?.getD []⟩⟩

theorem physicalCall_site {c : Code} {call : StorageCall} {site : VastitasKernel.MidIR.StorageEffects.Site Nat}
    (h : call.site c.diagonals = some site) (values : Array Value) :
    physicalCall c call values =
      site.call fun slot => (values[slot]?).bind VastitasKernel.MidIR.Evaluation.extent? := by
  simp only [StorageCall.site, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨tables, read, rfl⟩ := h
  simp only [physicalCall, StorageCall.words, VastitasKernel.MidIR.StorageEffects.Site.call, Option.pure_def,
    Option.bind_eq_bind, Option.map_eq_bind]
  refine congrArg _ (funext fun words => congrArg some ?_)
  simp only [VastitasKernel.MidIR.StorageEffects.Call.mk.injEq, true_and]
  generalize call.diagonals = ds at read
  induction ds generalizing tables with
  | nil => cases Option.some.inj read; rfl
  | cons d ds ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.some.injEq] at read
    obtain ⟨_, ⟨words, found, rfl⟩, rest, more, rfl⟩ := read
    simp [found, ih rest more]

/-- Run the blocks of a function under a storage runtime. -/
def hostBlocks {σ : Type} (host : Host σ) (call : Nat → List Value → Option Value) (c : Code) (f : Func) :
    Nat → Nat → List Value → σ → optParam Cells noCells → Option (Outcome Value)
  | 0, _, _, _, _ => none
  | fuel + 1, i, args, state, cells => do
    let b ← f.blocks[i]?
    guard (args.length = b.params.length)
    let values ← runOps call c b.ops args.toArray cells
    let go (e : Edge) (state : σ) :=
      (e.args.mapM (values[·]?)).bind fun args => hostBlocks host call c f fuel e.dest args state cells
    match b.exit with
    | .ret r => values[r]?.map fun value => ([], some value)
    | .jump e => go e state
    | .branch r yes no => (branchEdge values r yes no).bind (go · state)
    | .invoke storage normal failed => (physicalCall c storage values).bind fun physical =>
      (go (if (host state physical).2 then normal else failed) (host state physical).1).map fun out =>
        (physical :: out.1, out.2)
    | .fail _ => some ([], none)

private theorem hostBlocks_stop {σ : Type} (host : Host σ) (call : Nat → List Value → Option Value) (c : Code)
    {f : Func} {e : Edge} (stops : f.stops e = true) (fuel : Nat) (state : σ) :
    e.args = [] ∧ hostBlocks host call c f (fuel + 1) e.dest [] state = some ([], none) := by
  simp only [LLVM.ExactFlow.Func.stops, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at stops
  refine ⟨stops.1, ?_⟩
  simp [hostBlocks, stops.2, runOps, guard]

/-- A run of a function in which every storage call succeeds determines the run
under each runtime: the same calls in order up to the first failure, then the
same end when there was none. -/
theorem host_of_accept {σ : Type} (host : Host σ) (call : Nat → List Value → Option Value) (c : Code) {f : Func}
    (stops : ∀ (i : Nat) b storage normal failed, f.blocks[i]? = some b → b.exit = .invoke storage normal failed →
      f.stops failed = true) :
    ∀ (fuel i : Nat) (args : List Value) (state : σ) (calls : List VastitasKernel.MidIR.StorageEffects.Call) (v : Option Value),
      hostBlocks accept call c f fuel i args () = some (calls, v) →
      hostBlocks host call c f fuel i args state = some (HostRun.runCalls host v state calls)
  | 0, _, _, _, _, _, h => by simp [hostBlocks] at h
  | fuel + 1, i, args, state, calls, v, h => by
    simp only [hostBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, at_, _, arity, values, ran, h⟩ := h
    have follow {e : Edge} {calls : List VastitasKernel.MidIR.StorageEffects.Call} (state : σ)
        (h : ((e.args.mapM (values[·]?)).bind fun args => hostBlocks accept call c f fuel e.dest args ()) =
          some (calls, v)) :
        ((e.args.mapM (values[·]?)).bind fun args => hostBlocks host call c f fuel e.dest args state) =
          some (HostRun.runCalls host v state calls) := by
      obtain ⟨xs, read, h⟩ := Option.bind_eq_some_iff.mp h
      rw [read]
      exact host_of_accept host call c stops fuel _ xs state calls v h
    simp only [hostBlocks, Option.bind_eq_bind, at_, arity, ran, Option.bind_some]
    cases exit : b.exit with
    | ret r =>
      simp only [exit, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, read, rfl, rfl⟩ := h
      simp [read, HostRun.runCalls]
    | jump e =>
      simp only [exit] at h
      exact follow state h
    | branch r yes no =>
      simp only [exit] at h
      obtain ⟨e, chosen, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [chosen, Option.bind_some]
      exact follow state h
    | invoke storage normal failed =>
      simp only [exit, accept, ite_true] at h
      obtain ⟨physical, formed, after⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨rest, out⟩, taken, same⟩ := Option.map_eq_some_iff.mp after
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp only [HostRun.runCalls, formed, Option.bind_some]
      cases answer : host state physical with
      | mk next ok =>
        cases ok with
        | true => simp only [ite_true, follow next taken, Option.map_some]
        | false =>
          obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := by
            cases fuel with
            | zero =>
              obtain ⟨_, _, none⟩ := Option.bind_eq_some_iff.mp taken
              simp [hostBlocks] at none
            | succ k => exact ⟨k, rfl⟩
          obtain ⟨none, stop⟩ := hostBlocks_stop host call c (stops i b storage normal failed at_ exit) k next
          simp [none, stop]
    | fail refusal =>
      simp only [exit, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- A function without a storage call and without a first-error exit performs no
call, and a run of it that ends returns a value. -/
theorem hostBlocks_plain (cells : Cells) {σ : Type} (host : Host σ) (call : Nat → List Value → Option Value) (c : Code) {f : Func}
    (plain : f.effects = false) : ∀ (fuel i : Nat) (args : List Value) (state : σ) (out : Outcome Value),
      hostBlocks host call c f fuel i args state cells = some out → out.1 = [] ∧ out.2.isSome = true
  | 0, _, _, _, _, h => by simp [hostBlocks] at h
  | fuel + 1, i, args, state, out, h => by
    simp only [hostBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, at_, _, _, values, _, h⟩ := h
    have none := List.any_eq_false.mp plain b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))
    have follow {e : Edge} (h : ((e.args.mapM (values[·]?)).bind fun args =>
        hostBlocks host call c f fuel e.dest args state cells) = some out) : out.1 = [] ∧ out.2.isSome = true := by
      obtain ⟨xs, _, h⟩ := Option.bind_eq_some_iff.mp h
      exact hostBlocks_plain cells host call c plain fuel _ xs state out h
    cases exit : b.exit with
    | ret r =>
      simp only [exit, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | jump e => simp only [exit] at h; exact follow h
    | branch r yes no =>
      simp only [exit] at h
      obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.mp h
      exact follow h
    | invoke | fail => simp [exit] at none

theorem runBlocks_accept (call : Nat → List Value → Option Value) (c : Code) (f : Func) :
    ∀ (fuel i : Nat) (args : List Value),
      runBlocks call c f fuel i args = (hostBlocks accept call c f fuel i args ()).bind Prod.snd
  | 0, _, _ => rfl
  | fuel + 1, i, args => by
    simp only [runBlocks, hostBlocks, Option.bind_eq_bind, Option.bind_assoc]
    refine congrArg _ (funext fun b => congrArg _ (funext fun _ => congrArg _ (funext fun values => ?_)))
    have go (e : Edge) : (e.args.mapM (values[·]?)).bind (runBlocks call c f fuel e.dest) =
        ((e.args.mapM (values[·]?)).bind fun args => hostBlocks accept call c f fuel e.dest args ()).bind
          Prod.snd := by
      rw [Option.bind_assoc]
      exact congrArg _ (funext fun args => runBlocks_accept call c f fuel e.dest args)
    cases b.exit with
    | ret r => dsimp only; cases values[r]? <;> rfl
    | jump e => exact go e
    | branch r yes no =>
      dsimp only
      rw [Option.bind_assoc]
      exact congrArg _ (funext go)
    | invoke storage normal failed =>
      simp only [accept, ite_true, physicalCall, Option.bind_map, Option.bind_assoc]
      refine congrArg _ (funext fun words => ?_)
      rw [go normal, Function.comp, Option.bind_map]
      rfl
    | fail => rfl

/-- The value of a call of function `i`. -/
def invoke (c : Code) : Nat → Nat → List Value → Option Value
  | 0, _, _ => none
  | depth + 1, i, args => do
    let f ← c.functions[i]?
    runBlocks (invoke c depth) c f f.steps 0 args

/-! ## The limits of the evaluator -/

section Limits
open VastitasKernel.LLVM.ExactFlow (Eval EvalError payPrimitive runOp bounded)
open scoped VastitasKernel.LLVM.ExactFlow

/-- A run within the limits is a run without them. -/
def Runs {α : Type} (x : Eval α) (y : Option α) : Prop := ∀ s v s', x s = .ok (v, s') → y = some v

namespace Runs
variable {α β : Type}

private theorem pure (v : α) : Runs (Pure.pure v) (some v) := fun _ _ _ h => by cases h; rfl

private theorem lift (x : Option α) : Runs (liftM x) x := fun s v s' h => by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem throw (e : EvalError) (y : Option α) : Runs (throw e) y := fun _ _ _ h => by cases h

private theorem bind {x : Eval α} {y : Option α} {f : α → Eval β} {g : α → Option β} (h : Runs x y)
    (k : ∀ a, y = some a → Runs (f a) (g a)) : Runs (x >>= f) (y.bind g) := fun s v s' run => by
  simp only [Bind.bind, StateT.bind, Except.bind] at run
  cases first : x s with
  | error e => rw [first] at run; cases run
  | ok out =>
    obtain ⟨a, s₁⟩ := out
    rw [first] at run
    have known := h s a s₁ first
    rw [known, Option.bind_some]
    exact k a known s₁ v s' run

private theorem stop (e : EvalError) {f : α → Eval β} {y : Option β} :
    Runs ((MonadExcept.throw e : Eval α) >>= f) y := fun _ _ _ run => by cases run

/-- An action that only spends work or stops. -/
private theorem skip {x : Eval α} {f : α → Eval β} {y : Option β} (k : ∀ a, Runs (f a) y) : Runs (x >>= f) y :=
  fun s v s' run => by
  simp only [Bind.bind, StateT.bind, Except.bind] at run
  cases first : x s with
  | error e => rw [first] at run; cases run
  | ok out => rw [first] at run; exact k _ _ v s' run

end Runs

variable {call : Nat → List Value → Eval Value} {call' : Nat → List Value → Option Value}

private theorem evalOp_runs (calls : ∀ i args, Runs (call i args) (call' i args)) (vs : Array Value) (op : Op)
    (table : Array PrimitiveCall) (tables : Array FiniteTable) :
    Runs (evalOp call vs op table tables) (evalOp call' vs op table tables) := by
  cases op with
  | exact o => cases o <;> first | exact Runs.pure _ | exact Runs.lift _
  | invoke i args => exact (Runs.lift _).bind fun _ _ => calls i _
  | _ => first | exact Runs.pure _ | exact Runs.lift _

private theorem runOps_runs (calls : ∀ i args, Runs (call i args) (call' i args)) (c : Code) :
    ∀ (ops : List Op) (vs : Array Value),
      Runs (ops.foldlM (fun vs op => runOp call c.primitives c.tables vs op) vs) (runOps call' c ops vs)
  | [], _ => Runs.pure _
  | op :: ops, vs => by
    rw [List.foldlM_cons]
    have one : Runs (runOp call c.primitives c.tables vs op)
        ((evalOp call' vs op c.primitives c.tables).bind fun v => some (vs.push v)) := by
      refine Runs.skip fun _ => (evalOp_runs calls vs op _ _).bind fun v _ => ?_
      split
      · exact Runs.pure _
      · exact Runs.skip fun _ => Runs.pure _
    have both := one.bind fun vs _ => runOps_runs calls c ops vs
    simpa only [Option.bind_assoc, Option.bind_some, runOps] using both

private theorem runBlocks_runs (calls : ∀ i args, Runs (call i args) (call' i args)) (c : Code) (f : Func) :
    ∀ (fuel i : Nat) (args : List Value),
      Runs (LLVM.ExactFlow.runBlocks call c.primitives c.tables f fuel i args) (runBlocks call' c f fuel i args)
  | 0, _, _ => Runs.throw _ _
  | fuel' + 1, i, args => by
    rw [LLVM.ExactFlow.runBlocks, runBlocks]
    refine (Runs.lift _).bind fun b _ => ?_
    by_cases len : args.length = b.params.length
    · simp only [len, beq_self_eq_true, ↓reduceIte, guard, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        pure_bind]
      refine Runs.skip fun fuel => ?_
      split
      · refine Runs.skip fun _ => (runOps_runs calls c _ _).bind fun vs _ => ?_
        have go (e : Edge) : Runs (do
            LLVM.ExactFlow.runBlocks call c.primitives c.tables f fuel' e.dest (← liftM (e.args.mapM (vs[·]?))))
            ((e.args.mapM (vs[·]?)).bind (runBlocks call' c f fuel' e.dest)) :=
          (Runs.lift _).bind fun _ _ => runBlocks_runs calls c f _ _ _
        cases b.exit with
        | ret r => exact Runs.lift _
        | jump e => exact go e
        | branch r yes no => exact (Runs.lift _).bind fun e _ => go e
        | invoke _ e _ => exact (Runs.lift _).bind fun _ _ => go e
        | fail => exact Runs.stop _
      · exact Runs.stop _
    · simp only [beq_eq_false_iff_ne.mpr len, Bool.false_eq_true, ↓reduceIte]
      exact Runs.stop _

/-- A call within the limits returns the value of the call without them. -/
theorem invoke_runs (c : Code) : ∀ (depth i : Nat) (args : List Value),
    Runs (LLVM.ExactFlow.invoke c depth i args) (invoke c depth i args)
  | 0, _, _ => Runs.throw _ _
  | depth + 1, _, _ => (Runs.lift _).bind fun f _ => runBlocks_runs (invoke_runs c depth) c f _ _ _

end Limits

/-! ## Blocks -/

section Blocks
open VastitasKernel.MidIR (Ref Function Module Terminator)
open VastitasKernel.MidIR.Evaluation (denote Resolver observeBlock runGraph graphSteps SemanticBlock)

private theorem position_mem {l : List (Ref × Nat)} {r : Ref} {k : Nat}
    (h : (Std.HashMap.ofList l)[r]? = some k) : (r, k) ∈ l := by
  rw [Std.HashMap.ofList_eq_insertMany_empty, Std.HashMap.getElem?_insertMany_list] at h
  simp only [Std.HashMap.getElem?_empty, Option.or_none] at h
  rw [List.findSomeRev?_eq_findSome?_reverse] at h
  obtain ⟨⟨a, b⟩, mem, hit⟩ := List.exists_of_findSome?_eq_some h
  have mem := List.mem_reverse.mp mem
  dsimp only at hit
  split at hit
  · rename_i same
    cases Option.some.inj hit
    exact eq_of_beq same ▸ mem
  · cases hit

/-- The values of the execution phase and the slots of the model after `n`
operations of block `pc`. Every reference that has a slot is defined. -/
structure Frames (env : Environment) (f : Function .execution) (pc params live : Nat)
    (positions : Std.HashMap Ref Nat) (F : Std.HashMap Ref Value) (vs : Array Value) (n : Nat) : Prop where
  size : vs.size = params + live + n
  slots : ∀ r k t, slotOf pc params live positions r = some k → f.typeOf r = some t →
    (r.block = pc → r.slot < params + n) →
    ∃ v w, F[r]? = some v ∧ vs[k]? = some w ∧ Represents env t v w

variable {env : Environment} {f : Function .execution} {pc params live : Nat}
  {positions : Std.HashMap Ref Nat} {F : Std.HashMap Ref Value} {vs : Array Value} {n : Nat}

theorem Frames.reads (h : Frames env f pc params live positions F vs n) : ∀ {refs : List Ref} {ts ks},
    refs.mapM f.typeOf = some ts → refs.mapM (slotOf pc params live positions) = some ks →
    (∀ r ∈ refs, r.block = pc → r.slot < params + n) →
    ∃ xs ws, refs.mapM (F[·]?) = some xs ∧ ks.mapM (vs[·]?) = some ws ∧ Values env ts xs ws
  | [], _, _, types, slots, _ => by
    cases Option.some.inj types
    cases Option.some.inj slots
    exact ⟨[], [], rfl, rfl, .nil⟩
  | r :: refs, _, _, types, slots, inside => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at types slots
    obtain ⟨t, type, ts, types, rfl⟩ := types
    obtain ⟨k, slot, ks, slots, rfl⟩ := slots
    obtain ⟨v, w, hv, hw, head⟩ := h.slots r k t slot type (inside r List.mem_cons_self)
    obtain ⟨xs, ws, hxs, hws, tail⟩ := h.reads types slots fun r mem => inside r (List.mem_cons_of_mem _ mem)
    exact ⟨v :: xs, w :: ws, by simp [List.mapM_cons, hv, hxs], by simp [List.mapM_cons, hw, hws], .cons head tail⟩

/-- A typed reference of a block names one of its slots. -/
theorem type_inside {b : VastitasKernel.MidIR.Block .execution} (at_ : f.blocks[pc]? = some b) {r : Ref} {t}
    (type : f.typeOf r = some t) (here : r.block = pc) : r.slot < b.params.size + b.ops.size := by
  simp only [Function.typeOf, here, at_, Option.bind_eq_bind, Option.bind_some,
    VastitasKernel.MidIR.Block.slotType] at type
  split at type
  · omega
  · simp only [Option.map_eq_some_iff] at type
    obtain ⟨_, found, _⟩ := type
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega

/-- The next operation defines the next slot. -/
theorem Frames.push {b : VastitasKernel.MidIR.Block .execution} (at_ : f.blocks[pc]? = some b)
    (h : Frames env f pc b.params.size live positions F vs n) {op : VastitasKernel.MidIR.Op .execution}
    (next : b.ops.toList[n]? = some op) {v w : Value} (rel : Represents env op.code.result v w) :
    Frames env f pc b.params.size live positions (F.insert ⟨pc, b.params.size + n⟩ v) (vs.push w) (n + 1) := by
  refine ⟨by simp [h.size]; omega, fun r k t slot type inside => ?_⟩
  by_cases same : r = ⟨pc, b.params.size + n⟩
  · subst same
    have here : k = vs.size := by
      simp only [slotOf, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at slot
      rw [h.size]
      split at slot <;> omega
    have known : t = op.code.result := by
      simp only [Function.typeOf, at_, Option.bind_eq_bind, Option.bind_some,
        VastitasKernel.MidIR.Block.slotType] at type
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ← Array.getElem?_toList, next] at type
      exact (Option.some.inj type).symm
    subst here known
    exact ⟨v, w, by simp, by simp, rel⟩
  · have before : r.block = pc → r.slot < b.params.size + n := by
      intro block
      have := inside block
      have : r.slot ≠ b.params.size + n := fun e => same (by cases r; cases block; cases e; rfl)
      omega
    obtain ⟨x, y, hx, hy, rel⟩ := h.slots r k t slot type before
    have inside : k < vs.size := (Array.getElem?_eq_some_iff.mp hy).1
    refine ⟨x, y, ?_, ?_, rel⟩
    · rw [Std.HashMap.getElem?_insert, ite_eq_right (by simpa using Ne.symm same)]
      exact hx
    · rw [Array.getElem?_push_lt inside]
      exact (Array.getElem?_eq_getElem inside).symm.trans hy

/-- What the simulation needs to know about one operation. -/
structure Ready (m : Module .execution) (exact : Prop) (resolver : Resolver)
    (call : Nat → List Value → Option Value) (f : Function .execution) (pc before : Nat)
    (op : VastitasKernel.MidIR.Op .execution) : Prop where
  valid : op.code.valid m.env = true
  types : op.args.mapM f.typeOf = some op.code.operands
  inside : ∀ r ∈ op.args, r.block = pc → r.slot < before
  calls : ∀ t, op.code.callee? = some t → ∀ xs ws, Values m.env t.params xs ws →
    Agree exact (Represents m.env t.result) (resolver.call t xs) (call t.symbol ws)

/-- The operations of one block, from operation `n` to its end. -/
theorem ops_agree (cells : Cells) {m : Module .execution} {c : Code} {table : LLVM.ExactFlow.Table} (data : Data m c table)
    {exact : Prop} (plain : exact → c.primitives = #[]) {resolver : Resolver}
    (primitives : resolver.primitive = VastitasKernel.MidIR.Evaluation.primitiveValue m)
    {call : Nat → List Value → Option Value} {b : VastitasKernel.MidIR.Block .execution}
    (at_ : f.blocks[pc]? = some b)
    (ready : ∀ j op, b.ops.toList[j]? = some op → Ready m exact resolver call f pc (b.params.size + j) op)
    (body : VastitasKernel.MidIR.Op .execution × Nat → Std.HashMap Ref Value →
      Option (ForInStep (Std.HashMap Ref Value)))
    (step : ∀ op i F, body (op, i) F = (op.args.mapM (F[·]?)).bind fun xs =>
      (denote m.env op.code xs resolver cells).bind fun v => some (.yield (F.insert ⟨pc, b.params.size + i⟩ v))) :
    ∀ {ops : List (VastitasKernel.MidIR.Op .execution)} {fops : List Op} {n : Nat} {F vs},
      (∀ j op, ops[j]? = some op → b.ops.toList[n + j]? = some op) →
      ops.mapM (fun op => do translateOp op.code (← op.args.mapM (slotOf pc b.params.size live positions)) table) =
        some fops →
      (∀ op ∈ fops, op.validPrimitive c.primitives.size c.tables = true) →
      Frames m.env f pc b.params.size live positions F vs n →
      Agree exact (fun F vs => Frames m.env f pc b.params.size live positions F vs (n + ops.length))
        (forIn (ops.zipIdx n) F body) (runOps call c fops vs cells)
  | [], _, _, _, _, _, lowered, _, h => by
    cases Option.some.inj lowered
    exact .some h
  | op :: ops, _, n, F, vs, place, lowered, named, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at lowered
    obtain ⟨fop, ⟨slots, slotted, first⟩, fops, rest, rfl⟩ := lowered
    have here := place 0 op rfl
    have ok := ready n op here
    obtain ⟨xs, ws, hxs, hws, rel⟩ := h.reads ok.types slotted ok.inside
    have agree := op_agrees cells data plain first ok.valid (named fop List.mem_cons_self) primitives ok.calls hws rel
    simp only [List.zipIdx_cons, List.forIn_cons, step, hxs, Option.bind_some, runOps, Option.bind_eq_bind,
      Option.bind_assoc]
    refine agree.bind fun v w value => ?_
    have next := ops_agree cells data plain primitives at_ ready body step (ops := ops) (n := n + 1)
      (fun j op found => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using place (j + 1) op (by simpa using found)) rest
      (fun op mem => named op (List.mem_cons_of_mem _ mem)) (h.push at_ here value)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using next

private theorem args_loop (pc : Nat) : ∀ (xs : List Value) (n : Nat) (F : Std.HashMap Ref Value),
    ∃ F', (forIn (xs.zipIdx n) F fun x s => some (ForInStep.yield (s.insert ⟨pc, x.2⟩ x.1))) = some F' ∧
      ∀ r : Ref, F'[r]? = if r.block = pc ∧ n ≤ r.slot ∧ r.slot < n + xs.length then xs[r.slot - n]? else F[r]?
  | [], n, F => ⟨F, rfl, fun r => by simp; omega⟩
  | x :: xs, n, F => by
    obtain ⟨F', run, reads⟩ := args_loop pc xs (n + 1) (F.insert ⟨pc, n⟩ x)
    refine ⟨F', by simpa [List.zipIdx_cons, List.forIn_cons] using run, fun ⟨block, slot⟩ => ?_⟩
    rw [reads, Std.HashMap.getElem?_insert]
    by_cases block : block = pc
    · subst block
      by_cases first : slot = n
      · subst first
        have beyond : ¬ slot + 1 ≤ slot := by omega
        have within : slot < slot + (xs.length + 1) := by omega
        simp [beyond, within]
      · have : ((⟨block, n⟩ : Ref) == ⟨block, slot⟩) = false := by simpa using Ne.symm first
        simp only [this, true_and, List.length_cons, Bool.false_eq_true, ↓reduceIte]
        by_cases later : n + 1 ≤ slot ∧ slot < n + 1 + xs.length
        · rw [ite_eq_left later, ite_eq_left (by omega), show slot - n = (slot - (n + 1)) + 1 by omega, List.getElem?_cons_succ]
        · rw [ite_eq_right later, ite_eq_right (by omega)]
    · simp only [block, false_and, ↓reduceIte]
      rw [ite_eq_right (by simp; intro e; exact absurd e.symm block)]

/-- The entry of block `pc`: its arguments and the captured values, which the
predecessor passes after them. -/
def Enters (env : Environment) (f : Function .execution) (extra : Array (List Ref)) (pc : Nat)
    (F : Std.HashMap Ref Value) (xs ws : List Value) : Prop :=
  ∃ b live ws₁ ws₂ vs₂ ts₂, f.blocks[pc]? = some b ∧ extra[pc]? = some live ∧ ws = ws₁ ++ ws₂ ∧
    Values env b.params.toList xs ws₁ ∧ live.mapM (F[·]?) = some vs₂ ∧ live.mapM f.typeOf = some ts₂ ∧
    Values env ts₂ vs₂ ws₂

/-- After its arguments are bound, a block reads each slot that it can name. -/
theorem frames_enter {extra : Array (List Ref)} {b : VastitasKernel.MidIR.Block .execution} {live : List Ref}
    (at_ : f.blocks[pc]? = some b) (captured : extra[pc]? = some live) {xs ws : List Value}
    (h : Enters env f extra pc F xs ws) {F' : Std.HashMap Ref Value}
    (bound : ∀ r : Ref, F'[r]? = if r.block = pc ∧ 0 ≤ r.slot ∧ r.slot < 0 + xs.length then xs[r.slot - 0]? else F[r]?) :
    xs.length = b.params.size ∧ ws.length = b.params.size + live.length ∧
    Frames env f pc b.params.size live.length (Std.HashMap.ofList (live.zipIdx b.params.size)) F' ws.toArray 0 := by
  obtain ⟨b', live', ws₁, ws₂, vs₂, ts₂, at', captured', rfl, args, reads, types, rest⟩ := h
  cases Option.some.inj (at_.symm.trans at')
  cases Option.some.inj (captured.symm.trans captured')
  have len₁ := args.length
  have len₂ := rest.length
  simp only [Array.length_toList] at len₁
  have count : ts₂.length = live.length := (Support.mapM_some_index types).1
  refine ⟨len₁.1, by simp [len₁.2, len₂.2, count], by simp [len₁.2, len₂.2, count], fun r k t slot type inside => ?_⟩
  by_cases here : r.block = pc
  · have small := inside here
    simp only [slotOf, here, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Nat.add_zero] at slot small
    rw [ite_eq_left small] at slot
    subst slot
    have param : b.params.toList[r.slot]? = some t := by
      simp only [Function.typeOf, here, at_, Option.bind_eq_bind, Option.bind_some,
        VastitasKernel.MidIR.Block.slotType, small, ↓reduceIte] at type
      rw [Array.getElem?_toList]; exact type
    obtain ⟨v, w, hv, hw, rel⟩ := args.get param
    refine ⟨v, w, ?_, ?_, rel⟩
    · rw [bound, ite_eq_left ⟨here, by omega, by omega⟩]; simpa using hv
    · rw [List.getElem?_toArray, List.getElem?_append_left (by omega)]; exact hw
  · have found : (Std.HashMap.ofList (live.zipIdx b.params.size))[r]? = some k := by
      simpa only [slotOf, beq_iff_eq, here, ↓reduceIte] using slot
    obtain ⟨low, place⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp (position_mem found)
    obtain ⟨t', typed, type'⟩ := Support.mapM_some_getElem? types place
    cases Option.some.inj (type.symm.trans type')
    obtain ⟨v, value, read⟩ := Support.mapM_some_getElem? reads place
    obtain ⟨v', w, hv, hw, rel⟩ := rest.get typed
    cases Option.some.inj (value.symm.trans hv)
    refine ⟨v, w, ?_, ?_, rel⟩
    · rw [bound, ite_eq_right (fun e => here e.1)]; exact read
    · rw [List.getElem?_toArray, List.getElem?_append_right (by omega), len₁.2]; exact hw

/-- An edge passes the arguments and then the captured values of its
destination. -/
theorem edge_enters {extra : Array (List Ref)} {b : VastitasKernel.MidIR.Block .execution}
    (at_ : f.blocks[pc]? = some b) (h : Frames env f pc b.params.size live positions F vs b.ops.size)
    {e : VastitasKernel.MidIR.Edge} (passes : f.passes e = true) {live' : List Ref} {ts : List VastitasKernel.MidIR.Ty}
    (captured : extra[e.dest]? = some live') (types : live'.mapM f.typeOf = some ts) {slots : List Nat}
    (slotted : (e.args ++ live').mapM (slotOf pc b.params.size live positions) = some slots) :
    ∃ xs ws, e.args.mapM (F[·]?) = some xs ∧ slots.mapM (vs[·]?) = some ws ∧ Enters env f extra e.dest F xs ws := by
  simp only [Function.passes, Option.any_eq_true, beq_iff_eq] at passes
  obtain ⟨target, found, typed⟩ := passes
  rw [List.mapM_append] at slotted
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at slotted
  obtain ⟨ks₁, slot₁, ks₂, slot₂, rfl⟩ := slotted
  have inside {refs : List Ref} {ts} (types : refs.mapM f.typeOf = some ts) :
      ∀ r ∈ refs, r.block = pc → r.slot < b.params.size + b.ops.size := by
    intro r mem here
    obtain ⟨i, place⟩ := List.getElem?_of_mem mem
    obtain ⟨t, _, type⟩ := Support.mapM_some_getElem? types place
    exact type_inside at_ type here
  obtain ⟨xs, ws₁, hxs, hws₁, rel₁⟩ := h.reads typed slot₁ (inside typed)
  obtain ⟨vs₂, ws₂, hvs₂, hws₂, rel₂⟩ := h.reads types slot₂ (inside types)
  exact ⟨xs, ws₁ ++ ws₂, hxs, by simp [List.mapM_append, hws₁, hws₂],
    target, live', ws₁, ws₂, vs₂, ts, found, captured, rfl, rel₁, hvs₂, types, rel₂⟩

/-! ## Functions -/

/-- The edge of the model for an edge of the execution phase. -/
def EdgeOf (extra : Array (List Ref)) (slot : Ref → Option Nat) (e : VastitasKernel.MidIR.Edge) (e' : Edge) : Prop :=
  e'.dest = e.dest ∧ ∃ live, extra[e.dest]? = some live ∧ (e.args ++ live).mapM slot = some e'.args

/-- The exit of the model for a terminator of the execution phase. -/
inductive ExitOf (extra : Array (List Ref)) (slot : Ref → Option Nat) (diagonals : Array (List UInt64)) :
    Terminator → LLVM.ExactFlow.Exit → Prop
  | ret {token r k} : slot r = some k → ExitOf extra slot diagonals (.ret token r) (.ret k)
  | jump {e e'} : EdgeOf extra slot e e' → ExitOf extra slot diagonals (.jump e) (.jump e')
  | branch {r k yes no yes' no'} : slot r = some k → EdgeOf extra slot yes yes' → EdgeOf extra slot no no' →
      ExitOf extra slot diagonals (.branch r yes no) (.branch k yes' no')
  | invoke {site site' call normal failed normal' failed'} : site.mapM slot = some site' →
      call.site diagonals = some site' → EdgeOf extra slot normal normal' → EdgeOf extra slot failed failed' →
      ExitOf extra slot diagonals (.invoke site normal failed) (.invoke call normal' failed')
  | fail {token refusal} : ExitOf extra slot diagonals (.fail token refusal) (.fail refusal)

/-- A site and its translation perform one call when the values that the site
reads give the same extents. -/
theorem site_call {α β : Type} {slot : α → Option β} {read : α → Option Nat} {read' : β → Option Nat}
    {site : VastitasKernel.MidIR.StorageEffects.Site α} {site' : VastitasKernel.MidIR.StorageEffects.Site β}
    (h : site.mapM slot = some site') (same : ∀ r ∈ site.reads, ∀ k, slot r = some k → read r = read' k) :
    site.call read = site'.call read' := by
  obtain ⟨target, arguments, diagonals, places⟩ := site
  simp only [VastitasKernel.MidIR.StorageEffects.Site.mapM, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨arguments', mapped, rfl⟩ := h
  simp only [VastitasKernel.MidIR.StorageEffects.Site.call, Option.pure_def, Option.bind_eq_bind]
  refine congrArg (Option.bind · _) ?_
  simp only [VastitasKernel.MidIR.StorageEffects.Site.reads] at same
  induction arguments generalizing arguments' with
  | nil => cases Option.some.inj mapped; rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at mapped
    obtain ⟨a', one, rest', more, rfl⟩ := mapped
    have tail := ih (fun r mem => same r (by
      obtain ⟨x, inside, value⟩ := List.mem_filterMap.mp mem
      exact List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ inside, value⟩)) rest' more
    have head : a.word read = a'.word read' := by
      cases a with
      | constant n => cases Option.some.inj one; rfl
      | extent x =>
        obtain ⟨k, found, rfl⟩ := Option.map_eq_some_iff.mp one
        simp only [VastitasKernel.MidIR.StorageEffects.Argument.word]
        rw [same x (List.mem_filterMap.mpr ⟨.extent x, List.mem_cons_self, rfl⟩) k found]
    rw [List.mapM_cons, List.mapM_cons, head, tail]

private theorem mapM_types {kind : VastitasKernel.MidIR.Ty → Option ExactLibrary.Kind} : ∀ {live : List Ref} {ks},
    live.mapM (fun r => (f.typeOf r).bind kind) = some ks → ∃ ts, live.mapM f.typeOf = some ts
  | [], _, _ => ⟨[], rfl⟩
  | r :: live, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_, ⟨t, type, _⟩, _, rest, _⟩ := h
    obtain ⟨ts, types⟩ := mapM_types rest
    exact ⟨t :: ts, by simp [List.mapM_cons, type, types]⟩

private theorem edge_of {extra : Array (List Ref)} {slot : Ref → Option Nat} {e : VastitasKernel.MidIR.Edge}
    {e' : Edge} (h : (extra[e.dest]?.bind fun live =>
      ((e.args ++ live).mapM slot).bind fun slots => some (Edge.mk e.dest slots)) = some e') :
    EdgeOf extra slot e e' := by
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨live, captured, slots, slotted, rfl⟩ := h
  exact ⟨rfl, live, captured, slotted⟩

/-- The parts of a translated block. -/
theorem translate_block {extra : Array (List Ref)} {b : VastitasKernel.MidIR.Block .execution}
    {table : LLVM.ExactFlow.Table} {blk : Block}
    (h : LLVM.ExactFlow.translateBlock f extra b pc table = some blk) :
    ∃ live, extra[pc]? = some live ∧ blk.params.length = b.params.size + live.length ∧
      (∃ ts, live.mapM f.typeOf = some ts) ∧
      b.ops.toList.mapM (fun op => do
        translateOp op.code (← op.args.mapM (slotOf pc b.params.size live.length
          (Std.HashMap.ofList (live.zipIdx b.params.size)))) table) = some blk.ops ∧
      ExitOf extra (slotOf pc b.params.size live.length (Std.HashMap.ofList (live.zipIdx b.params.size)))
        table.diagonals b.term blk.exit := by
  simp only [LLVM.ExactFlow.translateBlock, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨live, captured, kinds, own, kinds', others, ops, lowered, exit, last, rfl⟩ := h
  refine ⟨live, captured, ?_, mapM_types others, lowered, ?_⟩
  · have := (Support.mapM_some_index own).1
    have := (Support.mapM_some_index others).1
    simp_all
  · split at last
    · rename_i eq
      rw [eq]
      obtain ⟨k, slot, rfl⟩ := Option.map_eq_some_iff.mp last
      exact .ret slot
    · rename_i eq
      rw [eq]
      obtain ⟨e', edge, rfl⟩ := Option.map_eq_some_iff.mp last
      exact .jump (edge_of edge)
    · rename_i eq
      rw [eq]
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at last
      obtain ⟨k, slot, yes, first, no, second, rfl⟩ := last
      exact .branch slot (edge_of (by simpa only [Option.bind_eq_some_iff, Option.some.injEq] using first))
        (edge_of (by simpa only [Option.bind_eq_some_iff, Option.some.injEq] using second))
    · rename_i eq
      rw [eq]
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at last
      obtain ⟨call, found, normal, first, failed, second, rfl⟩ := last
      simp only [LLVM.ExactFlow.translateCall, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, guard] at found
      obtain ⟨site', mapped, _, _, _, resolved, rfl⟩ := found
      refine .invoke mapped ?_ (edge_of (by simpa only [Option.bind_eq_some_iff, Option.some.injEq] using first))
        (edge_of (by simpa only [Option.bind_eq_some_iff, Option.some.injEq] using second))
      split at resolved
      · assumption
      · cases resolved
    · rename_i eq
      rw [eq]
      cases Option.some.inj last
      exact .fail

/-- The checks of one block. -/
theorem typed_block (h : f.typed env = true) {b : VastitasKernel.MidIR.Block .execution}
    (at_ : f.blocks[pc]? = some b) :
    (∀ j op, b.ops.toList[j]? = some op → op.code.valid env = true ∧
      op.args.mapM f.typeOf = some op.code.operands ∧ ∀ r ∈ op.args, r.block = pc → r.slot < b.params.size + j) ∧
    match b.term with
    | .ret _ value => f.typeOf value = some f.result
    | .jump edge => f.passes edge = true
    | .branch condition yes no => f.typeOf condition = some .bool ∧ f.passes yes = true ∧ f.passes no = true
    | .invoke site normal failure => (∀ r ∈ site.reads, f.typeOf r = some .int) ∧ f.passes normal = true ∧
      f.passes failure = true ∧ f.stops failure = true
    | .fail .. => True := by
  simp only [Function.typed, Bool.and_eq_true, List.all_eq_true] at h
  have here := h.2 (b, pc) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using at_))
  refine ⟨fun j op found => ?_, ?_⟩
  · have one := here.1.2 (op, j) (List.mk_mem_zipIdx_iff_getElem?.mpr found)
    simp only [beq_iff_eq, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at one
    exact ⟨one.1.1, one.1.2, fun r mem block => (one.2 r mem).resolve_left (absurd block)⟩
  · have last := here.2
    split at last <;> simp_all

private def choose {β : Type} (yes no : β) : Value → Option β
  | .boolean bit => some (if bit then yes else no)
  | _ => none

/-- Two runs that performed the same calls in the same order. Both stopped at a
failed call, or both returned, with related values. -/
def Ran (env : Environment) (t : VastitasKernel.MidIR.Ty) (x y : Outcome Value) : Prop :=
  x.1 = y.1 ∧ Option.Rel (Represents env t) x.2 y.2

/-- The run of the blocks of one function from a related entry, under any
storage runtime. -/
theorem graph_agree (cells : Cells) {σ : Type} (host : Host σ) {m : Module .execution} {c : Code} {table : LLVM.ExactFlow.Table} (data : Data m c table)
    {exact : Prop} (plain : exact → c.primitives = #[]) {resolver : Resolver}
    (primitives : resolver.primitive = VastitasKernel.MidIR.Evaluation.primitiveValue m)
    {call : Nat → List Value → Option Value} {extra : Array (List Ref)} {fn : Func}
    (blocks : ∀ (pc : Nat) b, f.blocks[pc]? = some b →
      ∃ blk, fn.blocks[pc]? = some blk ∧ LLVM.ExactFlow.translateBlock f extra b pc table = some blk)
    (named : ∀ (pc : Nat) blk, fn.blocks[pc]? = some blk → ∀ op ∈ blk.ops,
      op.validPrimitive c.primitives.size c.tables = true)
    (typed : f.typed m.env = true)
    (calls : ∀ (pc : Nat) b, f.blocks[pc]? = some b → ∀ op ∈ b.ops.toList, ∀ t, op.code.callee? = some t →
      ∀ xs ws, Values m.env t.params xs ws →
        Agree exact (Represents m.env t.result) (resolver.call t xs) (call t.symbol ws)) :
    ∀ fuel pc F xs ws state, Enters m.env f extra pc F xs ws →
      Agree exact (Ran m.env f.result)
        (HostRun.go host (f.blocks.map (observed cells resolver m.env)) fuel pc F xs state)
        (hostBlocks host call c fn fuel pc ws state cells)
  | 0, _, _, _, _, _, _ => by
    rw [HostRun.go, hostBlocks]
    exact .none
  | fuel + 1, pc, F, xs, ws, state, enters => by
    obtain ⟨b, live, _, _, _, _, at_, captured, _⟩ := id enters
    obtain ⟨blk, place, lowered⟩ := blocks pc b at_
    obtain ⟨live', captured', arity, _, ops, exit⟩ := translate_block lowered
    cases Option.some.inj (captured.symm.trans captured')
    obtain ⟨F₀, bind, bound⟩ := args_loop pc xs 0 F
    obtain ⟨len, len', frames⟩ := frames_enter at_ captured enters bound
    obtain ⟨checked, last⟩ := typed_block typed at_
    rw [HostRun.go, hostBlocks]
    simp only [HostRun.blockValues, Array.getElem?_map, at_, Option.map_some, observed, place, len, len', arity, guard, beq_self_eq_true,
      ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Array.toList_map, List.zipIdx_map,
      List.forIn_map, bind, Option.bind_fun_some]
    refine Agree.bind (ops_agree cells data plain primitives at_ (call := call) (live := live.length)
      (positions := Std.HashMap.ofList (live.zipIdx b.params.size))
      (fun j op found => ⟨(checked j op found).1, (checked j op found).2.1, (checked j op found).2.2,
        calls pc b at_ op (List.mem_of_getElem? found)⟩)
      _ ?_ (ops := b.ops.toList) (n := 0) (fun j op found => by simpa using found) ops
      (named pc blk place) frames) fun F₁ vs₁ after => ?_
    · intro _ _ _; rfl
    simp only [Nat.zero_add, Array.length_toList] at after
    have go {e : VastitasKernel.MidIR.Edge} {e' : Edge} (ok : f.passes e = true)
        (edge : EdgeOf extra (slotOf pc b.params.size live.length (Std.HashMap.ofList (live.zipIdx b.params.size))) e e')
        (state : σ) : Agree exact (Ran m.env f.result)
          ((e.args.mapM (F₁[·]?)).bind fun xs =>
            HostRun.go host (f.blocks.map (observed cells resolver m.env)) fuel e.dest F₁ xs state)
          ((e'.args.mapM (vs₁[·]?)).bind fun ws => hostBlocks host call c fn fuel e'.dest ws state cells) := by
      obtain ⟨dest, live', captured, slots⟩ := edge
      have passes := ok
      simp only [Function.passes, Option.any_eq_true] at passes
      obtain ⟨target, found, _⟩ := passes
      obtain ⟨_, _, next⟩ := blocks _ target found
      obtain ⟨live₂, captured₂, _, ⟨ts, types⟩, _⟩ := translate_block next
      cases Option.some.inj (captured.symm.trans captured₂)
      obtain ⟨xs, ws, hxs, hws, enters⟩ := edge_enters at_ after ok captured types slots
      rw [hxs, hws, dest]
      exact graph_agree cells host data plain primitives blocks named typed calls fuel e.dest F₁ xs ws state enters
    have reads {r : Ref} {k t} (type : f.typeOf r = some t)
        (slot : slotOf pc b.params.size live.length (Std.HashMap.ofList (live.zipIdx b.params.size)) r = some k) :
        ∃ v w, F₁[r]? = some v ∧ vs₁[k]? = some w ∧ Represents m.env t v w :=
      after.slots r k t slot type (type_inside at_ type)
    generalize b.term = term at exit last
    generalize blk.exit = out at exit
    cases exit with
    | ret slot =>
      obtain ⟨v, w, hv, hw, rel⟩ := reads last slot
      simp only [hv, hw]
      exact .some ⟨rfl, .some rel⟩
    | jump edge => exact go last edge state
    | branch slot yes no =>
      obtain ⟨v, w, hv, hw, rel⟩ := reads last.1 slot
      have same : choose true false v = choose true false w := by
        refine scalar_same (choose true false) (fun v o => ?_) rel
        rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rfl
      simp only [hv, branchEdge, hw]
      cases v with
      | boolean bit =>
        cases w with
        | boolean bit' =>
          have : bit = bit' := by cases bit <;> cases bit' <;> first | rfl | cases same
          subst this
          cases bit
          · exact go last.2.2 no state
          · exact go last.2.1 yes state
        | _ => cases same
      | _ =>
        cases w with
        | boolean => cases same
        | _ => exact .none
    | invoke mapped resolved normal failed =>
      rw [data.diagonals] at resolved
      have formed := site_call (read := VastitasKernel.MidIR.Evaluation.readExtent F₁)
        (read' := fun slot => (vs₁[slot]?).bind VastitasKernel.MidIR.Evaluation.extent?) mapped
        fun r mem k slot => by
          obtain ⟨v, w, hv, hw, rel⟩ := reads (last.1 r mem) slot
          simp only [VastitasKernel.MidIR.Evaluation.readExtent, hv, hw, Option.bind_some]
          refine scalar_same VastitasKernel.MidIR.Evaluation.extent? (fun v o => ?_) rel
          rcases opaque_cases o with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rfl
      simp only [physicalCall_site resolved, formed]
      refine Agree.bind (R := Eq) ⟨fun v e => ⟨v, e, rfl⟩, fun _ v e => ⟨v, e, rfl⟩⟩ fun physical _ same => ?_
      subst same
      refine Agree.map (R := Ran m.env f.result) ?_ fun _ _ same =>
        ⟨congrArg (List.cons _) same.1, same.2⟩
      split
      · exact go last.2.1 normal _
      · exact go last.2.2.1 failed _
    | fail => exact .some ⟨rfl, .none⟩

private theorem guarded {p : Prop} [Decidable p] {u : Unit} (h : (if p then some () else failure) = some u) : p := by
  split at h
  · assumption
  · cases h

/-- The translated blocks of a function, one for each block. -/
theorem translate_function {table : LLVM.ExactFlow.Table} {exported : Option String} {fn : Func}
    (h : LLVM.ExactFlow.translateFn env f table exported = some fn) :
    f.typed env = true ∧ ∃ extra, extra[0]? = some [] ∧ fn.blocks.size = f.blocks.size ∧
      ∀ (pc : Nat) b, f.blocks[pc]? = some b →
        ∃ blk, fn.blocks[pc]? = some blk ∧ LLVM.ExactFlow.translateBlock f extra b pc table = some blk := by
  simp only [LLVM.ExactFlow.translateFn, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq, guard] at h
  obtain ⟨_, valid, extra, _, _, first, blocks, lowered, _, _, rfl⟩ := h
  have valid := guarded valid
  have first := guarded first
  simp only [Bool.and_eq_true, VastitasKernel.MidIR.validFunction] at valid
  have each := Support.array_list_mapM lowered
  have size := (Support.mapM_some_index each).1
  refine ⟨valid.1.1, extra, eq_of_beq first, by simpa using size, fun pc b at_ => ?_⟩
  have place : f.blocks.zipIdx.toList[pc]? = some (b, pc) := by
    simpa [Array.getElem?_zipIdx] using at_
  obtain ⟨blk, found, made⟩ := Support.mapM_some_getElem? each place
  exact ⟨blk, by simpa using found, made⟩

private theorem steps_equal (cells : Cells) {extra : Array (List Ref)} {fn : Func} {table : LLVM.ExactFlow.Table}
    (size : fn.blocks.size = f.blocks.size)
    (blocks : ∀ (pc : Nat) b, f.blocks[pc]? = some b →
      ∃ blk, fn.blocks[pc]? = some blk ∧ LLVM.ExactFlow.translateBlock f extra b pc table = some blk)
    (resolver : Resolver) : graphSteps (f.blocks.map (observed cells resolver env)) = fn.steps := by
  have back {pc : Nat} {b blk} (lowered : LLVM.ExactFlow.translateBlock f extra b pc table = some blk) :
      (b.term.back? pc).isSome = (blk.back? pc).isSome := by
    obtain ⟨_, _, _, _, _, exit⟩ := translate_block lowered
    simp only [LLVM.ExactFlow.Block.back?]
    generalize b.term = term at exit
    generalize blk.exit = out at exit
    cases exit with
    | jump edge => simp only [Terminator.back?, edge.1]
    | _ => rfl
  have same : ((f.blocks.map (observed cells resolver env)).toList.zipIdx.any fun (b, i) => (b.term.back? i).isSome) =
      fn.looping := by
    rw [Bool.eq_iff_iff]
    simp only [LLVM.ExactFlow.Func.looping, List.any_eq_true, Prod.exists, List.mk_mem_zipIdx_iff_getElem?,
      Array.getElem?_toList, Array.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨_, pc, ⟨b, at_, rfl⟩, yes⟩
      obtain ⟨blk, found, lowered⟩ := blocks pc b at_
      exact ⟨blk, pc, found, (back lowered).symm.trans yes⟩
    · rintro ⟨blk, pc, found, yes⟩
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      have at_ := Array.getElem?_eq_getElem (size ▸ inside)
      obtain ⟨blk', found', lowered⟩ := blocks pc _ at_
      cases Option.some.inj (found.symm.trans found')
      exact ⟨_, pc, ⟨_, at_, rfl⟩, (back lowered).trans yes⟩
  simp only [graphSteps, same, LLVM.ExactFlow.Func.steps, Array.size_map, size]

/-- One translated function under any storage runtime, given its calls. -/
theorem function_host (cells : Cells) {σ : Type} (host : Host σ) {m : Module .execution} {c : Code} {table : LLVM.ExactFlow.Table} (data : Data m c table)
    {exact : Prop} (plain : exact → c.primitives = #[]) {resolver : Resolver}
    (primitives : resolver.primitive = VastitasKernel.MidIR.Evaluation.primitiveValue m)
    {call : Nat → List Value → Option Value} {exported : Option String} {fn : Func}
    (lowered : LLVM.ExactFlow.translateFn m.env f table exported = some fn)
    (named : ∀ (pc : Nat) blk, fn.blocks[pc]? = some blk → ∀ op ∈ blk.ops,
      op.validPrimitive c.primitives.size c.tables = true)
    (calls : ∀ (pc : Nat) b, f.blocks[pc]? = some b → ∀ op ∈ b.ops.toList, ∀ t, op.code.callee? = some t →
      ∀ xs ws, Values m.env t.params xs ws →
        Agree exact (Represents m.env t.result) (resolver.call t xs) (call t.symbol ws))
    {xs ws : List Value} (h : Values m.env f.params.toList xs ws) (state : σ) :
    Agree exact (Ran m.env f.result)
      (HostRun.go host (f.blocks.map (observed cells resolver m.env))
        (graphSteps (f.blocks.map (observed cells resolver m.env))) 0 {} xs state)
      (hostBlocks host call c fn fn.steps 0 ws state cells) := by
  obtain ⟨typed, extra, first, size, blocks⟩ := translate_function lowered
  have entry := typed
  simp only [Function.typed, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at entry
  obtain ⟨⟨⟨start, at_, params⟩, _⟩, _⟩ := entry
  rw [steps_equal cells size blocks]
  exact graph_agree cells host data plain primitives blocks named typed calls _ 0 _ xs ws state
    ⟨start, [], ws, [], [], [], at_, first, by simp, params ▸ h, rfl, rfl, .nil⟩

/-- One translated function, given its calls. -/
theorem function_agree {m : Module .execution} {c : Code} {table : LLVM.ExactFlow.Table} (data : Data m c table)
    {exact : Prop} (plain : exact → c.primitives = #[]) {resolver : Resolver}
    (primitives : resolver.primitive = VastitasKernel.MidIR.Evaluation.primitiveValue m)
    {call : Nat → List Value → Option Value} {exported : Option String} {fn : Func}
    (lowered : LLVM.ExactFlow.translateFn m.env f table exported = some fn)
    (named : ∀ (pc : Nat) blk, fn.blocks[pc]? = some blk → ∀ op ∈ blk.ops,
      op.validPrimitive c.primitives.size c.tables = true)
    (calls : ∀ (pc : Nat) b, f.blocks[pc]? = some b → ∀ op ∈ b.ops.toList, ∀ t, op.code.callee? = some t →
      ∀ xs ws, Values m.env t.params xs ws →
        Agree exact (Represents m.env t.result) (resolver.call t xs) (call t.symbol ws))
    {xs ws : List Value} (h : Values m.env f.params.toList xs ws) :
    Agree exact (Represents m.env f.result) (VastitasKernel.MidIR.Evaluation.runWith m.env f resolver xs)
      (runBlocks call c fn fn.steps 0 ws) := by
  rw [VastitasKernel.MidIR.Evaluation.runWith, HostRun.runGraph_accept, runBlocks_accept]
  refine (function_host noCells accept data plain primitives lowered named calls h ()).bind fun x y same => ?_
  obtain ⟨_, x⟩ := x
  obtain ⟨_, y⟩ := y
  cases same.2 with
  | some rel => exact .some rel
  | none => exact .none

/-! ## Modules -/

private theorem lookup_position {α : Type} [BEq α] [LawfulBEq α] {a : α} {i : Nat} : ∀ {l : List α} {n : Nat},
    (l.zipIdx n).lookup a = some i → n ≤ i ∧ l[i - n]? = some a
  | [], _, h => by simp at h
  | x :: l, n, h => by
    simp only [List.zipIdx_cons, List.lookup] at h
    split at h
    · rename_i same
      cases Option.some.inj h
      simp [eq_of_beq same]
    · obtain ⟨low, found⟩ := lookup_position h
      refine ⟨by omega, ?_⟩
      rw [show i - n = (i - (n + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact found

/-- The parts of a translated module. -/
theorem translate_module {m : Module .execution} {header outputs names} {c : Code}
    (h : LLVM.ExactFlow.translate m header outputs names = some c) :
    m.linked = true ∧ (∀ f, Data m c ((LLVM.ExactFlow.Table.of m).for m outputs f)) ∧
      (∀ fn ∈ c.functions.toList, fn.validData c.primitives.size c.tables c.diagonals = true) ∧
      m.functions.mapM (fun f => LLVM.ExactFlow.translateFn m.env f ((LLVM.ExactFlow.Table.of m).for m outputs f)
        names[f.coreId]?.join) = some c.functions := by
  simp only [LLVM.ExactFlow.translate, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq, guard] at h
  obtain ⟨_, symbols, _, _, calls, selected, tables, dense, functions, lowered, _, valid, rfl⟩ := h
  have symbols := guarded symbols
  have valid := guarded valid
  simp only [Bool.and_eq_true, VastitasKernel.MidIR.validSymbols] at symbols
  simp only [LLVM.ExactFlow.Code.valid, LLVM.ExactFlow.validFunctions, Bool.and_eq_true, List.all_eq_true] at valid
  have count := (Support.mapM_some_index selected).1
  refine ⟨symbols.2.1, fun f => ⟨?_, ?_, ?_, rfl⟩, fun fn mem => (valid.2 fn mem).1, lowered⟩
  · intro declaration operands result slots op lowered
    obtain ⟨index, inputs, kind, named, call, rfl, found, made, at_⟩ :=
      VastitasOracle.ExactFlow.translated_primitive (m := m) selected
        (show translateOp (.primitive declaration operands result) slots (LLVM.ExactFlow.Table.of m) = some op from
          lowered)
    refine ⟨index, inputs, kind, named, call, rfl, ?_, found, made, ?_⟩
    · simp only [LLVM.ExactFlow.translateOp, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, Op.primitive.injEq] at lowered
      obtain ⟨_, _, _, _, _, kinded, _, _, rfl, _⟩ := lowered
      exact kinded
    · simp only [List.getElem?_toArray] at at_ ⊢
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
      exact at_
  · intro call index at_
    obtain ⟨low, found⟩ := lookup_position (l := LLVM.ExactFlow.packageCalls m) at_
    simp only [List.getElem?_toArray]
    rw [List.getElem?_append_right (by omega), count]
    exact found
  · intro site index at_
    obtain ⟨_, found⟩ := lookup_position (l := LLVM.ExactFlow.lookupSites m) at_
    obtain ⟨rows, here, made⟩ := Support.mapM_some_getElem? dense found
    exact ⟨rows, made, by simpa using here⟩

/-- A translated module passes the checks of the model. -/
theorem translate_valid {m : Module .execution} {header outputs names} {c : Code}
    (h : LLVM.ExactFlow.translate m header outputs names = some c) : c.valid = true := by
  simp only [LLVM.ExactFlow.translate, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, valid, rfl⟩ := h
  exact guarded valid

/-- The function at an index of a valid module stops at a failed storage call. -/
theorem stops_of_valid {c : Code} (valid : c.valid = true) {i : Nat} {f : Func} (at_ : c.functions[i]? = some f) :
    ∀ (i : Nat) b storage normal failed, f.blocks[i]? = some b → b.exit = .invoke storage normal failed →
      f.stops failed = true := by
  intro i b storage normal failed place exit
  simp only [LLVM.ExactFlow.Code.valid, LLVM.ExactFlow.validFunctions, Bool.and_eq_true, List.all_eq_true] at valid
  have data := (valid.2 f (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))).1
  simp only [LLVM.ExactFlow.Func.validData, List.all_eq_true, Bool.and_eq_true] at data
  have last := (data b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? place))).2
  simp only [exit, Bool.and_eq_true] at last
  exact last.2

/-- A translated module keeps the target, the entry and the output blocks. -/
theorem translate_frame {m : Module .execution} {header outputs names} {c : Code}
    (h : LLVM.ExactFlow.translate m header outputs names = some c) :
    c.header = header ∧ c.entry = m.entry ∧ c.outputs = outputs := by
  simp only [LLVM.ExactFlow.translate, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

private theorem named_at {c : Code} {fn : Func} {i : Nat}
    (valid : ∀ fn ∈ c.functions.toList, fn.validData c.primitives.size c.tables c.diagonals = true)
    (found : c.functions[i]? = some fn) {pc : Nat} {blk : Block} (place : fn.blocks[pc]? = some blk) :
    ∀ op ∈ blk.ops, op.validPrimitive c.primitives.size c.tables = true := by
  have valid := valid fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))
  simp only [LLVM.ExactFlow.Func.validData, List.all_eq_true, Bool.and_eq_true] at valid
  exact (valid blk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? place))).1

private theorem callee_at {m : Module .execution} (linked : m.linked = true) {i : Nat}
    (at_ : m.functions[i]? = some f) {b : VastitasKernel.MidIR.Block .execution} (place : f.blocks[pc]? = some b)
    {op : VastitasKernel.MidIR.Op .execution} (mem : op ∈ b.ops.toList) {t : VastitasKernel.MidIR.CallTarget}
    (called : op.code.callee? = some t) : ∃ g, m.functions[t.symbol]? = some g ∧ g.target = t := by
  simp only [Module.linked, Array.all_eq_true_iff_forall_mem] at linked
  have link := linked f (Array.mem_of_getElem? at_) b (Array.mem_of_getElem? place) op (by simpa using mem)
  simpa only [called, Option.all_some, Option.any_eq_true, decide_eq_true_eq] using link

/-- Each function of a translated module agrees with its function of the
execution phase, for all arguments of the types of its parameters. -/
theorem module_agree {m : Module .execution} {header outputs names} {c : Code}
    (h : LLVM.ExactFlow.translate m header outputs names = some c) {exact : Prop} (plain : exact → c.primitives = #[]) :
    ∀ (depth : Nat) (t : VastitasKernel.MidIR.CallTarget) (f : Function .execution),
      m.functions[t.symbol]? = some f → f.target = t → ∀ xs ws, Values m.env t.params xs ws →
        Agree exact (Represents m.env t.result) (VastitasKernel.MidIR.Evaluation.invoke m depth t xs)
          (invoke c depth t.symbol ws)
  | 0, _, _, _, _, _, _, _ => .none
  | depth + 1, t, f, at_, same, xs, ws, rel => by
    obtain ⟨linked, data, valid, functions⟩ := translate_module h
    obtain ⟨fn, found, lowered⟩ := Support.mapM_some_getElem? (Support.array_list_mapM functions)
      (index := t.symbol) (by simpa using at_)
    simp only [Array.getElem?_toList] at found
    subst same
    simp only [VastitasKernel.MidIR.Evaluation.invoke, invoke, at_, found, guard, Option.bind_eq_bind,
      Option.bind_some, decide_true, ↓reduceIte, Option.pure_def]
    refine function_agree (data f) plain rfl lowered (fun _ _ place => named_at valid found place)
      (fun pc b place op mem t called xs ws rel => ?_) rel
    obtain ⟨g, at', same⟩ := callee_at linked at_ place mem called
    exact module_agree h plain depth t g at' same xs ws rel

/-- Each function of a translated module performs the storage calls of its
function of the execution phase under every storage runtime. Both runs stop at
the same failed call, or both return with related values. -/
theorem translate_host (cells : Cells) {m : Module .execution} {header outputs names} {c : Code}
    (h : LLVM.ExactFlow.translate m header outputs names = some c) {exact : Prop} (plain : exact → c.primitives = #[])
    {i : Nat} {f : Function .execution} (at_ : m.functions[i]? = some f) :
    ∃ fn, c.functions[i]? = some fn ∧ ∀ {σ : Type} (host : Host σ) (depth : Nat) (state : σ) (xs ws : List Value),
      Values m.env f.params.toList xs ws →
        let blocks := f.blocks.map (observed cells ⟨VastitasKernel.MidIR.Evaluation.invoke m depth,
          VastitasKernel.MidIR.Evaluation.primitiveValue m⟩ m.env)
        Agree exact (Ran m.env f.result) (HostRun.go host blocks (graphSteps blocks) 0 {} xs state)
          (hostBlocks host (invoke c depth) c fn fn.steps 0 ws state cells) := by
  obtain ⟨linked, data, valid, functions⟩ := translate_module h
  obtain ⟨fn, found, lowered⟩ := Support.mapM_some_getElem? (Support.array_list_mapM functions)
    (index := i) (by simpa using at_)
  simp only [Array.getElem?_toList] at found
  refine ⟨fn, found, fun host depth state xs ws rel => ?_⟩
  refine function_host cells host (data f) plain rfl lowered (fun _ _ place => named_at valid found place)
    (fun pc b place op mem t called xs ws rel => ?_) rel state
  obtain ⟨g, at', same⟩ := callee_at linked at_ place mem called
  exact module_agree h plain depth t g at' same xs ws rel

/-- What a translated module says about its functions, for every argument list
of the parameter types and every call depth. A value of the execution phase
is the value of the model. Without runtime calls the converse holds. A runtime
call reads erased values, so it can have a value where the checked call has
none. A run within the limits of the evaluator gives the value without them. -/
def Computes (m : Module .execution) (c : Code) : Prop :=
  ∀ (t : VastitasKernel.MidIR.CallTarget) (f : Function .execution), m.functions[t.symbol]? = some f → f.target = t →
    ∀ xs ws, Values m.env t.params xs ws → ∀ d,
      (∀ v, VastitasKernel.MidIR.Evaluation.invoke m d t xs = some v →
        ∃ w, invoke c d t.symbol ws = some w ∧ Represents m.env t.result v w) ∧
      (c.primitives = #[] → ∀ w, invoke c d t.symbol ws = some w →
        ∃ v, VastitasKernel.MidIR.Evaluation.invoke m d t xs = some v ∧ Represents m.env t.result v w) ∧
      ∀ s w s', LLVM.ExactFlow.invoke c d t.symbol ws s = .ok (w, s') → invoke c d t.symbol ws = some w

theorem translate_computes {m : Module .execution} {header outputs names} {c : Code}
    (h : LLVM.ExactFlow.translate m header outputs names = some c) : Computes m c := by
  intro t f at_ same xs ws rel d
  have agree := module_agree h (exact := c.primitives = #[]) id d t f at_ same xs ws rel
  exact ⟨agree.forward, fun plain w e => agree.back plain w e, fun s w s' run => invoke_runs c d t.symbol ws s w s' run⟩

/-! ## Storage calls -/

private theorem calls_of_blocks {α β γ δ : Type} (f : α → Option γ) (g : β → Option δ) (r : δ → Option γ) :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length →
      (∀ (i : Nat) (x : α) (y : β), xs[i]? = some x → ys[i]? = some y →
        (f x = none ∧ g y = none) ∨ ∃ a b, f x = some a ∧ g y = some b ∧ r b = some a) →
      (ys.filterMap g).mapM r = some (xs.filterMap f)
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, len, each => by
    have rest := calls_of_blocks f g r xs ys (by simpa using len) fun i x y hx hy =>
      each (i + 1) x y (by simpa using hx) (by simpa using hy)
    rcases each 0 x y rfl rfl with ⟨hx, hy⟩ | ⟨a, b, hx, hy, same⟩
    · simp [hx, hy, rest]
    · simp [hx, hy, List.mapM_cons, same, rest]

private theorem shape_of_mapM {α β : Type} {slot : α → Option β} {site : VastitasKernel.MidIR.StorageEffects.Site α}
    {site' : VastitasKernel.MidIR.StorageEffects.Site β} (h : site.mapM slot = some site') : site'.shape = site.shape := by
  obtain ⟨target, arguments, diagonals, places⟩ := site
  simp only [VastitasKernel.MidIR.StorageEffects.Site.mapM, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨arguments', mapped, rfl⟩ := h
  simp only [VastitasKernel.MidIR.StorageEffects.Site.shape, VastitasKernel.MidIR.StorageEffects.Site.mk.injEq,
    true_and, and_true]
  induction arguments generalizing arguments' with
  | nil => cases Option.some.inj mapped; rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at mapped
    obtain ⟨a', one, rest', more, rfl⟩ := mapped
    rw [List.map_cons, List.map_cons, ih rest' more]
    cases a with
    | constant n => cases Option.some.inj one; rfl
    | extent x =>
      obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp one
      rfl

/-- A translated function has the storage calls of the execution phase in the
order of its blocks, with the same constant operands, the same places of the
extents that it reads and the same coefficient tables. -/
theorem translate_storage {table : LLVM.ExactFlow.Table} {exported : Option String} {fn : Func}
    (h : LLVM.ExactFlow.translateFn env f table exported = some fn) :
    fn.storageCalls.mapM (fun call => (call.site table.diagonals).map (·.shape)) =
      some ((VastitasKernel.MidIR.StorageEntry.calls f).map (·.shape)) := by
  obtain ⟨_, extra, _, size, blocks⟩ := translate_function h
  rw [VastitasKernel.MidIR.StorageEntry.calls, List.map_filterMap]
  refine calls_of_blocks _ _ _ _ _ (by simpa using size) fun i b blk hb hblk => ?_
  obtain ⟨blk', found, lowered⟩ := blocks i b (by simpa using hb)
  cases Option.some.inj ((by simpa using hblk : fn.blocks[i]? = some blk).symm.trans found)
  obtain ⟨_, _, _, _, _, exit⟩ := translate_block lowered
  simp only [VastitasKernel.MidIR.StorageEntry.Block.site?]
  generalize b.term = term at exit
  generalize blk.exit = out at exit
  cases exit with
  | invoke mapped resolved => exact .inr ⟨_, _, rfl, rfl, by rw [resolved, Option.map_some, shape_of_mapM mapped]⟩
  | _ => exact .inl ⟨rfl, rfl⟩

end Blocks

/-! ## Larger call depths -/

section Depth
open StageValidation (Extends)

private theorem evalOp_mono {call call' : Nat → List Value → Option Value}
    (more : ∀ i args, Extends (call i args) (call' i args)) (vs : Array Value) (op : Op)
    (table : Array PrimitiveCall) (tables : Array FiniteTable) :
    Extends (evalOp call vs op table tables) (evalOp call' vs op table tables) := by
  cases op with
  | exact o => cases o <;> exact Extends.refl _
  | invoke i args => exact Extends.bind (Extends.refl _) fun _ => more i _
  | _ => exact Extends.refl _

private theorem runOps_mono {call call' : Nat → List Value → Option Value}
    (more : ∀ i args, Extends (call i args) (call' i args)) (c : Code) :
    ∀ (ops : List Op) (vs : Array Value), Extends (runOps call c ops vs) (runOps call' c ops vs)
  | [], _ => Extends.refl _
  | op :: ops, vs => Extends.bind (evalOp_mono more vs op _ _) fun _ => runOps_mono more c ops _

/-- The blocks of a function keep their outcome when its calls have more values. -/
theorem hostBlocks_mono {σ : Type} (host : Host σ) {call call' : Nat → List Value → Option Value}
    (more : ∀ i args, Extends (call i args) (call' i args)) (c : Code) (f : Func) :
    ∀ (fuel i : Nat) (args : List Value) (state : σ),
      Extends (hostBlocks host call c f fuel i args state) (hostBlocks host call' c f fuel i args state)
  | 0, _, _, _ => Extends.none _
  | fuel + 1, i, args, state => by
    rw [hostBlocks, hostBlocks]
    refine Extends.bind (Extends.refl _) fun b => Extends.bind (Extends.refl _) fun _ =>
      Extends.bind (runOps_mono more c b.ops _) fun vs => ?_
    have go (e : Edge) (state : σ) :
        Extends ((e.args.mapM (vs[·]?)).bind fun args => hostBlocks host call c f fuel e.dest args state)
          ((e.args.mapM (vs[·]?)).bind fun args => hostBlocks host call' c f fuel e.dest args state) :=
      Extends.bind (Extends.refl _) fun _ => hostBlocks_mono host more c f fuel _ _ _
    cases b.exit with
    | ret r => exact Extends.refl _
    | jump e => exact go e state
    | branch r yes no => exact Extends.bind (Extends.refl _) fun e => go e state
    | invoke storage normal failed =>
      refine Extends.bind (Extends.refl _) fun _ => ?_
      rw [Option.map_eq_bind, Option.map_eq_bind]
      exact Extends.bind (go _ _) fun _ => Extends.refl _
    | fail => exact Extends.refl _

theorem runBlocks_mono {call call' : Nat → List Value → Option Value}
    (more : ∀ i args, Extends (call i args) (call' i args)) (c : Code) (f : Func) (fuel i : Nat) (args : List Value) :
    Extends (runBlocks call c f fuel i args) (runBlocks call' c f fuel i args) := by
  rw [runBlocks_accept, runBlocks_accept]
  exact Extends.bind (hostBlocks_mono accept more c f fuel i args ()) fun _ => Extends.refl _

/-- A value of the model stays at every larger call depth. -/
theorem invoke_stable (c : Code) : ∀ (depth i : Nat) (args : List Value),
    Extends (invoke c depth i args) (invoke c (depth + 1) i args)
  | 0, _, _ => Extends.none _
  | depth + 1, _, _ => Extends.bind (Extends.refl _) fun f => runBlocks_mono (invoke_stable c depth) c f _ _ _

end Depth

end VastitasOracle.FlowRefinement
