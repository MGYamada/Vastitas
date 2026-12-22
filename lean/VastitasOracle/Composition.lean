import VastitasOracle.StageValidation

set_option autoImplicit false

/-! Module composition of function-local stage proofs (#752).

A function validator compares one function of the before module with one
function of the after module. Its soundness is relative to the callees: when
each answer of the after callees is an answer of the before callees, each
answer of the after function is an answer of the before function. Such a
proof says nothing about the module by itself. The link check adds what the
module needs: the same environment and entry, and at each index the same
selected identity and ABI. With the link check, induction on call depth lifts
the function proofs to every target, depth and argument list of the module. -/
namespace VastitasOracle.Composition
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.StageValidation (Extends Observer Refines ResolverExtends mid midCall)

/-- A callee contract: each answer of the after resolver is an answer of the
before resolver for the same target or primitive and the same arguments. -/
abbrev Contract (before after : MidIR.Resolver) : Prop := ResolverExtends after before

/-- A function validator with untrusted witnesses, sound for every witness
relative to callee contracts. -/
structure FunctionValidator (p q : Phase) (W : Type) where
  check : Environment → MidIR.Function p → Environment → MidIR.Function q → W → Bool
  sound : ∀ {envx : Environment} {f : MidIR.Function p} {envy : Environment} {g : MidIR.Function q} {w : W},
    check envx f envy g w = true → ∀ {r s : MidIR.Resolver}, Contract r s →
    ∀ args, Extends (MidIR.runWith envy g s args) (MidIR.runWith envx f r args)

/-- The link check: the same environment, primitives and entry, the same number of
functions, and at each index the same selected identity and ABI. A call
target carries the family, symbol, specialization, parameter types and
result type. -/
def linked {p q : Phase} (x : MidIR.Module p) (y : MidIR.Module q) : Bool :=
  decide (y.env = x.env ∧ y.primitives = x.primitives) && y.entry == x.entry && y.functions.size == x.functions.size &&
    (x.functions.toList.zip y.functions.toList).all fun (f, g) => decide (g.target = f.target)

/-- Validate a module: the link check, and each function against the function
at its index with its own witness. -/
def validate {p q : Phase} {W : Type} (v : FunctionValidator p q W) (x : MidIR.Module p)
    (y : MidIR.Module q) (w : List W) : Bool :=
  linked x y && w.length == x.functions.size &&
    (x.functions.toList.zip (y.functions.toList.zip w)).all fun (f, g, c) => v.check x.env f y.env g c

private theorem pair_at {α β : Type} {P : α × β → Bool} {xs : List α} {ys : List β}
    (h : (xs.zip ys).all P = true) {i : Nat} {a : α} {b : β} (ha : xs[i]? = some a)
    (hb : ys[i]? = some b) : P (a, b) = true :=
  List.all_eq_true.mp h _ (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨ha, hb⟩⟩)

private theorem triple_at {α β γ : Type} {P : α × β × γ → Bool} {xs : List α} {ys : List β}
    {ws : List γ} (h : (xs.zip (ys.zip ws)).all P = true) (len : ws.length = xs.length) {i : Nat}
    {a : α} {b : β} (ha : xs[i]? = some a) (hb : ys[i]? = some b) : ∃ c, P (a, b, c) = true := by
  have hi : i < ws.length := len ▸ (List.getElem?_eq_some_iff.mp ha).1
  refine ⟨ws[i], List.all_eq_true.mp h _ (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)⟩
  exact List.getElem?_zip_eq_some.mpr ⟨ha, List.getElem?_zip_eq_some.mpr ⟨hb, List.getElem?_eq_getElem hi⟩⟩

/-- What a passing module validation gives at each index of the after module. -/
theorem at_index {p q : Phase} {W : Type} {v : FunctionValidator p q W} {x : MidIR.Module p}
    {y : MidIR.Module q} {w : List W} (h : validate v x y w = true) {i : Nat} {g : MidIR.Function q}
    (hg : y.functions[i]? = some g) :
    ∃ f, x.functions[i]? = some f ∧ f.target = g.target ∧ ∃ c, v.check x.env f y.env g c = true := by
  simp only [validate, linked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, size⟩, targets⟩, len⟩, checks⟩ := h
  have hi : i < x.functions.size := size ▸ (Array.getElem?_eq_some_iff.mp hg).1
  refine ⟨x.functions[i], Array.getElem?_eq_getElem hi, ?_⟩
  have hx : x.functions.toList[i]? = some x.functions[i] := by
    rw [Array.getElem?_toList]; exact Array.getElem?_eq_getElem hi
  have hy : y.functions.toList[i]? = some g := by rw [Array.getElem?_toList]; exact hg
  exact ⟨(decide_eq_true_eq.mp (pair_at targets hx hy)).symm,
    triple_at checks (len.trans (Array.length_toList).symm) hx hy⟩

/-- The composition theorem: after the link check and every function
validator pass, each answer of the after module is an answer of the before
module, at every call depth, for every target and argument list. -/
theorem compose {p q : Phase} {W : Type} (v : FunctionValidator p q W) {x : MidIR.Module p}
    {y : MidIR.Module q} {w : List W} (h : validate v x y w = true) :
    ∀ depth, Contract (MidIR.resolver x depth) (MidIR.resolver y depth) := by
  have primitives : MidIR.primitiveValue y = MidIR.primitiveValue x := by
    simp only [validate, linked, Bool.and_eq_true, decide_eq_true_eq] at h
    funext declaration args
    simp only [MidIR.primitiveValue, h.1.1.1.1.1.1, h.1.1.1.1.1.2]
  have known (d : Indexed.DeclId) (a : List Value) :
      Extends (MidIR.primitiveValue y d a) (MidIR.primitiveValue x d a) := by
    rw [primitives]; exact Extends.refl _
  intro depth
  induction depth with
  | zero => exact ⟨fun _ _ => Extends.none _, known⟩
  | succ d ih =>
    refine ⟨?_, known⟩
    intro t args val hv
    simp only [MidIR.invoke, bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨g, hg, u, hu, run⟩ := hv
    obtain ⟨f, hf, same, c, hc⟩ := at_index h hg
    refine ⟨f, hf, u, ?_, v.sound hc ih args val run⟩
    simpa [same] using hu

/-- Every observation of an after call is one of the before call. -/
theorem call_refines {p q : Phase} {W : Type} (v : FunctionValidator p q W) {x : MidIR.Module p}
    {y : MidIR.Module q} {w : List W} (h : validate v x y w = true) (t : CallTarget) (args : List Value)
    {o : Value} (ho : (midCall q t args).Behaves y o) : (midCall p t args).Behaves x o :=
  let ⟨b, hb⟩ := ho
  ⟨b, fun n hn => (compose v h n).call t args o (hb n hn)⟩

/-- Every observation of the after entry is one of the before entry. -/
theorem entry_refines {p q : Phase} {W : Type} (v : FunctionValidator p q W) {x : MidIR.Module p}
    {y : MidIR.Module q} {w : List W} (h : validate v x y w = true) {o : Value}
    (ho : (mid q).Behaves y o) : (mid p).Behaves x o := by
  have entry : y.entry = x.entry := by
    simp only [validate, linked, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.2
  obtain ⟨b, hb⟩ := ho
  refine ⟨b, fun n hn => ?_⟩
  have hy := hb n hn
  simp only [mid, PackageLink.entry, bind, Option.bind_eq_some_iff] at hy ⊢
  obtain ⟨id, hid, g, hg, run⟩ := hy
  obtain ⟨f, hf, same, -⟩ := at_index h hg
  exact ⟨id, entry ▸ hid, f, hf, (compose v h n).call _ _ _ (same ▸ run)⟩

/-- Refinement of every call of a module that passes, once the after call
has an observation. -/
theorem refines {p q : Phase} {W : Type} (v : FunctionValidator p q W) {x : MidIR.Module p}
    {y : MidIR.Module q} {w : List W} (h : validate v x y w = true) (t : CallTarget) (args : List Value)
    (some : ∃ o, (midCall q t args).Behaves y o) :
    Refines (midCall p t args).Behaves (midCall q t args).Behaves x y :=
  ⟨some, fun _ ho => call_refines v h t args ho⟩

/-! ## Opt-to-Exec -/

/-- Opt-to-Exec of one function: the same environment, and the execution
function is the phase translation of the optimization function. -/
def optToExec : FunctionValidator .optimization .execution Unit where
  check envx f envy g _ := decide (envy = envx) && decide (f.execute envx = some g)
  sound := by
    intro envx f envy g _ h r s c args
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, ex⟩ := h
    rw [VastitasOracle.MidIR.execute_run_with s envy f g ex args]
    exact StageValidation.runWith_extends envy f c args

private theorem execute_target {env : Environment} {f : MidIR.Function .optimization}
    {g : MidIR.Function .execution} (h : f.execute env = some g) : g.target = f.target := by
  simp only [MidIR.Function.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, blocks, _, _, _, out⟩ := h
  cases Option.some.inj out
  rfl

theorem mapM_at {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ys.length = xs.length ∧ ∀ (i : Nat) (a : α) (b : β), xs[i]? = some a → ys[i]? = some b → f a = some b
  | [], ys, h => by cases Option.some.inj h.symm; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨y, hy, rest, hr, out⟩ := h
    cases Option.some.inj out
    obtain ⟨len, tail⟩ := mapM_at hr
    refine ⟨by simp [len], fun i a b ha hb => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb; subst ha hb; exact hy
    | succ i => exact tail i a b (by simpa using ha) (by simpa using hb)

theorem all_of_at {α β : Type} {P : α × β → Bool} {xs : List α} {ys : List β}
    (h : ∀ (i : Nat) (a : α) (b : β), xs[i]? = some a → ys[i]? = some b → P (a, b) = true) :
    (xs.zip ys).all P = true := by
  refine List.all_eq_true.mpr fun ⟨a, b⟩ mem => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨ha, hb⟩ := List.getElem?_zip_eq_some.mp hi
  exact h i a b ha hb

/-- Every module and its phase translation pass the composed Opt-to-Exec
validation, with one unit witness per function. -/
theorem execute_validated (x : MidIR.Module .optimization) (y : MidIR.Module .execution)
    (h : x.execute = some y) : validate optToExec x y (List.replicate x.functions.size ()) = true := by
  simp only [MidIR.Module.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, fs, mapped, out⟩ := h
  cases Option.some.inj out
  simp only [Array.mapM_eq_mapM_toList, Functor.map, Option.map_eq_some_iff] at mapped
  obtain ⟨gs, mapped, rfl⟩ := mapped
  obtain ⟨len, each⟩ := mapM_at mapped
  have size : gs.toArray.size = x.functions.size := by simp [len]
  simp only [validate, linked, and_self, decide_true, beq_self_eq_true, size, List.length_replicate,
    Bool.true_and, Bool.and_true, Bool.and_eq_true]
  refine ⟨all_of_at fun i f g hf hg => decide_eq_true (execute_target (each i f g hf hg)),
    all_of_at fun i f ⟨g, c⟩ hf hgc => ?_⟩
  obtain ⟨hg, -⟩ := List.getElem?_zip_eq_some.mp hgc
  simp [optToExec, each i f g hf hg]

/-- The linked modules of every accepted protocol-10 request compose. The
execution module passes Opt-to-Exec at every function and keeps the
revision. Each observation of any call of it, at any target and argument
list, is an observation of the same call of the optimization module. -/
theorem linked_validated {json : Lean.Json} {main : Bool}
    {req : VastitasKernel.MidIR.PackageLink.Request json main} (a : VastitasKernel.MidIR.PackageLink.Artifact req) :
    validate optToExec a.opt a.exe (List.replicate a.opt.functions.size ()) = true ∧
    a.exe.revision = a.opt.revision ∧
    ∀ t args o, (midCall .execution t args).Behaves a.exe o → (midCall .optimization t args).Behaves a.opt o := by
  have h := execute_validated a.opt a.exe a.executed
  exact ⟨h, (VastitasKernel.MidIR.execute_identity _ _ a.executed).2,
    fun t args _ ho => call_refines optToExec h t args ho⟩

end VastitasOracle.Composition
