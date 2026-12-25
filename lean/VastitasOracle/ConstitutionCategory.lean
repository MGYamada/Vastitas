import VastitasOracle.Constitution
import VastitasOracle.FiniteOpposite

set_option autoImplicit false

/-! # CF_fin (#763)

The proof of `CFFin` from `VastitasOracle.Constitution`.

Each checked view, a direct category or a named opposite, gives a category
whose objects and morphisms are its tags (`viewCategory`). Its laws are the
checked graph laws, and the view's tables name it (`viewNames`): every arrow
has both endpoints among the objects (`view_endpoints`).

A named opposite of an accepted base view selects the opposite of the base
graph (`opposite_view`): the checker validates the base chain within the
resolution limit, so the longer resolution of the opposite reaches it too.
An accepted functor from a named opposite is then a lawful functor out of
the opposite category (`OppositeModel.lawful`): the source composite of an
after/before pair is the base composite in the other order
(`FiniteOpposite.map_reverses`). An emitted binary table over the composite
of a named opposite reads the reversed base row, so its Core function and
its parsed module return the opposite composite (`lookup_sound`).

`S3.distinguishes` names the symmetric group on three points as a category
with one object: a rotation and a reflection whose composite and opposite
composite differ. -/
namespace VastitasOracle.Constitution
open VastitasKernel VastitasKernel.Indexed Indexed.FiniteCategories

/-! ## Opposite views -/

/-- More resolution fuel keeps a successful resolution. -/
theorem describe_succ {read : Read} {k : Nat} {x : DeclId} {d : DeclId × GraphFields DeclId × Bool}
    (h : describe read k x = some d) : describe read (k + 1) x = some d := by
  induction k generalizing x d with
  | zero => simp [describe] at h
  | succ k ih =>
    rw [describe.eq_2] at h ⊢
    cases found : read x with
    | none => simp [found] at h
    | some item =>
      rw [found] at h
      cases item <;> try exact h
      rename_i schema base
      cases step : describe read k base with
      | none => simp [step] at h
      | some e => simpa [ih step, step] using h

/-- A named opposite of an accepted base view selects the opposite base graph. -/
theorem opposite_view {env : Environment} (valid : env.Valid) {category base schema : DeclId}
    {fields : GraphFields DeclId} {g : Graph}
    (named : view env category = some (.finiteOpposite schema base))
    (selected : categoryView (view env) base = some (fields, g)) :
    ∃ fields', categoryView (view env) category = some (fields', g.opposite) := by
  have declared := FiniteCategoryExecution.lookup_of_view named
  have ok := valid.declarations _ (FiniteCategoryExecution.lookup_member declared)
  change oppositeValid (view env) schema base = true at ok
  cases step : describe (view env) Limits.namespaceResolution base with
  | none => simp [oppositeValid, step] at ok
  | some data =>
    obtain ⟨chosen, raw, reverse⟩ := data
    obtain ⟨_, rfl⟩ : view env schema = some .categorySchema ∧ chosen = schema := by
      simpa [oppositeValid, step] using ok
    have longer := describe_succ step
    unfold categoryView at selected ⊢
    cases hg : graph (view env) chosen raw with
    | none => simp [longer, hg] at selected
    | some data =>
      simp [longer, hg] at selected
      obtain ⟨_, rfl⟩ := selected
      refine ⟨orientedFields raw (!reverse), ?_⟩
      simp [describe, named, step, guard, hg]
      cases reverse <;> simp [FiniteOpposite.involution]

/-! ## Categories of checked views -/

private theorem endpoint_maps {read : Read} {arr src dst : DeclId} {e : Endpoints}
    (selected : endpoints read arr src dst = some e) :
    FiniteFunctors.mapping read src arr e.objectId = some e.src ∧
      FiniteFunctors.mapping read dst arr e.objectId = some e.dst := by
  unfold endpoints at selected
  cases hs : unary read src arr with
  | none => simp [hs] at selected
  | some pair =>
    obtain ⟨obj, s⟩ := pair
    cases hd : unary read dst arr with
    | none => simp [hs, hd] at selected
    | some pair =>
      obtain ⟨obj', d⟩ := pair
      by_cases equal : obj = obj'
      · subst obj'
        cases ho : tags read obj with
        | none => simp [hs, hd, ho, guard] at selected
        | some os =>
          cases ha : tags read arr with
          | none => simp [hs, hd, ha, guard] at selected
          | some as_ =>
            simp [hs, hd, ho, ha, guard] at selected
            subst e
            simp [FiniteFunctors.mapping, hs, hd, guard]
      · simp [hs, hd, equal, guard, failure] at selected

private theorem graph_endpoints {read : Read} {schema : DeclId} {fields : GraphFields DeclId} {g : Graph}
    (selected : graph read schema fields = some g) :
    FiniteFunctors.mapping read fields.src fields.arrows fields.objects = some g.src ∧
      FiniteFunctors.mapping read fields.dst fields.arrows fields.objects = some g.dst := by
  unfold graph at selected
  cases hs : read schema with
  | none => simp [hs] at selected
  | some k =>
    cases k <;> simp [hs] at selected
    cases he : endpoints read fields.arrows fields.src fields.dst with
    | none => simp [he] at selected
    | some e =>
      simp only [he, Option.bind_some] at selected
      by_cases obj : e.objectId = fields.objects
      · simp [obj, guard] at selected
        cases hu : unary read fields.ids fields.objects with
        | none => simp [hu] at selected
        | some pair =>
          obtain ⟨arr, ids⟩ := pair
          simp [hu] at selected
          by_cases ha : arr = fields.arrows
          · subst arr
            simp at selected
            cases hc : read fields.comp with
            | none => simp [hc] at selected
            | some d =>
              cases d <;> simp [hc] at selected
              split at selected <;> try contradiction
              simp at selected
              cases selected
              rw [← obj]
              exact endpoint_maps he
          · simp [ha, failure, Alternative.failure] at selected
      · simp [obj, guard, failure, Alternative.failure] at selected

/-- Both endpoints of every arrow of a checked view are objects. -/
theorem view_endpoints {env : Environment} {owner : DeclId} (m : FiniteHom.View env owner) {t : String}
    (member : t ∈ m.data.arrows) :
    (∃ x ∈ m.data.objects, m.data.src[[t]]? = some x) ∧ (∃ y ∈ m.data.objects, m.data.dst[[t]]? = some y) := by
  obtain ⟨_, schema, raw, data, reverse, _, hg, _, same⟩ := FiniteCategoryView.origin m.selectedView
  have tables := FiniteMapTotal.graph_tables hg
  have maps := graph_endpoints hg
  rw [same] at member ⊢
  cases reverse
  · simp only [Bool.false_eq_true, ite_false] at member ⊢
    exact ⟨FiniteMapTotal.mapping_total m.accepted maps.1 tables.2.1 tables.1 member,
      FiniteMapTotal.mapping_total m.accepted maps.2 tables.2.1 tables.1 member⟩
  · simp only [ite_true] at member ⊢
    exact ⟨FiniteMapTotal.mapping_total m.accepted maps.2 tables.2.1 tables.1 member,
      FiniteMapTotal.mapping_total m.accepted maps.1 tables.2.1 tables.1 member⟩

section View
variable {p : Source.Program} (checked : Source.CheckedDeclarations p) {owner : DeclId}

/-- The category whose objects and morphisms are the tags of a checked view. -/
def viewCategory (m : FiniteHom.View checked.resolved.declarations.indexed owner) : Category where
  Obj := FiniteCategoryExecution.Object m
  Hom x y := FiniteHom.Hom m x.val y.val
  id x := FiniteCategoryExecution.identity checked x
  comp g f := FiniteCategoryExecution.compose checked g f

/-- The checked graph laws are the category laws. -/
theorem viewCategory_lawful (m : FiniteHom.View checked.resolved.declarations.indexed owner) :
    (viewCategory checked m).Lawful where
  id_comp f := (FiniteCategoryExecution.compose_units checked f).1
  comp_id f := (FiniteCategoryExecution.compose_units checked f).2
  assoc h g f := (FiniteCategoryExecution.compose_assoc checked h g f).symm

private theorem hom_ext {env : Environment} {m : FiniteHom.View env owner} {x y : String}
    {f g : FiniteHom.Hom m x y} (same : f.tag = g.tag) : f = g := by
  cases f; cases g; cases same; rfl

/-- A checked view names its category. -/
def viewNames (m : FiniteHom.View checked.resolved.declarations.indexed owner) :
    Names m.data (viewCategory checked m) where
  object x := x.val
  arrow f := f.tag
  object_injective _ _ same := Subtype.ext same
  arrow_injective {x y x' y'} f f' same := by
    have hx : x = x' := Subtype.ext (Option.some.inj (f.src.symm.trans (same ▸ f'.src)))
    have hy : y = y' := Subtype.ext (Option.some.inj (f.dst.symm.trans (same ▸ f'.dst)))
    subst hx hy
    exact ⟨rfl, rfl, heq_of_eq (hom_ext same)⟩
  objects name := ⟨fun member => ⟨⟨name, member⟩, rfl⟩, fun ⟨x, same⟩ => same ▸ x.property⟩
  arrows name := by
    constructor
    · intro member
      obtain ⟨⟨x, hx, src⟩, ⟨y, hy, dst⟩⟩ := view_endpoints m member
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨name, member, src, dst⟩, rfl⟩
    · rintro ⟨_, _, f, rfl⟩
      exact f.member
  source f := f.src
  target f := f.dst
  identity x := FiniteCategoryExecution.identity_row checked x
  composite h f := FiniteCategoryExecution.compose_uses_selected_row checked h f

end View

/-! ## Functors out of named opposites -/

private theorem model_parts {read : Read} {schema : DeclId} {maps : FunctorFields DeclId}
    {m : FiniteFunctors.Model} (selected : FiniteFunctors.model read schema maps = some m) :
    ∃ c d, categoryView read maps.source = some (c, m.source) ∧ categoryView read maps.target = some (d, m.target) ∧
      FiniteFunctors.mapping read maps.objects c.objects d.objects = some m.objects ∧
      FiniteFunctors.mapping read maps.arrows c.arrows d.arrows = some m.arrows := by
  unfold FiniteFunctors.model at selected
  cases shape : read schema <;> simp [shape] at selected
  split at selected <;> try contradiction
  simp [Option.bind_eq_some_iff] at selected
  obtain ⟨c, src, hs, d, tgt, ht, objs, ho, arrs, ha, rfl⟩ := selected
  exact ⟨c, d, hs, ht, ho, ha⟩

private def choose {tags : List String} {answer : Option String} (total : ∃ y ∈ tags, answer = some y) :
    { y : String // y ∈ tags ∧ answer = some y } :=
  let y := answer.get (by obtain ⟨_, _, h⟩ := total; simp [h])
  have row : answer = some y := (Option.some_get _).symm
  ⟨y, by obtain ⟨z, hz, h⟩ := total; rw [row] at h; exact Option.some.inj h ▸ hz, row⟩

/-- A checked functor model out of the opposite of the checked view `base`
into the checked view `target`, with total object and arrow maps. -/
structure OppositeModel {p : Source.Program} (checked : Source.CheckedDeclarations p) {b t : DeclId}
    (base : FiniteHom.View checked.resolved.declarations.indexed b)
    (target : FiniteHom.View checked.resolved.declarations.indexed t) where
  model : FiniteFunctors.Model
  law : FiniteFunctors.Preserves model
  source : model.source = base.data.opposite
  range : model.target = target.data
  objects : ∀ x ∈ base.data.objects, ∃ y ∈ target.data.objects, model.objects[[x]]? = some y
  arrows : ∀ f ∈ base.data.arrows, ∃ y ∈ target.data.arrows, model.arrows[[f]]? = some y

namespace OppositeModel
variable {p : Source.Program} {checked : Source.CheckedDeclarations p} {b t : DeclId}
  {base : FiniteHom.View checked.resolved.declarations.indexed b}
  {target : FiniteHom.View checked.resolved.declarations.indexed t} (M : OppositeModel checked base target)

/-- The image of a base object. -/
def obj (x : FiniteCategoryExecution.Object base) : FiniteCategoryExecution.Object target :=
  ⟨(choose (M.objects x.val x.property)).val, (choose (M.objects x.val x.property)).property.1⟩

theorem obj_row (x : FiniteCategoryExecution.Object base) : M.model.objects[[x.val]]? = some (M.obj x).val :=
  (choose (M.objects x.val x.property)).property.2

private theorem endpoint_rows {x y : FiniteCategoryExecution.Object base} (f : FiniteHom.Hom base y.val x.val)
    {a : String} (row : M.model.arrows[[f.tag]]? = some a) :
    target.data.src[[a]]? = some (M.obj x).val ∧ target.data.dst[[a]]? = some (M.obj y).val := by
  have member : f.tag ∈ M.model.source.arrows := by rw [M.source]; exact f.member
  obtain ⟨⟨s, ls, rs⟩, ⟨d, ld, rd⟩⟩ := M.law.endpoints f.tag member
  rw [M.source] at ls ld
  rw [M.range] at rs rd
  have ls' : M.model.objects[[x.val]]? = some s := by
    have e : (base.data.dst[[f.tag]]?).bind (FiniteFunctors.image M.model.objects) = some s := ls
    rw [f.dst, Option.bind_some] at e
    exact e
  have ld' : M.model.objects[[y.val]]? = some d := by
    have e : (base.data.src[[f.tag]]?).bind (FiniteFunctors.image M.model.objects) = some d := ld
    rw [f.src, Option.bind_some] at e
    exact e
  have rs' : target.data.src[[a]]? = some s := by
    have e : (M.model.arrows[[f.tag]]?).bind (FiniteFunctors.image target.data.src) = some s := rs
    rw [row, Option.bind_some] at e
    exact e
  have rd' : target.data.dst[[a]]? = some d := by
    have e : (M.model.arrows[[f.tag]]?).bind (FiniteFunctors.image target.data.dst) = some d := rd
    rw [row, Option.bind_some] at e
    exact e
  exact ⟨rs'.trans (ls'.symm.trans (M.obj_row x)), rd'.trans (ld'.symm.trans (M.obj_row y))⟩

/-- The image of a base arrow `y → x`, an arrow `obj x → obj y` of the target. -/
def map {x y : FiniteCategoryExecution.Object base} (f : FiniteHom.Hom base y.val x.val) :
    FiniteHom.Hom target (M.obj x).val (M.obj y).val :=
  let a := choose (M.arrows f.tag f.member)
  ⟨a.val, a.property.1, (M.endpoint_rows f a.property.2).1, (M.endpoint_rows f a.property.2).2⟩

theorem map_row {x y : FiniteCategoryExecution.Object base} (f : FiniteHom.Hom base y.val x.val) :
    M.model.arrows[[f.tag]]? = some (M.map f).tag :=
  (choose (M.arrows f.tag f.member)).property.2

/-- The model as a functor out of the opposite category. -/
def functor : Functor (viewCategory checked base).op (viewCategory checked target) where
  obj := M.obj
  map f := M.map f

private theorem hom_eq {env : Environment} {o : DeclId} {m : FiniteHom.View env o} {x y : String}
    {f g : FiniteHom.Hom m x y} (same : f.tag = g.tag) : f = g := by
  cases f; cases g; cases same; rfl

/-- The functor preserves identities and the opposite composite. -/
theorem lawful : M.functor.Lawful where
  map_id x := by
    apply hom_eq
    have member : x.val ∈ M.model.source.objects := by rw [M.source]; exact x.property
    obtain ⟨tag, left, right⟩ := M.law.identity x.val member
    rw [M.source] at left
    rw [M.range] at right
    have l : M.model.arrows[[(FiniteCategoryExecution.identity checked x).tag]]? = some tag := by
      have e : (base.data.identity[[x.val]]?).bind (FiniteFunctors.image M.model.arrows) = some tag := left
      rw [FiniteCategoryExecution.identity_row checked x, Option.bind_some] at e
      exact e
    have r : target.data.identity[[(M.obj x).val]]? = some tag := by
      have e : (M.model.objects[[x.val]]?).bind (FiniteFunctors.image target.data.identity) = some tag := right
      rw [M.obj_row x, Option.bind_some] at e
      exact e
    exact Option.some.inj (((M.map_row _).symm.trans l).trans
      (r.symm.trans (FiniteCategoryExecution.identity_row checked (M.obj x))))
  map_comp g f := by
    apply hom_eq
    obtain ⟨tag, left, right⟩ := FiniteOpposite.map_reverses M.law M.source f.member g.member
      (FiniteCategoryExecution.composable f g)
    have l : M.model.arrows[[(FiniteCategoryExecution.compose checked f g).tag]]? = some tag := by
      rw [FiniteCategoryExecution.compose_uses_selected_row checked f g, Option.bind_some] at left
      exact left
    have r : target.data.composition[[(M.map g).tag, (M.map f).tag]]? = some tag := by
      have e : ((M.model.arrows[[g.tag]]?).bind fun after => (M.model.arrows[[f.tag]]?).bind fun before =>
          M.model.target.composition[[after, before]]?) = some tag := right
      rw [M.map_row g, M.map_row f, Option.bind_some, Option.bind_some, M.range] at e
      exact e
    exact Option.some.inj (((M.map_row _).symm.trans l).trans
      (r.symm.trans (FiniteCategoryExecution.compose_uses_selected_row checked (M.map g) (M.map f))))

end OppositeModel

/-- Every accepted functor from a named opposite denotes a lawful functor out
of the opposite of the base view's category. -/
theorem opposite_sound {json : Lean.Json} {main : Bool} (req : ResourceSource.Wire.CheckedInput json main) :
    OppositeSound req where
  functor owner schema maps categorySchema base fields g member named selected := by
    let checked := req.checked.pureProgram.authority.headers.declarations
    have valid : (declarations req).Valid := ((Core.Typing.validDeclarations_iff _).mp checked.accepted).indexed
    obtain ⟨m, model, law⟩ := FiniteFunctors.checked_functor checked member
    obtain ⟨c, d, sourceView, targetView, objectMap, arrowMap⟩ := model_parts model
    obtain ⟨_, opposite⟩ := opposite_view valid named selected
    have source : m.source = g.opposite := by
      rw [sourceView] at opposite
      exact (Prod.mk.inj (Option.some.inj opposite)).2
    let B : FiniteHom.View checked.resolved.declarations.indexed base := ⟨valid, fields, g, selected⟩
    let D : FiniteHom.View checked.resolved.declarations.indexed maps.target := ⟨valid, d, m.target, targetView⟩
    have sourceTables := FiniteMapTotal.view_tables sourceView
    have targetTables := FiniteMapTotal.view_tables targetView
    rw [source] at sourceTables
    let M : OppositeModel checked B D := ⟨m, law, source, rfl,
      fun _ hx => FiniteMapTotal.mapping_total valid objectMap sourceTables.1 targetTables.1 hx,
      fun _ hf => FiniteMapTotal.mapping_total valid arrowMap sourceTables.2.1 targetTables.2.1 hf⟩
    exact ⟨m, model, viewCategory checked B, viewCategory checked D, viewNames checked B, viewNames checked D,
      M.functor, viewCategory_lawful checked B, viewCategory_lawful checked D, M.lawful, M.obj_row,
      fun f => M.map_row f⟩

/-- The returned Core module keeps the checked indexed declarations. -/
theorem core_indexed {json : Lean.Json} {main : Bool} (req : ResourceSource.Wire.CheckedInput json main) :
    (MidIR.PackageLink.core req).declarations.indexed = declarations req := by
  have env : req.checked.pureProgram.executable.core.module.declarations =
      VastitasKernel.Indexed.FunctionSource.Compiler.withProjections
        req.checked.pureProgram.authority.headers.declarations.resolved.declarations
        req.checked.pureProgram.compiler.projections := by
    rw [req.checked.pureProgram.executable.coreInput,
      IndexedFunctions.pass_env req.checked.pureProgram.executable.reconstructed]
    exact IndexedFunctions.prepared_env req.checked.pureProgram.prepareFrom
  show req.checked.pureProgram.compiled.core.module.declarations.indexed = _
  rw [(IndexedReverseCore.compiled_shape req.checked.pureProgram.compiled).1, env]
  rfl

/-- Every library function over the composite of a named opposite returns the
opposite composite, in its Core function and in its parsed module. -/
theorem lookup_sound {json : Lean.Json} {req : ResourceSource.Wire.CheckedInput json false}
    {header : LLVM.TargetHeader} (a : LLVM.ExactFlow.Library req header) : LookupSound a := by
  intro i id fn site atId found params body category schema base fields g named_ named selected
  let checked := req.checked.pureProgram.authority.headers.declarations
  have valid : (declarations req).Valid := ((Core.Typing.validDeclarations_iff _).mp checked.accepted).indexed
  let B : FiniteHom.View checked.resolved.declarations.indexed base := ⟨valid, fields, g, selected⟩
  refine ⟨viewCategory checked B, viewNames checked B, ?_⟩
  intro _ _ row col x y z h f hrow hcol
  have env : a.linked.exe.env = declarations req := a.linked.executedEnvironment.trans (core_indexed req)
  -- A library has no entry, so its lowering keeps no binding of one.
  have plain : LLVM.ExactFlow.observedEntry req ≠ some id := by
    have closed : a.linked.opt.entry = none := by
      have entry : a.linked.exe.entry = a.linked.opt.entry := by
        have executed := a.linked.executed
        simp only [MidIR.Module.execute, bind, Option.bind_eq_some_iff] at executed
        obtain ⟨_, _, _, _, out⟩ := executed
        rw [← Option.some.inj out]
      rw [← entry, ← (FlowRefinement.translate_frame a.lowered).2.1]
      exact a.closed
    have none : (MidIR.PackageLink.core req).main = none := by
      have := a.linked.entered.1
      simpa [closed] using this
    unfold LLVM.ExactFlow.observedEntry
    split <;> simp [none]
  obtain ⟨plan, tag, n, hit, position, core, word⟩ := BinaryTable.correspondence a.toArtifact site atId found plain
    params body row col _ _ (env ▸ hrow) (env ▸ hcol)
  obtain ⟨fields', opposite⟩ := opposite_view valid named selected
  have chosen : FiniteSort.selected a.linked.exe.env category = some (fields', g.opposite) := by
    rw [env, FiniteCategoryView.selected_eq_view]
    exact opposite
  have general : ∀ (s : BinaryTable.Site) (plan : FiniteLookup.Plan a.linked.exe.env s.lookup),
      s.category = some category → plan.atKey [h.tag, f.tag] = some tag →
      g.opposite.composition[[h.tag, f.tag]]? = some tag := by
    intro s plan hs found
    cases s
    simp only at hs
    subst hs
    exact FiniteCategoryExecution.plan_atKey_selected chosen plan found
  have reversed := general site plan named_ hit
  rw [FiniteOpposite.reversed_row] at reversed
  have same : tag = (FiniteCategoryExecution.compose checked f h).tag :=
    Option.some.inj (reversed.symm.trans (FiniteCategoryExecution.compose_uses_selected_row checked f h))
  subst same
  exact ⟨core, n, env ▸ position, word⟩

/-! ## S3 -/

namespace S3

/-- The six permutations of three points, as lists of images. -/
def perms : List (List Nat) := [[0,1,2], [1,2,0], [2,0,1], [0,2,1], [2,1,0], [1,0,2]]

/-- The composite `h ∘ f` applies `f` first. -/
def mul (h f : Fin 6) : Fin 6 :=
  let composite := perms[f.val]!.map fun i => perms[h.val]![i]!
  ⟨perms.idxOf composite % 6, Nat.mod_lt _ (by decide)⟩

/-- The identity permutation is a unit. -/
theorem mul_one (f : Fin 6) : mul f 0 = f := by revert f; decide
theorem one_mul (f : Fin 6) : mul 0 f = f := by revert f; decide
theorem mul_assoc (h g f : Fin 6) : mul h (mul g f) = mul (mul h g) f := by revert h g f; decide

/-- S3 as a category with one object. -/
def category : Category where
  Obj := Unit
  Hom _ _ := Fin 6
  id _ := 0
  comp h f := mul h f

theorem lawful : category.Lawful where
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc h g f := mul_assoc h g f

/-- The table name of each permutation. -/
def name (f : Fin 6) : String := ["e", "r", "rr", "s", "rrs", "rs"][f.val]!

theorem name_injective (f g : Fin 6) (h : name f = name g) : f = g := by
  revert f g; decide

def names : List String := (List.finRange 6).map name

def pairs : List (Fin 6 × Fin 6) := (List.finRange 6).flatMap fun h => (List.finRange 6).map fun f => (h, f)

def rows : List (List String × String) := pairs.map fun (h, f) => ([name h, name f], name (mul h f))

def ends : List (List String × String) := names.map fun n => ([n], "x")

/-- The finite graph of S3: one object, six arrows and the 36 composites. -/
def graph : Graph where
  objectId := default
  objects := ["x"]
  arrows := names
  src := Std.HashMap.ofList ends
  dst := Std.HashMap.ofList ends
  identity := Std.HashMap.ofList [(["x"], name 0)]
  composition := .forward (Std.HashMap.ofList rows)

theorem ends_distinct : ends.Pairwise (fun a b => (a.1 == b.1) = false) := by decide

theorem rows_distinct : rows.Pairwise (fun a b => (a.1 == b.1) = false) := by decide

theorem ends_row (f : Fin 6) : (Std.HashMap.ofList ends)[[name f]]? = some "x" :=
  Std.HashMap.getElem?_ofList_of_mem BEq.rfl ends_distinct
    (List.mem_map.mpr ⟨name f, List.mem_map.mpr ⟨f, List.mem_finRange f, rfl⟩, rfl⟩)

theorem composite_row (h f : Fin 6) :
    graph.composition[[name h, name f]]? = some (name (mul h f)) :=
  Std.HashMap.getElem?_ofList_of_mem BEq.rfl rows_distinct
    (List.mem_map.mpr ⟨(h, f), by simp [pairs, List.mem_flatMap, List.mem_finRange], rfl⟩)

/-- The graph names S3. -/
def names_graph : Names graph category where
  object _ := "x"
  arrow f := name f
  object_injective _ _ _ := rfl
  arrow_injective f f' same := ⟨rfl, rfl, heq_of_eq (name_injective f f' same)⟩
  objects n := by simp only [graph, List.mem_singleton]; exact ⟨fun e => ⟨(), e.symm⟩, fun ⟨_, e⟩ => e.symm⟩
  arrows n := by
    simp only [graph, names, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨f, e⟩ => ⟨(), (), f, e⟩, fun ⟨_, _, f, e⟩ => ⟨f, e⟩⟩
  source f := ends_row f
  target f := ends_row f
  identity _ := Std.HashMap.getElem?_ofList_of_mem BEq.rfl (by decide) (List.mem_singleton.mpr rfl)
  composite h f := composite_row h f

/-- In S3 the rotation and the reflection do not commute, and the opposite
graph's table returns the opposite composite. -/
theorem distinguishes : ∃ (g : Graph) (B : Category) (nb : Names g B), B.Lawful ∧
    ∃ (x : B.Obj) (h f : B.Hom x x), nb.arrow (B.comp h f) ≠ nb.arrow (B.op.comp h f) ∧
      g.opposite.composition[[nb.arrow h, nb.arrow f]]? = some (nb.arrow (B.op.comp h f)) :=
  ⟨graph, category, names_graph, lawful, (), (1 : Fin 6), (3 : Fin 6), by decide,
    (FiniteOpposite.reversed_row graph _ _).trans (composite_row 3 1)⟩

end S3
/-- **CF_fin** holds. -/
theorem cf_fin : CFFin :=
  ⟨fun _ _ req _ => opposite_sound req, fun _ _ _ a _ => lookup_sound a, S3.distinguishes⟩

end VastitasOracle.Constitution
