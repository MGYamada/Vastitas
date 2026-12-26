import VastitasOracle.FlowOriginBounds
import VastitasOracle.Namespaces
set_option autoImplicit false
namespace VastitasOracle.FlowOriginBounds
open VastitasKernel LLVM LLVM.ExactFlow ResourceSource Namespace

private theorem each_step {α β ε : Type} {xs : List α} {s t : β}
    {f : α → β → Except ε (ForInStep β)} (h : forIn xs s f = .ok t)
    (noBreak : ∀ x init result, f x init ≠ .ok (.done result)) :
    ∀ x ∈ xs, ∃ init result, f x init = .ok (.yield result) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨u, first, rest⟩ := Support.bind_success h
    cases u with
    | done r => exact (noBreak x s r first).elim
    | yield r =>
      intro y hy
      cases List.mem_cons.mp hy with
      | inl eq => exact eq.symm ▸ (show ∃ init result, f x init = .ok (.yield result) from ⟨s,r,first⟩)
      | inr m => exact ih rest _ m

private theorem source_identifier {name : String} {span : Span}
    (h : sourceName name span = .ok ()) : Checker.Internal.validName name = true := by
  by_cases invalid : Checker.Internal.validName name = true
  · exact invalid
  unfold sourceName at h
  obtain ⟨v,ok,_⟩ := Support.bind_success h
  simp only [DispatchChecker.checkSourceName, Checker.Internal.checkName, invalid] at ok
  contradiction

private theorem error_bind {α β : Type} {e : Diagnostic} {f : α → Result β} :
    ((Except.error e : Result α) >>= f) = Except.error e := rfl

private theorem throw_bind {α β : Type} {e : Diagnostic} {f : α → Result β} :
    ((throw e : Result α) >>= f) = Except.error e := rfl

private theorem after_guard {α : Type} {d : Diagnostic} {c : Prop} [Decidable c] {a : Result α} {v}
    (h : (if c then Except.error d else a) = .ok v) : a = .ok v := by
  split at h <;> first | contradiction | exact h

private theorem checked_function {p : Namespace.Indexed} {pkg : Namespace.Package}
    {m : Namespace.Module} {decl : Namespace.Target} (h : validate p = .ok ())
    (hp : pkg ∈ p.packages) (hm : m ∈ pkg.modules)
    (hd : decl ∈ p.byScope[(⟨pkg.id,m.path⟩ : Scope)]?.getD [])
    (kind : decl.kind = .function ∨ decl.kind = .generic) :
    Checker.Internal.validName decl.owner.name = true := by
  unfold validate at h
  cases v : validateWithWork p with
  | error e => simp [v, Except.map] at h
  | ok work =>
    unfold validateWithWork at v
    simp (config := { zeta := false }) only [problem,error_bind,throw_bind] at v
    simp only at v
    iterate 9 replace v := after_guard v
    obtain ⟨_,_,v⟩ := Support.bind_success v
    obtain ⟨_,packages,_⟩ := Support.bind_success v
    obtain ⟨_,_,package⟩ := each_step packages (by
      intro x init result u
      iterate 3 replace u := after_guard u
      obtain ⟨_,_,u⟩ := Support.bind_success u
      obtain ⟨_,_,u⟩ := Support.bind_success u
      cases u) _ hp
    clear packages
    iterate 3 replace package := after_guard package
    obtain ⟨_,_,pack⟩ := Support.bind_success package
    obtain ⟨_,modules,_⟩ := Support.bind_success pack
    obtain ⟨_,_,modCheck⟩ := each_step modules (by
      intro x init result u
      obtain ⟨_,_,u⟩ := Support.bind_success u
      iterate 2 replace u := after_guard u
      obtain ⟨_,_,u⟩ := Support.bind_success u
      obtain ⟨_,_,u⟩ := Support.bind_success u
      cases u) _ hm
    clear modules
    obtain ⟨_,_,modCheck⟩ := Support.bind_success modCheck
    iterate 2 replace modCheck := after_guard modCheck
    obtain ⟨_,decls,_⟩ := Support.bind_success modCheck
    obtain ⟨_,_,ok⟩ := each_step decls (by
      intro x init result u
      split at u
      · cases u
      split at u
      · cases u
      split at u <;> cases u) _ hd
    split at ok
    · rename_i resource
      rcases kind with hk | hk <;> rw [hk] at resource <;> contradiction
    split at ok
    · rename_i compose
      simp only [Bool.and_eq_true] at compose
      rw [eq_of_beq compose.1.2]
      decide
    cases d : declarationName decl.kind decl.owner.name m.span with
    | error e => rw [d] at ok; cases ok
    | ok u =>
      cases u
      apply source_identifier (span := m.span)
      rcases kind with hk | hk <;> rw [hk] at d <;> exact d

private theorem function_scope {p : Namespace.Program} {d : Namespace.Target}
    (hd : d ∈ p.declarations) (kind : d.kind = .function ∨ d.kind = .generic) :
    ∃ pkg ∈ p.packages, ∃ m ∈ pkg.modules, d.owner.scope = ⟨pkg.id,m.path⟩ := by
  obtain ⟨pkg,hp,h⟩ := List.mem_flatMap.mp hd
  obtain ⟨m,hm,h⟩ := List.mem_flatMap.mp h
  refine ⟨pkg, hp, m, hm, ?_⟩
  simp only [List.mem_append,List.mem_map] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  all_goals try obtain ⟨_,_,rfl⟩ := h
  all_goals try rfl
  split at h
  · contradiction
  · obtain rfl := List.mem_singleton.mp h
    simp at kind

theorem public_name {json main} {req : Wire.CheckedInput json main}
    {owner : Indexed.DeclId} (mem : owner ∈ publicOwners req) :
    Checker.Internal.validName owner.name = true := by
  obtain ⟨d,hd,eq⟩ := List.mem_filterMap.mp mem
  split at eq <;> try contradiction
  rename_i cond
  simp only [Bool.and_eq_true,Bool.or_eq_true] at cond
  have kind : d.kind = .function ∨ d.kind = .generic := by
    have k := cond.1.2
    cases e : d.kind <;> rw [e] at k <;> first | exact .inl rfl | exact .inr rfl | (rcases k with k | k <;> contradiction)
  rw [← Option.some.inj eq]
  let p := req.input.pureProgram.source.headers
  have checked : validate p.indexed = .ok () :=
    req.checked.pureProgram.authority.headers.declarations.namespaceAccepted
  have orig : d ∈ p.toNamespace.declarations := by
    cases List.mem_append.mp hd with
    | inl left => exact left
    | inr right =>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
      simp at kind
  obtain ⟨pkg,hp,m,hm,scope⟩ := function_scope orig kind
  apply checked_function checked hp hm _ kind
  change d ∈ (scopeIndex p.targets)[(⟨pkg.id,m.path⟩ : Scope)]?.getD []
  rw [Namespaces.scope_index_matches_list]
  exact List.mem_filter.mpr ⟨hd,by simp [scope]⟩

/-- The namespace used for the export filter is the one accepted by the
checked source program. Thus each printed public name is an identifier,
without a side condition on the names of private or generated functions. -/
theorem artifact_export_name {json main} {req : Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header)
    (fn : Func) (mem : fn ∈ a.model.functions.toList) (s : String) (name : fn.exported = some s) :
    Checker.Internal.validName s = true := by
  obtain ⟨empty,_⟩ := FlowPublication.exported_owner a fn mem s name
  have mapped := (FlowRefinement.translate_module a.lowered).2.2.2
  obtain ⟨f,_,hf⟩ := Support.mapM_some_mem (Support.array_list_mapM mapped) _ mem
  simp only [translateFn, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at hf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := hf
  change (exportNames req a.exe)[f.coreId]?.join = some s at name
  simp only [exportNames,empty,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    Array.getElem?_map] at name
  cases found : a.exe.functions[f.coreId]? with
  | none => simp [found] at name
  | some g =>
    rw [found] at name
    simp only [Option.map_some,Option.join_some] at name
    split at name <;> try contradiction
    rename_i cond
    simp only [Bool.and_eq_true,Std.HashSet.contains_ofList] at cond
    rw [← Option.some.inj name]
    exact public_name (req := req) (by simpa using cond.2)

theorem artifact_export_safe {json main} {req : Wire.CheckedInput json main}
    {header : TargetHeader} (a : Artifact req header) :
    ∀ fn ∈ a.model.functions.toList, ∀ s, fn.exported = some s → FlowPublication.SafeName s :=
  fun fn mem s eq => FlowPublication.identifier_safe (artifact_export_name a fn mem s eq)

end VastitasOracle.FlowOriginBounds
