import VastitasKernel.NamespaceChecker
import VastitasKernel.IndexedSource
import Init.Data.Nat.ToString
import Std.Data.HashMap.Lemmas
import Std.Data.TreeSet.Lemmas

/-! Facts about the actual first-match table builders, the resolver and the
reference audit (`ReferencesValid`) that the public routes share, through
`Authority.assemble` and the indexed source checker: list precedence of the
lookups, independently resolved references, exact-module method and
membership authority and import aliasing. Filesystem authenticity and
source-to-IR preservation are outside this theorem boundary. -/
namespace VastitasOracle.Namespaces
open VastitasKernel VastitasKernel.Namespace

attribute [local instance] lexOrd

/-- The actual first-match table builder retains list precedence, including
duplicate keys in invalid input. Values are reconstructed from original records. -/
theorem first_index_matches_list {α κ β : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (items : List α) (key : α → κ) (value : α → β) (query : κ) :
    (firstIndex items key value)[query]? = (items.find? (fun item => key item == query)).map value := by
  induction items with
  | nil => simp [firstIndex]
  | cons head tail ih =>
    change ((firstIndex tail key value).insert (key head) (value head))[query]? = _
    rw [Std.HashMap.getElem?_insert, ih]
    cases h : key head == query <;> simp [h]

theorem indexed_package_lookup (program : Namespace.Program) (source : String) :
    program.indexed.byPackage[source]? =
      (program.packages.find? (·.id.source == source)).map Package.lookup :=
  first_index_matches_list _ _ _ _

theorem indexed_package_matches_list (program : Namespace.Program) (source : String) :
    packageAt program.indexed source = program.packages.find? (·.id.source == source) := by
  simp [packageAt, indexed_package_lookup, Option.map_map, Function.comp_def, Package.lookup]

theorem indexed_module_lookup (program : Namespace.Program) (scope : Scope) :
    moduleLookupAt program.indexed scope = (do
      let pkg ← program.packages.find? (fun (item : Namespace.Package) => item.id.source == scope.package.source)
      if pkg.id != scope.package then none else pkg.modules.find? (fun (item : Namespace.Module) => item.path == scope.path)).map Module.lookup := by
  simp only [moduleLookupAt, indexed_package_lookup]
  cases found : program.packages.find? (fun (item : Namespace.Package) => item.id.source == scope.package.source) with
  | none => simp
  | some pkg =>
    simp [Package.lookup, first_index_matches_list]
    split <;> rfl

theorem indexed_module_matches_list (program : Namespace.Program) (scope : Scope) :
    moduleAt program.indexed scope = (do
      let pkg ← program.packages.find? (fun (item : Namespace.Package) => item.id.source == scope.package.source)
      if pkg.id != scope.package then none else pkg.modules.find? (fun (item : Namespace.Module) => item.path == scope.path)) := by
  simp [moduleAt, indexed_module_lookup, Option.map_map, Function.comp_def, Module.lookup]

theorem indexed_module_certificate (program : Namespace.Program) (scope : Scope) :
    moduleLookupAt program.indexed scope = (moduleAt program.indexed scope).map Module.lookup := by
  rw [indexed_module_matches_list, indexed_module_lookup]

theorem indexed_import_lookup (m : Namespace.Module) (name : String) :
    m.lookup.imports[name]? = m.imports.find? (·.alias == name) := by
  simpa [Module.lookup] using first_index_matches_list m.imports (·.alias) id name

theorem indexed_dependency_lookup (p : Namespace.Package) (name : String) :
    p.lookup.dependencies[name]? = p.dependencies.find? (·.alias == name) := by
  simpa [Package.lookup] using first_index_matches_list p.dependencies (·.alias) (fun dependency => dependency) name

/-- The indexed declaration path builds the same package/module/import tables;
its additional declaration targets do not supply namespace lookup authority. -/
theorem rich_package_index (program : VastitasKernel.Indexed.Source.Program) :
    program.indexed.byPackage = program.toNamespace.indexed.byPackage := rfl

theorem rich_module_lookup (program : VastitasKernel.Indexed.Source.Program) (scope : Scope) :
    moduleLookupAt program.indexed scope = moduleLookupAt program.toNamespace.indexed scope := rfl

theorem active_import_key_injective (left right : Scope × String) :
    importKey left = importKey right ↔ left = right := by
  rcases left with ⟨⟨⟨ls, ln, lv⟩, lp⟩, la⟩
  rcases right with ⟨⟨⟨rs, rn, rv⟩, rp⟩, ra⟩
  simp only [importKey, Prod.mk.injEq, Scope.mk.injEq, PackageId.mk.injEq, and_assoc]

/-- The persistent tree has exactly list membership's cycle test, with no
string encoding or hash identity standing in for the complete package scope. -/
theorem active_import_membership (entries : List (Scope × String)) (entry : Scope × String) :
    Std.TreeSet.contains
      (entries.foldr (fun item (seen : Std.TreeSet ImportKey) => seen.insert (importKey item)) {}) (importKey entry) =
      entries.contains entry := by
  induction entries with
  | nil => simp
  | cons head tail ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [List.foldr, Std.TreeSet.contains_insert, ih, List.contains_cons, Bool.or_eq_true,
      beq_iff_eq, Std.compare_eq_eq_iff_eq, active_import_key_injective]
    rw [eq_comm (a := head) (b := entry)]

/-- The executable owner and module indexes agree with the original declaration
list, even before duplicate-owner validation. Hashing cannot merge identities. -/
theorem owner_index_matches_list (xs : List Namespace.Target) (key : Owner) :
    (ownerIndex xs)[key]? = xs.find? (fun t => t.owner == key) := by
  induction xs with
  | nil => simp [ownerIndex]
  | cons head tail ih =>
    change ((ownerIndex tail).insert head.owner head)[key]? = _
    rw [Std.HashMap.getElem?_insert, ih]
    cases h : head.owner == key <;> simp [h]

theorem scope_index_matches_list (xs : List Namespace.Target) (key : Scope) :
    (scopeIndex xs)[key]?.getD [] = xs.filter (·.owner.scope == key) := by
  induction xs with
  | nil => simp [scopeIndex]
  | cons head tail ih =>
    change ((scopeIndex tail).insert head.owner.scope
      (head :: (scopeIndex tail)[head.owner.scope]?.getD []))[key]?.getD [] = _
    rw [Std.HashMap.getElem?_insert]
    by_cases h : head.owner.scope = key
    · subst key
      simp [ih]
    · simp [ih, beq_eq_false_iff_ne.mpr h]

theorem indexed_owner_lookup (program : Namespace.Program) (key : Owner) :
    program.indexed.byOwner[key]? = program.declarations.find? (fun t => t.owner == key) :=
  owner_index_matches_list _ _

theorem indexed_scope_lookup (program : Namespace.Program) (scope : Scope) :
    program.indexed.byScope[scope]?.getD [] = program.declarations.filter (·.owner.scope == scope) :=
  scope_index_matches_list _ _

/-- The recorded path is re-resolved through the real visibility/import checker;
there is no assumed frontend owner or selected-target premise. -/
theorem reference_resolves (program : Namespace.Program) (lowered : Namespace.Lowered)
    (valid : ReferencesValid program.indexed lowered) (reference : Reference)
    (member : reference ∈ lowered.references) :
    resolve program.indexed reference.scope reference.path reference.span = .ok reference.target := by
  have found := (valid reference member).1
  cases h : resolve program.indexed reference.scope reference.path reference.span with
  | error _ => simp [h, Except.toOption] at found
  | ok target =>
    simp [h, Except.toOption] at found
    subst target
    rfl

/-- Applies to concrete methods and bodyless abstract contracts: both record
a generic-edit reference in the actual lowering ledger. -/
theorem method_owner (program : Namespace.Program) (lowered : Namespace.Lowered)
    (valid : ReferencesValid program.indexed lowered) (reference : Reference)
    (member : reference ∈ lowered.references) (method : reference.method = true) :
    reference.target.kind = .generic ∧ reference.target.owner.scope = reference.scope :=
  (valid reference member).2.1 method

theorem membership_owner (program : Namespace.Program) (lowered : Namespace.Lowered)
    (valid : ReferencesValid program.indexed lowered) (reference : Reference)
    (member : reference ∈ lowered.references) (membership : reference.membership = true) :
    reference.target.kind = .abstractType ∧ reference.target.owner.scope = reference.scope :=
  (valid reference member).2.2 membership

/-- Following an import returns the original target, not an identity constructed
from the alias spelling. Both private-use and public re-export use this code. -/
theorem alias_preserves_target (fuel : Nat) (program : Namespace.Program)
    (requester scope : Scope) (name : String) (active : Std.TreeSet ImportKey) (span : Span)
    (m : Namespace.Module) (entry : Import) (target : Namespace.Target) (budget remaining : Nat)
    (noDeclaration : program.declarations.find? (fun t => t.owner == ⟨scope, name⟩) = none)
    (moduleFound : moduleAt program.indexed scope = some m)
    (importFound : m.imports.find? (·.alias == name) = some entry)
    (accessible : visible requester ⟨⟨scope, name⟩, .module, entry.isPublic⟩ = true)
    (acyclic : active.contains (importKey (scope, name)) = false)
    (resolved : (resolveAt fuel program.indexed scope entry.path (active.insert (importKey (scope, name))) entry.span).run budget = .ok (target, remaining))
    (exportable : (entry.isPublic && !target.isPublic) = false) :
    (memberAt (fuel + 1) program.indexed requester scope name active span).run (budget + 1) = .ok (target, remaining) := by
  simp only [StateT.run] at resolved
  have inactive : importKey (scope, name) ∉ active := by
    intro member
    have present := Std.TreeSet.mem_iff_contains.mp member
    rw [acyclic] at present
    contradiction
  have permitted : ¬ (entry.isPublic = true ∧ target.isPublic = false) := by
    intro ⟨publicEntry, privateTarget⟩
    simp [publicEntry, privateTarget] at exportable
  simp [memberAt, indexed_owner_lookup, indexed_module_certificate, charge, noDeclaration, moduleFound,
    indexed_import_lookup, importFound, accessible, inactive,
    resolved, permitted, bind, Except.bind, pure, Except.pure, StateT.run, StateT.bind, StateT.pure]


section
open Checker.Internal

private def identifierTail (s : String) : Bool :=
  s.toList.all fun c => (c.isAlphanum && c.toNat < 128) || c == '_'

private theorem tail_append (x y : String) :
    identifierTail (x ++ y) = (identifierTail x && identifierTail y) := by
  simp [identifierTail]

private theorem validName_append {x y : String} (first : validName x = true)
    (rest : identifierTail y = true) : validName (x ++ y) = true := by
  unfold validName at first ⊢
  rw [String.toList_append]
  cases h : x.toList with
  | nil => simp [h] at first
  | cons head tail =>
    simp only [h] at first
    simpa [List.all_append, identifierTail, ← Bool.and_assoc, first] using And.intro first rest

private theorem decimal_tail (n : Nat) : identifierTail (toString n) = true := by
  unfold identifierTail
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, List.all_eq_true]
  intro c member
  have digit := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) member
  have ascii : c.toNat < 128 := Nat.lt_of_le_of_lt (Char.isDigit_iff_toNat.mp digit).2 (by decide)
  simp [Char.isAlphanum, digit, ascii]

private theorem intercalate_tail (xs : List String) {sep : String} (separator : identifierTail sep = true)
    (parts : ∀ s ∈ xs, identifierTail s = true) : identifierTail (sep.intercalate xs) = true := by
  induction xs with
  | nil => change identifierTail "" = true; decide
  | cons x xs ih =>
    cases h : xs with
    | nil => simpa [h] using parts x (by simp)
    | cons y ys =>
      rw [String.intercalate_cons_of_ne_nil (by simp), ← h, tail_append, tail_append,
        separator, parts x (by simp), ih (fun s member => parts s (by simp [member]))]
      rfl

private theorem encoded_tail (s : String) : identifierTail (encode s) = true := by
  change identifierTail (toString s.length ++ "_" ++ String.intercalate "_" _ ++ "_") = true
  have sep : identifierTail "_" = true := by decide
  simp only [tail_append, sep, decimal_tail, Bool.true_and, Bool.and_true]
  apply intercalate_tail _ sep
  simp only [List.mem_map, forall_exists_index, Function.comp_apply]
  rintro _ c ⟨_, rfl⟩
  exact decimal_tail c.toNat

private def ownerSuffix (o : Owner) :=
  encode o.scope.package.source ++ encode o.scope.package.name ++ encode o.scope.package.version ++
    String.intercalate "" (o.scope.path.map encode) ++ "end_" ++ encode o.name

private theorem owner_prefix (o : Owner) : o.symbol = "ns_f_" ++ ownerSuffix o := by
  simp only [Owner.symbol, ownerSuffix, String.append_assoc]

/-- Every package identity, module path and declaration name yields an ASCII
identifier accepted by the Core name predicate. -/
theorem valid_owner_symbol (o : Owner) : validName o.symbol = true := by
  rw [owner_prefix]
  apply validName_append (by decide)
  have path : identifierTail (String.intercalate "" (o.scope.path.map encode)) = true := by
    apply intercalate_tail _ (by decide)
    simp [encoded_tail]
  simp only [ownerSuffix, tail_append, encoded_tail, path,
    show identifierTail "end_" = true from by decide, Bool.and_true]

private theorem symbol_outside_private_prefix (rest : String) :
    ("ns_f_" ++ rest).startsWith DispatchChecker.privatePrefix = false := by
  rw [String.startsWith_string_eq_false_iff, String.toList_append]
  change ¬ ('_' :: _) <+: 'n' :: _
  simp

private def firstFive (s : String) := s.toList.take 5

private theorem symbol_outside_names {names : List String}
    (prefixAbsent : "ns_f_".toList ∉ names.map firstFive) (rest : String) :
    "ns_f_" ++ rest ∉ names := by
  have leading : firstFive ("ns_f_" ++ rest) = "ns_f_".toList := by
    unfold firstFive
    rw [String.toList_append]
    rfl
  intro member
  exact prefixAbsent (leading ▸ List.mem_map_of_mem (f := firstFive) member)

/-- The ordinary dispatch header check accepts the canonical symbol for every
owner and returns the incoming checker state. -/
theorem check_owner_symbol (o : Owner) (span : Span) (state : CheckerState) :
    (DispatchChecker.checkSourceName o.symbol span).run state = .ok ((), state) := by
  have valid := valid_owner_symbol o
  rw [owner_prefix] at valid ⊢
  have core := symbol_outside_names (names := reserved) (by decide) (ownerSuffix o)
  have dispatch := symbol_outside_names (names := DispatchChecker.sourceReserved) (by decide) (ownerSuffix o)
  simp [DispatchChecker.checkSourceName, checkName, valid, core, dispatch, symbol_outside_private_prefix,
    bind, StateT.bind, pure, StateT.pure, StateT.run, Except.bind, Except.pure]

end

/-- Owner identity contains no source-file placement or import spelling. -/
theorem same_logical_owner_same_symbol (package : PackageId) (path : List String) (name : String)
    (first second : Owner) (h₁ : first = ⟨⟨package, path⟩, name⟩)
    (h₂ : second = ⟨⟨package, path⟩, name⟩) : first.symbol = second.symbol := by
  rw [h₁, h₂]

end VastitasOracle.Namespaces
