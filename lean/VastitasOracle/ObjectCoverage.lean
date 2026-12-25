import VastitasOracle.BindingCoverage
import VastitasOracle.StaticCallCoverage

set_option autoImplicit false

/-! Objects and packages in MidIR. Each theorem gives the instructions that the
lowering appends and compares their values with the Core evaluator. -/
namespace VastitasOracle.MidIR
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics

/-- The type lowering keeps every implementation domain of an object. The
domain of a value without a named reference is a type of its own. -/
theorem object_type_carried (type : ObjectType) :
    Ty.ofCore (.object type) = some (.object type none) := rfl

/-- The type lowering keeps every package application. -/
theorem package_type_carried (application : Application) :
    Ty.ofCore (.package application) = some (.package application) := rfl

/-- A view returns the object that it reads, whatever types it relates. -/
theorem view_value {p : Phase} (env : Environment) (source type : ObjectType) (before after : Option Indexed.ObjectRef)
    (object : Object) (resolve : Resolver) :
    denote env (.view source before type after : Opcode p) [.object object] resolve = some (.object object) := rfl

/-- A call with object arguments has the value of the call without its
substitution, in Core and in both phases. `static_call_constructor_coverage`
gives the value of that call. -/
theorem object_call_constructor_coverage {p : Phase} (source : Core.Module) (id : Nat) (terms : List Core.Term)
    (pair : Indexed.ObjectRef × Indexed.ObjectRef) (rest : List (Indexed.ObjectRef × Indexed.ObjectRef)) (annotation : Core.Result)
    (values : Values) (fuel : Nat) (env : Environment) (target : CallTarget) (args : List Value) (resolve : Resolver) :
    LowersObjectCall id terms pair rest annotation ∧
    eval source (fuel+1) values (.call id terms (pair :: rest) annotation) =
      eval source (fuel+1) values (.call id terms [] annotation) ∧
    denote env (.callWith target (pair :: rest) : Opcode p) args resolve = denote env (.call target : Opcode p) args resolve :=
  ⟨lowers_object_call id terms pair rest annotation, rfl, rfl⟩

private theorem fields_from_core (source : Core.Module) (fuel : Nat) (values : Values) (fields : List Core.Term) :
    (fields.mapM fun field => do
        let .indexed value ← eval source fuel values field | none
        pure value) =
      (fields.mapM (eval source fuel values)).bind packageFields := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    simp only [List.mapM_cons, ih]
    cases eval source fuel values field with
    | none => rfl
    | some v =>
      cases h : rest.mapM (eval source fuel values) with
      | none => cases v <;> rfl
      | some vs => cases v <;> simp [packageFields] <;> cases packageFields vs <;> rfl

/-- A package has the value of the Core package, for every witness and every
list of field terms. A witness that is no object and a field that is no indexed
value have no value on either side. -/
theorem pack_constructor_coverage {p : Phase} (source : Core.Module) (application : Application)
    (witness : Core.Term) (fields : List Core.Term) (values : Values) (fuel : Nat) (env : Environment)
    (type : ObjectType) (reference : Indexed.ObjectRef) (applications : List Application) (resolve : Resolver) :
    PacksPackage application witness fields ∧
    ((witness :: fields).mapM (eval source fuel values) >>= fun args =>
        denote env (.pack application type reference applications : Opcode p) args resolve) =
      eval source (fuel+1) values (.pack application witness fields) := by
  refine ⟨packs_package application witness fields, ?_⟩
  rw [eval, List.mapM_cons]
  cases eval source fuel values witness with
  | none => rfl
  | some value =>
    cases value with
    | object named =>
      refine Eq.trans ?_ (congrArg (fun read : Option (List IndexedValue) => read.bind fun fields =>
        some (Value.package named fields)) (fields_from_core source fuel values fields)).symm
      cases fields.mapM (eval source fuel values) with
      | none => rfl
      | some args =>
        simp only [bind, pure, Option.bind_some, denote]
        cases packageFields args <;> rfl
    | _ => cases fields.mapM (eval source fuel values) <;> rfl

/-- Both projections of a package read the value that was packed: the witness
and the field at its position. -/
theorem package_projections {p : Phase} (env : Environment) (application : Application) (type : ObjectType)
    (brand index : Nat) (field : Application) (witness : Object) (fields : List IndexedValue) (resolve : Resolver) :
    denote env (.packageWitness application type brand : Opcode p) [.package witness fields] resolve =
      some (.object witness) ∧
    denote env (.packageField application type brand index field : Opcode p)
        [.package witness fields, .object witness] resolve = fields[index]?.map .indexed := ⟨rfl, rfl⟩

private theorem binding_moves (slots : Ref → Option Value) (opened ctx : List (Nat × Ref)) (symbol : Nat) (ref : Ref)
    (fresh : symbol ∉ opened.map Prod.fst) :
    readBinding (opened ++ (symbol, ref) :: ctx) slots = readBinding ((symbol, ref) :: opened ++ ctx) slots := by
  funext other
  have lookup : (opened ++ (symbol, ref) :: ctx).lookup other = ((symbol, ref) :: opened ++ ctx).lookup other := by
    by_cases h : other = symbol
    · subst other
      have absent : opened.lookup symbol = none := by
        rw [List.lookup_eq_none_iff]
        intro entry member
        simp only [bne_iff_ne, ne_eq]
        rintro rfl
        exact fresh (List.mem_map_of_mem member)
      simp [List.lookup_append, absent, List.lookup]
    · simp [List.lookup_append, List.lookup, beq_eq_false_iff_ne.mpr h]
  exact congrArg (·.bind slots) lookup

private theorem fields_bind (slots : Ref → Option Value) (ctx : List (Nat × Ref)) (symbols : List Nat)
    (refs : List Ref) (fields : List IndexedValue) (read : refs.mapM slots = some (fields.map .indexed))
    (length : symbols.length = refs.length) (distinct : symbols.Nodup) :
    bindFields (readBinding ctx slots) symbols fields = some (readBinding (symbols.zip refs ++ ctx) slots) := by
  induction symbols generalizing ctx refs fields with
  | nil =>
    cases refs with
    | nil => cases fields <;> simp_all [bindFields]
    | cons => cases length
  | cons symbol rest ih =>
    cases refs with
    | nil => cases length
    | cons ref refs =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at read
      obtain ⟨value, atRef, values, atRest, same⟩ := read
      cases fields with
      | nil => cases same
      | cons field fields =>
        simp only [pure, Option.some.injEq, List.map_cons, List.cons.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
        rw [bindFields, ← readBinding_cons ctx slots symbol ref _ atRef,
          ih _ refs fields atRest (Nat.succ.inj length) distinct, binding_moves]
        · rfl
        · intro member
          obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
          exact fresh (List.of_mem_zip inside).1

/-- The body of an unpack reads the context that the lowering extends. When the
opened slots hold the witness and the fields of the package's Core value, it
has the value of the Core term. The symbols are distinct, as in every checked
body. -/
theorem unpack_constructor_coverage (source : Core.Module) (fuel witness : Nat) (symbols : List Nat)
    (package body : Core.Term) (ctx : List (Nat × Ref)) (before after : Ref → Option Value) :
    OpensPackage witness symbols package body ∧
    (eval source fuel (readBinding ctx before) package = none →
      eval source (fuel+1) (readBinding ctx before) (.unpack witness symbols package body) = none) ∧
    ∀ object fields ref refs,
      eval source fuel (readBinding ctx before) package = some (.package object fields) →
      after ref = some (.object object) → refs.mapM after = some (fields.map .indexed) →
      symbols.length = refs.length → (witness :: symbols).Nodup → readBinding ctx after = readBinding ctx before →
      eval source (fuel+1) (readBinding ctx before) (.unpack witness symbols package body) =
        eval source fuel (readBinding (((witness, ref) :: symbols.zip refs) ++ ctx) after) body := by
  refine ⟨opens_package witness symbols package body, ?_, ?_⟩
  · intro missing; simp [eval, missing]
  · intro object fields ref refs evaluated atWitness atFields length distinct preserved
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    have opened := fields_bind after ((witness, ref) :: ctx) symbols refs fields atFields length distinct
    rw [readBinding_cons ctx after witness ref _ atWitness, preserved, binding_moves] at opened
    · simp [eval, evaluated, opened]
    · intro member
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
      exact fresh (List.of_mem_zip inside).1

end VastitasOracle.MidIR
