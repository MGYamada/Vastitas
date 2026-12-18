import VastitasKernel.FiniteLookup
import VastitasKernel.Namespace
import Std.Data.HashMap.Lemmas
import VastitasKernel.Core
import VastitasKernel.IndexedContractAudit
import VastitasKernel.OrderedDistinct

/-! The declaration-driven Core data model. IndexedTypeAudit independently
checks complete modules and IndexedCodegen lowers them to the minimal runtime.
The public wire reaches this audit through the combined indexed checker;
LegacyIndexed remains an internal adapter for old checked Core.
`IndexedProgramSafety` proves typed total evaluation of the exact accepted Core
under its bounded semantic model. Full source operational correspondence and
native refinement remain unproved. -/
namespace VastitasKernel.Indexed.Core

structure NamedPackage where
  id : DeclId
  cases : List PackageShape
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

structure NamedPrimitive where
  id : DeclId
  binding : PrimitiveBinding
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- All named contracts inhabit one canonical declaration namespace. Package
and primitive IDs cannot collide with markers, classes or indexed families. -/
structure Declarations where
  indexed : Environment
  packages : List NamedPackage
  primitives : List NamedPrimitive
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

def Declarations.ids (env : Declarations) : List DeclId :=
  env.indexed.map Entry.id ++ env.packages.map NamedPackage.id ++ env.primitives.map NamedPrimitive.id

/-- The initial existential family has explicit domain/marker indices and a
finite declared case table. Runtime objects and dimensions are not case keys. -/
def Declarations.package? (env : Declarations) (application : Application) : Option PackageShape := do
  let [.domain domain, .marker marker] := application.indices | none
  let family ← env.packages.find? fun declaration => declaration.id == application.family
  family.cases.find? fun shape => shape.witnessType == ⟨domain, marker⟩

def NamedPackage.Valid (env : Environment) (declaration : NamedPackage) : Prop :=
  declaration.cases ≠ [] ∧ declaration.cases.length ≤ 64 ∧
    (declaration.cases.map PackageShape.witnessType).Nodup ∧
    ∀ shape ∈ declaration.cases, shape.Valid env

instance (env : Environment) (declaration : NamedPackage) : Decidable (declaration.Valid env) := by
  unfold NamedPackage.Valid
  infer_instance

def Declarations.primitive? (env : Declarations) (id : DeclId) : Option PrimitiveBinding :=
  (env.primitives.find? fun declaration => declaration.id == id).map NamedPrimitive.binding

structure Declarations.Valid (env : Declarations) : Prop where
  indexed : env.indexed.Valid
  bounded : env.ids.length ≤ 4096
  unique : env.ids.Nodup
  packages : ∀ declaration ∈ env.packages, declaration.Valid env.indexed
  primitives : ∀ declaration ∈ env.primitives, declaration.binding.Valid env.indexed
  /-- The exact maps used as evidence are still the ones under these IDs. -/
  references : ∀ declaration ∈ env.primitives, ∀ ref ∈ declaration.binding.contract.references,
    env.primitive? ref.id = some (.relativeConstant ref.value.1 ref.value.2)

def validReferences (env : Declarations) : Bool :=
  env.primitives.all fun entry => entry.binding.contract.references.all fun ref =>
    env.primitive? ref.id == some (.relativeConstant ref.value.1 ref.value.2)

/-- Build a first-match index only for programs with evidence references.
The references and the values in the index both come from this Core. -/
def indexedReferences (env : Declarations) : Bool :=
  let refs := env.primitives.flatMap fun entry => entry.binding.contract.references
  if refs.isEmpty then true else
    let index := Namespace.firstIndex env.primitives NamedPrimitive.id NamedPrimitive.binding
    refs.all fun ref => index[ref.id]? == some (.relativeConstant ref.value.1 ref.value.2)

private theorem primitiveIndex_lookup (items : List NamedPrimitive) (id : DeclId) :
    (Namespace.firstIndex items NamedPrimitive.id NamedPrimitive.binding)[id]? =
    (items.find? (·.id == id)).map NamedPrimitive.binding := by
  induction items with
  | nil => simp [Namespace.firstIndex]
  | cons head rest ih =>
    change ((Namespace.firstIndex rest NamedPrimitive.id NamedPrimitive.binding).insert head.id head.binding)[id]? = _
    rw [Std.HashMap.getElem?_insert, List.find?_cons]
    by_cases equal : head.id = id
    · simp [equal]
    · simp [beq_eq_false_iff_ne.mpr equal, ih]

theorem indexedReferences_eq (env : Declarations) : indexedReferences env = validReferences env := by
  unfold indexedReferences validReferences
  simp only [primitiveIndex_lookup, Declarations.primitive?, ← List.all_flatMap]
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    rfl
  · rfl

/-- Thread the environment-indexed memo through the descriptor audits. -/
def auditPrimitives (env : Environment) : List NamedPrimitive → RelativeMemo env → Bool
  | [], _ => true
  | entry :: rest, memo =>
    let result := entry.binding.contract.audit env entry.id memo
    result.val.1 && auditPrimitives env rest result.val.2

theorem auditPrimitives_eq (env : Environment) (entries : List NamedPrimitive) (memo : RelativeMemo env) :
    auditPrimitives env entries memo =
    entries.all (fun entry => validPrimitiveBinding env entry.binding) := by
  induction entries generalizing memo with
  | nil => rfl
  | cons entry rest ih =>
    rw [auditPrimitives, List.all_cons, ih, (entry.binding.contract.audit env entry.id memo).property]
    rfl

def validDeclarations (env : Declarations) : Bool :=
  validEnvironment env.indexed && env.ids.length ≤ 4096 && Namespace.distinctIds env.ids &&
    env.packages.all (fun declaration => decide (declaration.Valid env.indexed)) &&
    validReferences env &&
    env.primitives.all (fun declaration => validPrimitiveBinding env.indexed declaration.binding)

/-- The compiled pass threads structure maps and checked morphisms through
the declaration registry. The logical contracts remain the direct checks. -/
def validDeclarationsOnce (env : Declarations) : Bool :=
  let result := auditEnvironment env.indexed
  result.1 && env.ids.length ≤ 4096 && Namespace.distinctIds env.ids &&
    env.packages.all (fun declaration => decide (declaration.Valid env.indexed)) &&
    indexedReferences env && auditPrimitives env.indexed env.primitives { images := result.2 }

@[csimp] theorem validDeclarations_eq_once : @validDeclarations = @validDeclarationsOnce := by
  funext env
  simp only [validDeclarations, validDeclarationsOnce, auditEnvironment_eq, indexedReferences_eq, auditPrimitives_eq]

inductive PureType where
  | nat | int | bool | unit
  | pair (element : PairElem)
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

inductive DataType where
  | finite (carrier : FiniteSort)
  | pure (type : PureType)
  | object (type : ObjectType)
  | indexed (application : Application)
  | package (application : Application)
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- The type that an integer literal takes as operand `position` of a shape:
`Nat` for a dimension operand and `Int` for every position of the integer tail
(a coordinate of a rational point or a component of a fiber). Other operands
give no hint. The derivation reads only the shape, so a descriptor outside the
registry has its hints too. -/
def _root_.VastitasKernel.Indexed.Shape.argumentHint (shape : Shape) (position : Nat) : Option DataType :=
  match shape.operands[position]? with
  | some .natural => some (.pure .nat)
  | some _ => none
  | none => if shape.tail.isSome then some (.pure .int) else none

/-- The argument hints of a binding: those of its registry entry's shape. -/
def _root_.VastitasKernel.Indexed.PrimitiveBinding.argumentHint (binding : PrimitiveBinding) (position : Nat) :
    Option DataType :=
  binding.contract.shape.argumentHint position

def DataType.Valid (env : Declarations) : DataType → Prop
  | .finite id => (FiniteSort.tags env.indexed id).isSome = true
  | .pure _ => True
  | .object type => type.Valid env.indexed
  | .indexed application => application.Valid env.indexed
  | .package id => (env.package? id).isSome = true

def DataType.refs : DataType → List ObjectRef
  | .indexed application | .package application => application.refs
  | _ => []

def DataType.rename (substitution : List (ObjectRef × ObjectRef)) : DataType → DataType
  | .indexed application => .indexed (application.rename substitution)
  | .package application => .package (application.rename substitution)
  | other => other

def DataType.Scoped (allowed : List ObjectRef) (type : DataType) : Prop :=
  ∀ ref ∈ type.refs, ref.Scoped allowed

instance (allowed : List ObjectRef) (type : DataType) : Decidable (type.Scoped allowed) := by
  unfold DataType.Scoped
  infer_instance

structure Result where
  type : DataType
  reference : Option ObjectRef := none
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

def Result.refs (result : Result) : List ObjectRef := result.reference.toList ++ result.type.refs

def Result.Valid (env : Declarations) (result : Result) : Prop :=
  result.type.Valid env ∧ match result.type, result.reference with
  | .object type, some reference => WitnessFits env.indexed type reference
  | .object _, none => False
  | _, none => True
  | _, some _ => False

/-- Only the closed primitive profile's operand/result shapes convert to its
contract. No geometric function name or inferred native implementation is used. -/
def Result.primitiveType? (result : Result) : Option ValueType :=
  match result.type, result.reference with
  | .pure .nat, none => some .natural
  | .pure .bool, none => some .boolean
  | .pure .int, none => some .integer
  | .pure (.pair .int), none => some .integerPair
  | .object type, some ref => some (.object type ref)
  | .indexed application, none => some (.indexed application)
  | _, _ => none

structure Parameter where
  symbol : Nat
  result : Result
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- Hygienic Core: names only occur as canonical declaration references. Every
node retains its result; full independent typing must check that annotation. -/
inductive Term where
  | finiteTag (carrier : FiniteSort) (tag : String)
  | finiteLookup (site : FiniteLookup) (symbols : List Nat)
  | natural (value : Nat)
  | integer (value : Int)
  | boolean (value : Bool)
  | unit
  | variable (symbol : Nat) (result : Result)
  | unary (operator : UnaryOp) (operand : Term) (result : Result)
  | binary (operator : BinaryOp) (left right : Term) (result : Result)
  | pair (element : PairElem) (first second : Term)
  | project (element : PairElem) (first : Bool) (value : Term)
  | natToInt (value : Term)
  | ascribe (annotation : DataType) (value : Term)
  | primitive (declaration : DeclId) (arguments : List Term) (result : Result)
  | call (function : Nat) (arguments : List Term) (substitution : List (ObjectRef × ObjectRef))
      (result : Result)
  | branch (condition yes no : Term) (result : Result)
  | pack (application : Application) (witness : Term) (fields : List Term)
  | unpack (witnessSymbol : Nat) (fieldSymbols : List Nat) (package body : Term)
  | scope (body : Term)
  | letE (symbol : Nat) (value body : Term)
  deriving Repr, Inhabited

def Term.result : Term → Result
  | .finiteLookup site _ => ⟨.finite site.output, none⟩
  | .finiteTag id _ => ⟨.finite id, none⟩
  | .natural _ => ⟨.pure .nat, none⟩
  | .integer _ => ⟨.pure .int, none⟩
  | .boolean _ => ⟨.pure .bool, none⟩
  | .unit => ⟨.pure .unit, none⟩
  | .variable _ result | .unary _ _ result | .binary _ _ _ result
  | .primitive _ _ result | .call _ _ _ result | .branch _ _ _ result => result
  | .pair element _ _ => ⟨.pure (.pair element), none⟩
  | .project .nat _ _ => ⟨.pure .nat, none⟩
  | .project .int _ _ => ⟨.pure .int, none⟩
  | .natToInt _ => ⟨.pure .int, none⟩
  | .ascribe annotation value => ⟨annotation, value.result.reference⟩
  | .pack declaration _ _ => ⟨.package declaration, none⟩
  | .unpack _ _ _ body | .letE _ _ body | .scope body => body.result

def Term.callIds : Term → List Nat
  | .call id arguments _ _ => id :: arguments.flatMap Term.callIds
  | .primitive _ arguments _ => arguments.flatMap Term.callIds
  | .unary _ operand _ | .project _ _ operand | .natToInt operand | .scope operand | .ascribe _ operand => operand.callIds
  | .binary _ left right _ | .pair _ left right => left.callIds ++ right.callIds
  | .branch condition yes no _ => condition.callIds ++ yes.callIds ++ no.callIds
  | .pack _ witness fields => witness.callIds ++ fields.flatMap Term.callIds
  | .unpack _ _ value body | .letE _ value body => value.callIds ++ body.callIds
  | _ => []

structure Function where
  id : Nat
  definition : Namespace.Owner
  parameters : List Parameter
  returnType : DataType
  body : Term
  span : Span := {}
  deriving Repr, Inhabited

structure Module where
  declarations : Declarations
  functions : List Function
  main : Option Nat
  deriving Repr, Inhabited

end VastitasKernel.Indexed.Core
