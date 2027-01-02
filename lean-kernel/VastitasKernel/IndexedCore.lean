import VastitasKernel.FiniteLookup
import VastitasKernel.Namespace
import Std.Data.HashMap.Lemmas
import VastitasKernel.Core
import VastitasKernel.IndexedContractAudit
import VastitasKernel.OrderedDistinct
import VastitasKernel.BinaryFloat

/-! The declaration-driven Core data model. IndexedTypeAudit independently
checks complete modules and MidIR lowers them.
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

/-- A represented real scalar of either width. -/
def DataType.represented : DataType → Bool
  | .pure (.real _) => true
  | _ => false

def DataType.scalar : DataType → Bool
  | .pure (.real _) | .pure (.complex _) => true
  | _ => false

def scalarOperand (f : BinaryFloat.Format) : ScalarMap → DataType
  | .ofInt => .pure .int
  | .component _ => .pure (.complex f)
  | .abs | .floor => .pure (.real f)

def scalarResult (f : BinaryFloat.Format) : ScalarMap → DataType
  | .floor => .pure .int
  | _ => .pure (.real f)

/-- The types of the values that an option or a result holds, as a message names them. -/
def heldTypes : String :=
  "`Nat`, `Int`, an integer of a fixed width, `ErrorKind`, `UTF8Error`, `IOError`, `String`, a pair, a vector " ++
    "or an option"

/-- The message for an option or a result with a part that has no object of
the exact runtime. The innermost such type chooses the sentence. -/
def unsupportedOption (type : PureType) : String :=
  s!"type `{type.label}` is not supported: " ++ (match type.refused with
    | some (.result ..) => s!"the value and the error of a result are {heldTypes}"
    | _ => s!"the payload of an option is {heldTypes}")

/-- The option of a pure type. No other type has one. -/
def DataType.option? : DataType → Option DataType
  | .pure payload => some (.pure (.option payload))
  | _ => none

/-- The payload type of an option. -/
def DataType.payload? : DataType → Option DataType
  | .pure (.option payload) => some (.pure payload)
  | _ => none

/-- The result of a pure type with this error type: the type of `Ok(x)`. -/
def DataType.success? (error : PureType) : DataType → Option DataType
  | .pure value => some (.pure (.result value error))
  | _ => none

/-- The result of this value type with a pure type as its error: the type of `Err(e)`. -/
def DataType.failure? (value : PureType) : DataType → Option DataType
  | .pure error => some (.pure (.result value error))
  | _ => none

/-- The type of the value and the type of the error of a result. -/
def DataType.parts? : DataType → Option (PureType × PureType)
  | .pure (.result value error) => some (value, error)
  | _ => none

/-- The type of the items of a vector. -/
def DataType.element? : DataType → Option DataType
  | .pure (.vec element) => some (.pure element.type)
  | _ => none

/-- Whether the type is an integer type of a fixed width. -/
def DataType.fixed : DataType → Bool
  | .pure (.fixed _) => true
  | _ => false

/-- The message for a vector whose items are no `Int`. -/
def unsupportedVec : String :=
  "the items of a vector are `Int`"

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

/-- An untrusted proposal for a number that a loop makes smaller: a linear form
of the parameters of the loop and of variables that it does not change. The
measures of a loop shrink in lexicographic order until one of them is negative
(`Termination.repeats`). -/
structure Measure where
  constant : Int
  terms : List (Nat × Int)
  deriving Repr, Inhabited, DecidableEq

mutual
  /-- Hygienic Core: names only occur as canonical declaration references. Every
  node retains its result; full independent typing must check that annotation. -/
  inductive Term where
    | finiteTag (carrier : FiniteSort) (tag : String)
    | finiteLookup (site : FiniteLookup) (symbols : List Nat)
    | natural (value : Nat)
    | integer (value : Int)
    | boolean (value : Bool)
    | unit
    /-- The bits of a rounded literal. -/
    | real (format : BinaryFloat.Format) (bits : Nat)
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
    /-- Run `flow` until it jumps to `label`, bind the values that it carries
    and continue with `body`. -/
    | region (label : Nat) (parameters : List Parameter) (flow : Flow) (body : Term)
    deriving Repr, Inhabited

  /-- Structured control flow with local state passed as arguments. Every path
  ends in a jump to an enclosing label. The only cycle is a jump to the header
  of an enclosing `loop`, whose measures are checked (`Termination.repeats`). -/
  inductive Flow where
    | jump (label : Nat) (arguments : List Term)
    | branch (condition : Term) (yes no : Flow)
    | letE (symbol : Nat) (value : Term) (body : Flow)
    /-- `rest` runs first. A jump to `label` continues with `body` once. -/
    | join (label : Nat) (parameters : List Parameter) (body rest : Flow)
    /-- `body` runs with `initial`. A jump to `label` runs it again. -/
    | loop (label : Nat) (parameters : List Parameter) (initial : List Term) (rank : List Measure)
        (body : Flow)
    deriving Repr, Inhabited
end

/-- Every term that a piece of control flow evaluates, once each. -/
def Flow.terms : Flow → List Term
  | .jump _ arguments => arguments
  | .branch condition yes no => condition :: (yes.terms ++ no.terms)
  | .letE _ value body => value :: body.terms
  | .join _ _ body rest => rest.terms ++ body.terms
  | .loop _ _ initial _ body => initial ++ body.terms

/-- Every symbol that a piece of control flow binds. -/
def Flow.binders : Flow → List Nat
  | .jump .. => []
  | .branch _ yes no => yes.binders ++ no.binders
  | .letE symbol _ body => symbol :: body.binders
  | .join _ parameters body rest => parameters.map Parameter.symbol ++ rest.binders ++ body.binders
  | .loop _ parameters _ _ body => parameters.map Parameter.symbol ++ body.binders

/-- The number of control-flow nodes. -/
def Flow.nodes : Flow → Nat
  | .jump .. => 1
  | .branch _ yes no => 1 + yes.nodes + no.nodes
  | .letE _ _ body => 1 + body.nodes
  | .join _ _ body rest => 1 + rest.nodes + body.nodes
  | .loop _ _ _ _ body => 1 + body.nodes

def Flow.loops : Flow → Bool
  | .jump .. => false
  | .branch _ yes no => yes.loops || no.loops
  | .letE _ _ body => body.loops
  | .join _ _ body rest => rest.loops || body.loops
  | .loop .. => true

theorem Flow.sizeOf_terms : {flow : Flow} → {term : Term} → term ∈ flow.terms → sizeOf term < sizeOf flow
  | .jump _ arguments, _, member => by
    have := List.sizeOf_lt_of_mem (as := arguments) member
    simp only [Flow.jump.sizeOf_spec]; omega
  | .branch _ yes no, _, member => by
    simp only [Flow.terms, List.mem_cons, List.mem_append] at member
    simp only [Flow.branch.sizeOf_spec]
    rcases member with rfl | member | member
    · omega
    · have := sizeOf_terms member; omega
    · have := sizeOf_terms member; omega
  | .letE _ _ body, _, member => by
    simp only [Flow.terms, List.mem_cons] at member
    simp only [Flow.letE.sizeOf_spec]
    rcases member with rfl | member
    · omega
    · have := sizeOf_terms member; omega
  | .join _ _ body rest, _, member => by
    simp only [Flow.terms, List.mem_append] at member
    simp only [Flow.join.sizeOf_spec]
    rcases member with member | member <;> have := sizeOf_terms member <;> omega
  | .loop _ _ initial _ body, _, member => by
    simp only [Flow.terms, List.mem_append] at member
    simp only [Flow.loop.sizeOf_spec]
    rcases member with member | member
    · have := List.sizeOf_lt_of_mem member; omega
    · have := sizeOf_terms member; omega

/-- Lean then keeps the membership of each term that a traversal visits. -/
@[wf_preprocess] theorem Flow.terms_wfParam (flow : Flow) : (wfParam flow).terms = wfParam flow.terms := rfl

/-- A traversal that visits the terms of a region decreases. -/
macro "flow_decreasing" : tactic => `(tactic| all_goals first
  | (have := Flow.sizeOf_terms ‹_ ∈ Flow.terms _›; simp_wf; omega)
  | decreasing_tactic)

/-- Structural induction over every constructor of a term. The hypotheses of an
argument list and of a region cover each of their terms. -/
@[elab_as_elim] theorem Term.each_rec {motive : Term → Prop}
    (finiteTag : ∀ carrier tag, motive (.finiteTag carrier tag))
    (finiteLookup : ∀ site symbols, motive (.finiteLookup site symbols))
    (natural : ∀ value, motive (.natural value))
    (integer : ∀ value, motive (.integer value))
    (boolean : ∀ value, motive (.boolean value))
    (unit : motive .unit)
    (real : ∀ format bits, motive (.real format bits))
    («variable» : ∀ symbol result, motive (.variable symbol result))
    (unary : ∀ operator operand result, motive operand → motive (.unary operator operand result))
    (binary : ∀ operator left right result, motive left → motive right → motive (.binary operator left right result))
    (pair : ∀ element first second, motive first → motive second → motive (.pair element first second))
    (project : ∀ element first value, motive value → motive (.project element first value))
    (natToInt : ∀ value, motive value → motive (.natToInt value))
    (ascribe : ∀ annotation value, motive value → motive (.ascribe annotation value))
    (primitive : ∀ declaration arguments result, (∀ term ∈ arguments, motive term) →
      motive (.primitive declaration arguments result))
    (call : ∀ function arguments substitution result, (∀ term ∈ arguments, motive term) →
      motive (.call function arguments substitution result))
    (branch : ∀ condition yes no result, motive condition → motive yes → motive no →
      motive (.branch condition yes no result))
    (pack : ∀ application witness fields, motive witness → (∀ term ∈ fields, motive term) →
      motive (.pack application witness fields))
    (unpack : ∀ witness fields package body, motive package → motive body → motive (.unpack witness fields package body))
    (scope : ∀ body, motive body → motive (.scope body))
    (letE : ∀ symbol value body, motive value → motive body → motive (.letE symbol value body))
    (region : ∀ label parameters flow body, (∀ term ∈ flow.terms, motive term) → motive body →
      motive (.region label parameters flow body)) (term : Term) : motive term :=
  Term.rec (motive_1 := motive) (motive_2 := fun flow => ∀ term ∈ flow.terms, motive term)
    (motive_3 := fun terms => ∀ term ∈ terms, motive term)
    finiteTag finiteLookup natural integer boolean unit real «variable» unary binary pair project natToInt ascribe
    primitive call branch pack unpack scope letE region
    (fun _ _ each => each)
    (fun _ _ _ condition yes no term member => by
      simp only [Flow.terms, List.mem_cons, List.mem_append] at member
      rcases member with rfl | member | member
      · exact condition
      · exact yes term member
      · exact no term member)
    (fun _ _ _ value body term member => by
      simp only [Flow.terms, List.mem_cons] at member
      rcases member with rfl | member
      · exact value
      · exact body term member)
    (fun _ _ _ _ body rest term member => (List.mem_append.mp member).elim (rest term) (body term))
    (fun _ _ _ _ _ initial body term member => (List.mem_append.mp member).elim (initial term) (body term))
    (fun _ member => by cases member)
    (fun _ _ head tail term member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact head
      · exact tail term member)
    term

def Term.result : Term → Result
  | .finiteLookup site _ => ⟨.finite site.output, none⟩
  | .finiteTag id _ => ⟨.finite id, none⟩
  | .natural _ => ⟨.pure .nat, none⟩
  | .integer _ => ⟨.pure .int, none⟩
  | .real format _ => ⟨.pure (.real format), none⟩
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
  | .unpack _ _ _ body | .letE _ _ body | .scope body | .region _ _ _ body => body.result

mutual
  /-- The calls of a term in source order, with multiplicity. Every constructor
  is named, so that a new one cannot hide its calls. -/
  def Term.callIds : Term → List Nat
    | .call id arguments _ _ => id :: arguments.flatMap Term.callIds
    | .primitive _ arguments _ => arguments.flatMap Term.callIds
    | .unary _ operand _ | .project _ _ operand | .natToInt operand | .scope operand | .ascribe _ operand => operand.callIds
    | .binary _ left right _ | .pair _ left right => left.callIds ++ right.callIds
    | .branch condition yes no _ => condition.callIds ++ yes.callIds ++ no.callIds
    | .pack _ witness fields => witness.callIds ++ fields.flatMap Term.callIds
    | .unpack _ _ value body | .letE _ value body => value.callIds ++ body.callIds
    | .region _ _ flow body => flow.callIds ++ body.callIds
    | .finiteTag .. | .finiteLookup .. | .natural _ | .integer _ | .boolean _ | .unit | .real .. | .variable .. => []

  def Flow.callIds : Flow → List Nat
    | .jump _ arguments => arguments.flatMap Term.callIds
    | .branch condition yes no => condition.callIds ++ yes.callIds ++ no.callIds
    | .letE _ value body => value.callIds ++ body.callIds
    | .join _ _ body rest => rest.callIds ++ body.callIds
    | .loop _ _ initial _ body => initial.flatMap Term.callIds ++ body.callIds
end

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
