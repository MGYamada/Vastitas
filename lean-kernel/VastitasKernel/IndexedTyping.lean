import VastitasKernel.IndexedTermination

namespace VastitasKernel.Indexed.Core.Typing
open VastitasKernel.Indexed.Audit

abbrev Context := List Parameter

def lookup (ctx : Context) (symbol : Nat) : Option Result :=
  (ctx.find? fun binding => binding.symbol == symbol).map Parameter.result

def contextRefs (ctx : Context) : List ObjectRef := ctx.flatMap fun binding => binding.result.refs

def Compatible (env : Declarations) (actual expected : DataType) : Prop :=
  match actual, expected with
  | .object actual, .object expected => actual.Refines env.indexed expected
  | _, _ => actual = expected

instance (env : Declarations) (actual expected : DataType) : Decidable (Compatible env actual expected) := by
  unfold Compatible
  split <;> infer_instance

instance (env : Declarations) (type : DataType) : Decidable (type.Valid env) := by
  cases type <;> unfold DataType.Valid <;> infer_instance

instance (env : Declarations) (result : Result) : Decidable (result.Valid env) := by
  unfold Result.Valid
  split <;> infer_instance

/-- Dependent calls can refine the formal finite domain, but cannot change the
coefficient marker, rewrite globals or provide conflicting substitutions. -/
def CallSubstitution (env : Declarations) (substitution : List (ObjectRef × ObjectRef)) : Prop :=
  (substitution.map Prod.fst).Nodup ∧ ∀ pair ∈ substitution,
    pair.1.isLocal = true ∧ ∃ formal ∈ pair.1.type? env.indexed,
      ∃ actual ∈ pair.2.type? env.indexed, actual.Refines env.indexed formal

instance (env : Declarations) (substitution : List (ObjectRef × ObjectRef)) :
    Decidable (CallSubstitution env substitution) := by
  unfold CallSubstitution
  infer_instance

def LocalResult (type : ObjectType) (result : Result) : Prop :=
  result.type = .object type ∧ match result.reference with
    | some (.local actual _) => actual = type
    | _ => False

instance (type : ObjectType) (result : Result) : Decidable (LocalResult type result) := by
  unfold LocalResult
  split <;> infer_instance

structure Signature where
  id : Nat
  parameters : List Parameter
  result : DataType
  deriving Repr, Inhabited

abbrev Signatures := Std.HashMap Nat Signature

def signatureOf (function : Function) : Signature :=
  ⟨function.id, function.parameters, function.returnType⟩

def signatures (module : Module) : Signatures :=
  module.functions.foldl (fun table function => table.insert function.id (signatureOf function)) {}

def ArgumentsMatch (env : Declarations) : List Parameter → List Result →
    List (ObjectRef × ObjectRef) → List (ObjectRef × ObjectRef) → Prop
  | [], [], initial, final => final = initial
  | parameter :: rest, argument :: arguments, initial, final =>
      Compatible env argument.type (parameter.result.type.rename initial) ∧
      match parameter.result.reference, argument.reference with
      | none, _ => ArgumentsMatch env rest arguments initial final
      | some formal, some actual => ArgumentsMatch env rest arguments ((formal, actual) :: initial) final
      | some _, none => False
  | _, _, _, _ => False

instance argumentsMatchDecidable (env : Declarations) (parameters : List Parameter) (arguments : List Result)
    (initial final : List (ObjectRef × ObjectRef)) : Decidable (ArgumentsMatch env parameters arguments initial final) := by
  cases parameters with
  | nil => cases arguments <;> simp only [ArgumentsMatch] <;> infer_instance
  | cons parameter rest =>
    cases arguments with
    | nil => simp only [ArgumentsMatch]; infer_instance
    | cons argument arguments =>
      simp only [ArgumentsMatch]
      cases parameter.result.reference with
      | none =>
        haveI := argumentsMatchDecidable env rest arguments initial final
        infer_instance
      | some formal =>
        cases argument.reference with
        | none => infer_instance
        | some actual =>
          haveI := argumentsMatchDecidable env rest arguments ((formal, actual) :: initial) final
          infer_instance

def FinalArgumentsMatch (env : Declarations) (parameters : List Parameter) (arguments : List Result)
    (substitution : List (ObjectRef × ObjectRef)) : Prop :=
  parameters.length = arguments.length ∧ ∀ pair ∈ parameters.zip arguments,
    Compatible env pair.2.type (pair.1.result.type.rename substitution) ∧
    (match pair.1.result.reference, pair.2.reference with
    | none, _ => True
    | some formal, some actual => renameRef substitution formal = actual
    | some _, none => False)

instance (env : Declarations) (parameters : List Parameter) (arguments : List Result)
    (substitution : List (ObjectRef × ObjectRef)) :
    Decidable (FinalArgumentsMatch env parameters arguments substitution) := by
  haveI : DecidablePred (fun pair : Parameter × Result =>
      Compatible env pair.2.type (pair.1.result.type.rename substitution) ∧
      (match pair.1.result.reference, pair.2.reference with
       | none, _ => True | some formal, some actual => renameRef substitution formal = actual
       | some _, none => False)) := fun pair => by
    dsimp only
    cases pair.1.result.reference <;> cases pair.2.reference <;> dsimp only <;> infer_instance
  unfold FinalArgumentsMatch
  infer_instance

def CallTyping (env : Declarations) (functions : Signatures) (id : Nat) (arguments : List Result)
    (substitution : List (ObjectRef × ObjectRef)) (result : Result) : Prop :=
  match functions[id]? with
  | none => False
  | some signature =>
      ArgumentsMatch env signature.parameters arguments [] substitution ∧
      FinalArgumentsMatch env signature.parameters arguments substitution ∧ CallSubstitution env substitution ∧
      match signature.result with
      | .object type => LocalResult type result
      | other => result = ⟨other.rename substitution, none⟩

instance (env : Declarations) (functions : Signatures) (id : Nat) (arguments : List Result)
    (substitution : List (ObjectRef × ObjectRef)) (result : Result) :
    Decidable (CallTyping env functions id arguments substitution result) := by
  unfold CallTyping
  split
  · infer_instance
  · split <;> infer_instance

def UnaryTyping (op : UnaryOp) (argument result : DataType) : Prop :=
  match op with
  | .neg => (argument = .pure .int ∨ argument.represented = true) ∧ result = argument
  | .not => argument = .pure .bool ∧ result = .pure .bool
  | .scalar f op => argument = scalarOperand f op ∧ result = scalarResult f op
  | .absent payload => argument = .pure .unit ∧ result = .pure (.option payload)
  | .present => argument.option? = some result
  | .isPresent => argument.payload?.isSome = true ∧ result = .pure .bool
  | .payload type => argument = .pure (.option type) ∧ result = .pure type
  | .emptyVec element => argument = .pure .unit ∧ result = .pure (.vec element)
  | .length => argument.element?.isSome = true ∧ result = .pure .nat
  | .literal kind value => argument = .pure .unit ∧ result = .pure (.fixed kind) ∧ kind.contains value = true
  | .widen kind => argument = .pure (.fixed kind) ∧ result = .pure .int
  | .encode kind => argument = .pure .nat ∧ result = .pure (.code kind)
  | .decode kind => argument = .pure (.code kind) ∧ result = .pure .nat
  | .success error => argument.success? error = some result
  | .failure value => argument.failure? value = some result
  | .isSuccess => argument.parts?.isSome = true ∧ result = .pure .bool
  | .successValue value error => argument = .pure (.result value error) ∧ result = .pure value
  | .failureValue value error => argument = .pure (.result value error) ∧ result = .pure error
  | .fault tag => argument = .pure tag.operand ∧ result = .pure .ioError
  | .faultTag => argument = .pure .ioError ∧ result = .pure .nat
  | .faultPart part => argument = .pure .ioError ∧ result = .pure part.type
  | .text _ => argument = .pure .unit ∧ result = .pure .string
  | .byteLength | .scalarLength => argument = .pure .string ∧ result = .pure .nat

instance (op : UnaryOp) (argument result : DataType) : Decidable (UnaryTyping op argument result) := by
  cases op <;> unfold UnaryTyping <;> infer_instance

def BinaryTyping (op : BinaryOp) (left right result : DataType) : Prop :=
  match op with
  | .div => (left = .pure .nat ∧ right = .pure .nat ∧ result = .pure .nat) ∨
      (left = .pure .int ∧ right = .pure .int ∧ result = .pure .int) ∨
      (left = .pure .nat ∧ right = .pure .int ∧ result = .pure .int) ∨
      (left = .pure .int ∧ right = .pure .nat ∧ result = .pure .int) ∨
      (left.represented = true ∧ right = left ∧ result = left)
  | .add | .sub | .mul => left = right ∧
      (left = .pure .nat ∨ left = .pure .int ∨ left.represented = true) ∧ result = left
  | .eq | .ne => left = right ∧
      (left = .pure .nat ∨ left = .pure .int ∨ left = .pure .bool ∨ left = .pure .unit ∨ (left matches .finite _) ∨
        left.represented = true ∨ left.fixed = true ∨ left = .pure .string) ∧ result = .pure .bool
  | .lt | .le | .gt | .ge => left = right ∧
      (left = .pure .nat ∨ left = .pure .int ∨ left.represented = true ∨ left.fixed = true) ∧ result = .pure .bool
  | .and | .or => left = right ∧ left = .pure .bool ∧ result = .pure .bool
  | .complex f => left = .pure (.real f) ∧ right = .pure (.real f) ∧ result = .pure (.complex f)
  | .push => left.element? = some right ∧ result = left
  | .item => left.element?.isSome = true ∧ right = .pure .int ∧ left.element?.bind DataType.option? = some result
  | .boundary => left = .pure .string ∧ right = .pure .int ∧ result = .pure .bool

instance (op : BinaryOp) (left right result : DataType) : Decidable (BinaryTyping op left right result) := by
  cases op <;> unfold BinaryTyping <;> infer_instance

/-- The message of a binary operator whose operands `BinaryTyping` rejects.
`==` and `!=` between two pairs of one type name the pair type and the
comparison of the components that takes their place (#868). -/
def operandMessage (op : BinaryOp) (left right : DataType) : String :=
  let pairs (element : PairElem) (symbol join : String) :=
    s!"`{symbol}` does not compare two values of type Pair<{element.label}>; compare their components, " ++
      s!"as in `pair_first(a) {symbol} pair_first(b) {join} pair_second(a) {symbol} pair_second(b)`"
  let scalar := "operator requires compatible scalar operands"
  let fixed (kind : FixedInt) :=
    s!"a value of type {kind.label} has the comparisons with a value of type {kind.label} only; " ++
      "convert it with `int(...)` before arithmetic or a comparison with another type"
  match op, left, right with
  | .eq, .pure (.pair a), .pure (.pair b) => if a == b then pairs a "==" "&&" else scalar
  | .ne, .pure (.pair a), .pure (.pair b) => if a == b then pairs a "!=" "||" else scalar
  | _, .pure (.fixed kind), _ | _, _, .pure (.fixed kind) => fixed kind
  | _, .pure (.code .errorKind), _ | _, _, .pure (.code .errorKind) =>
    "a value of type ErrorKind has `==` and `!=` with a value of type ErrorKind only"
  | _, .pure (.code .utf8Error), _ | _, _, .pure (.code .utf8Error) =>
    "a value of type UTF8Error has no operator"
  | _, .pure .ioError, _ | _, _, .pure .ioError =>
    "a value of type IOError has no operator; read it with `match`"
  | _, .pure .string, _ | _, _, .pure .string =>
    "a value of type String has `==` and `!=` with a value of type String only"
  | _, _, _ => scalar

def BranchTyping (yes no result : Result) : Prop :=
  yes.type = no.type ∧ result.type = yes.type ∧ match yes.type with
  | .object type => if yes.reference = no.reference then result.reference = yes.reference else LocalResult type result
  | _ => result.reference = none

instance (yes no result : Result) : Decidable (BranchTyping yes no result) := by
  unfold BranchTyping
  cases yes.type <;> infer_instance

def primitiveBrand (result : Result) : Nat :=
  match result.reference with | some (.local _ brand) => brand | _ => 0

def PrimitiveTyping (env : Declarations) (ctx : Context) (id : DeclId) (arguments : List Result)
    (result : Result) : Prop :=
  match env.primitive? id, arguments.mapM Result.primitiveType?, result.primitiveType? with
  | some binding, some operands, some output =>
    PrimitiveTyped env.indexed binding (contextRefs ctx) (primitiveBrand result) operands output
  | _, _, _ => False

instance (env : Declarations) (ctx : Context) (id : DeclId) (arguments : List Result) (result : Result) :
    Decidable (PrimitiveTyping env ctx id arguments result) := by
  unfold PrimitiveTyping
  split <;> infer_instance

def indexedFields (fields : List Result) : Option (List Application) := fields.mapM fun result =>
  match result.type, result.reference with | .indexed app, none => some app | _, _ => none

def PackageTyping (env : Declarations) (id : Application) (witness : Result) (fields : List Result) : Prop :=
  match env.package? id, witness.reference, indexedFields fields with
  | some shape, some ref, some applications =>
    Compatible env witness.type (.object shape.witnessType) ∧ PackagePayload.Valid env.indexed shape ⟨ref, applications⟩
  | _, _, _ => False

instance (env : Declarations) (id : Application) (witness : Result) (fields : List Result) :
    Decidable (PackageTyping env id witness fields) := by
  unfold PackageTyping
  split <;> infer_instance

def openedContext (shape : PackageShape) (witnessSymbol : Nat) (fieldSymbols : List Nat) : Context :=
  let witness := ObjectRef.local shape.witnessType witnessSymbol
  ⟨witnessSymbol, ⟨.object shape.witnessType, some witness⟩⟩ ::
    (fieldSymbols.zip (shape.instantiate witness)).map fun (symbol, application) =>
      ⟨symbol, ⟨.indexed application, none⟩⟩

def localSerial (ref : ObjectRef) : Option Nat := match ref with
  | .local _ serial => some serial | .global _ => none

def resultSerials (result : Result) : List Nat := result.reference.toList.filterMap localSerial

mutual
  /-- Audit all actual allocation nodes, even unused branches. Canonical globals
  and aliases do not allocate. Numeric freshness is independent of claimed types. -/
  def allocatedSerials (env : Declarations) : Term → List Nat
    | .finiteLookup .. | .finiteTag .. | .natural _ | .integer _ | .boolean _ | .unit | .real .. | .variable .. => []
    | .primitive id arguments result => arguments.flatMap (allocatedSerials env) ++
        (match env.primitive? id with
          | some binding => if binding.allocates then resultSerials result else []
          | none => [])
    | .call _ arguments _ result => arguments.flatMap (allocatedSerials env) ++ (resultSerials result)
    | .unary _ operand _ | .project _ _ operand | .natToInt operand | .scope operand | .ascribe _ operand => allocatedSerials env operand
    | .binary _ left right _ | .pair _ left right => allocatedSerials env left ++ allocatedSerials env right
    | .branch condition yes no result => allocatedSerials env condition ++ allocatedSerials env yes ++
        allocatedSerials env no ++ (if yes.result.reference = no.result.reference then [] else (resultSerials result))
    | .pack _ witness fields => allocatedSerials env witness ++ fields.flatMap (allocatedSerials env)
    | .letE _ value body => allocatedSerials env value ++ allocatedSerials env body
    | .unpack witnessSymbol _ value body => allocatedSerials env value ++ witnessSymbol :: allocatedSerials env body
    | .region _ _ flow body => flowSerials env flow ++ allocatedSerials env body

  /-- The allocations of a control-flow region. `HasType` admits none: a loop
  could reach the same serial twice. -/
  def flowSerials (env : Declarations) : Flow → List Nat
    | .jump _ arguments => arguments.flatMap (allocatedSerials env)
    | .branch condition yes no => allocatedSerials env condition ++ flowSerials env yes ++ flowSerials env no
    | .letE _ value body => allocatedSerials env value ++ flowSerials env body
    | .join _ _ body rest => flowSerials env rest ++ flowSerials env body
    | .loop _ _ initial _ body => initial.flatMap (allocatedSerials env) ++ flowSerials env body
end

/-- The results that a jump to each label carries, innermost label first. -/
abbrev Labels := List (Nat × List Result)

def Labels.carries (labels : Labels) (label : Nat) : Option (List Result) :=
  (labels.find? fun entry => entry.1 == label).map Prod.snd

/-- Local state is a scalar or a pair of scalars. It names no object. -/
def Result.Plain (result : Result) : Prop :=
  match result with
  | ⟨.pure _, none⟩ => True
  | _ => False

instance (result : Result) : Decidable (Result.Plain result) := by
  unfold Result.Plain
  split <;> infer_instance

/-- Fresh, distinct names for the plain values that a jump carries. -/
def Carried (ctx : Context) (parameters : List Parameter) : Prop :=
  (parameters.map Parameter.symbol).Nodup ∧
    ∀ parameter ∈ parameters, lookup ctx parameter.symbol = none ∧ Result.Plain parameter.result

instance (ctx : Context) (parameters : List Parameter) : Decidable (Carried ctx parameters) := by
  unfold Carried
  infer_instance

mutual
  def HasType (env : Declarations) (functions : Signatures) (ctx : Context) (term : Term) : Prop :=
    term.result.Valid env ∧ match term with
    | .finiteLookup site symbols => (site.plan? env.indexed).isSome = true ∧
        symbols.mapM (lookup ctx) = some (site.inputs.map fun sort => ⟨.finite sort, none⟩)
    | .finiteTag id tag => (FiniteSort.tags env.indexed id).any (·.contains tag) = true
    | .natural _ | .integer _ | .boolean _ | .unit => True
    | .real format bits => bits < 2 ^ format.width
    | .variable symbol result => lookup ctx symbol = some result
    | .unary op operand result => HasType env functions ctx operand ∧ UnaryTyping op operand.result.type result.type
    | .binary op left right result => HasType env functions ctx left ∧ HasType env functions ctx right ∧
        BinaryTyping op left.result.type right.result.type result.type
    | .pair element first second => HasType env functions ctx first ∧ HasType env functions ctx second ∧
        first.result.type = .pure (match element with | .nat => .nat | .int => .int) ∧ second.result = first.result
    | .project element _ value => HasType env functions ctx value ∧ value.result.type = .pure (.pair element)
    | .natToInt value => HasType env functions ctx value ∧ value.result.type = .pure .nat
    | .ascribe annotation value => HasType env functions ctx value ∧ Compatible env value.result.type annotation
    | .primitive id arguments result => ArgsTyped env functions ctx arguments ∧
        PrimitiveTyping env ctx id (arguments.map Term.result) result
    | .call id arguments substitution result => ArgsTyped env functions ctx arguments ∧
        CallTyping env functions id (arguments.map Term.result) substitution result
    | .branch condition yes no result => HasType env functions ctx condition ∧ condition.result.type = .pure .bool ∧
        HasType env functions ctx yes ∧ HasType env functions ctx no ∧ BranchTyping yes.result no.result result
    | .pack id witness fields => HasType env functions ctx witness ∧ ArgsTyped env functions ctx fields ∧
        PackageTyping env id witness.result (fields.map Term.result)
    | .letE symbol value body => HasType env functions ctx value ∧ lookup ctx symbol = none ∧
        HasType env functions (⟨symbol, value.result⟩ :: ctx) body
    | .scope body => HasType env functions ctx body ∧ body.result.type.Scoped (contextRefs ctx)
    | .unpack witnessSymbol fieldSymbols package body => HasType env functions ctx package ∧
        (witnessSymbol :: fieldSymbols).Nodup ∧
        (∀ symbol ∈ witnessSymbol :: fieldSymbols, lookup ctx symbol = none) ∧
        FreshBrand (contextRefs ctx) witnessSymbol ∧
        match package.result.type with
        | .package id => match env.package? id with
          | some shape => fieldSymbols.length = shape.fields.length ∧
              HasType env functions (openedContext shape witnessSymbol fieldSymbols ++ ctx) body ∧
              body.result.type.Scoped (contextRefs ctx)
          | none => False
        | _ => False
    | .region label parameters flow body => Carried ctx parameters ∧ flowSerials env flow = [] ∧
        FlowTyped env functions ctx [(label, parameters.map Parameter.result)] flow ∧
        HasType env functions (parameters ++ ctx) body

  def ArgsTyped (env : Declarations) (functions : Signatures) (ctx : Context) : List Term → Prop
    | [] => True
    | argument :: rest => HasType env functions ctx argument ∧ ArgsTyped env functions ctx rest

  /-- Every path ends in a jump to a label in scope with exactly the results it
  carries. Each loop passes the rank check on its own. -/
  def FlowTyped (env : Declarations) (functions : Signatures) (ctx : Context) (labels : Labels) : Flow → Prop
    | .jump label arguments => ArgsTyped env functions ctx arguments ∧
        labels.carries label = some (arguments.map Term.result)
    | .branch condition yes no => HasType env functions ctx condition ∧ condition.result.type = .pure .bool ∧
        FlowTyped env functions ctx labels yes ∧ FlowTyped env functions ctx labels no
    | .letE symbol value body => HasType env functions ctx value ∧ lookup ctx symbol = none ∧
        FlowTyped env functions (⟨symbol, value.result⟩ :: ctx) labels body
    | .join label parameters body rest => Carried ctx parameters ∧
        FlowTyped env functions (parameters ++ ctx) labels body ∧
        FlowTyped env functions ctx ((label, parameters.map Parameter.result) :: labels) rest
    | .loop label parameters initial rank body => Carried ctx parameters ∧
        ArgsTyped env functions ctx initial ∧ initial.map Term.result = parameters.map Parameter.result ∧
        FlowTyped env functions (parameters ++ ctx) ((label, parameters.map Parameter.result) :: labels) body ∧
        Termination.repeats rank label ctx parameters body = true
end

theorem ArgsTyped.each {env : Declarations} {functions : Signatures} {ctx : Context} :
    {terms : List Term} → ArgsTyped env functions ctx terms → ∀ term ∈ terms, HasType env functions ctx term
  | [], _, _, member => by cases member
  | head :: rest, typed, term, member => by
    rw [ArgsTyped] at typed
    rcases List.mem_cons.mp member with rfl | member
    · exact typed.1
    · exact typed.2.each term member

/-- Every term of a typed region is typed in some extension of its context. -/
theorem FlowTyped.each {env : Declarations} {functions : Signatures} : {ctx : Context} → {labels : Labels} →
    {flow : Flow} → FlowTyped env functions ctx labels flow →
    ∀ term ∈ flow.terms, ∃ inner, HasType env functions (inner ++ ctx) term
  | _, _, .jump .., typed, term, member => by
    rw [FlowTyped] at typed
    exact ⟨[], typed.1.each term member⟩
  | _, _, .branch _ yes no, typed, term, member => by
    rw [FlowTyped] at typed
    simp only [Flow.terms, List.mem_cons, List.mem_append] at member
    rcases member with rfl | member | member
    · exact ⟨[], typed.1⟩
    · exact typed.2.2.1.each term member
    · exact typed.2.2.2.each term member
  | _, _, .letE _ _ body, typed, term, member => by
    rw [FlowTyped] at typed
    simp only [Flow.terms, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨[], typed.1⟩
    · obtain ⟨inner, inside⟩ := typed.2.2.each term member
      exact ⟨inner ++ [_], by simpa using inside⟩
  | _, _, .join _ parameters body rest, typed, term, member => by
    rw [FlowTyped] at typed
    simp only [Flow.terms, List.mem_append] at member
    rcases member with member | member
    · exact typed.2.2.each term member
    · obtain ⟨inner, inside⟩ := typed.2.1.each term member
      exact ⟨inner ++ parameters, by simpa using inside⟩
  | _, _, .loop _ parameters _ _ body, typed, term, member => by
    rw [FlowTyped] at typed
    simp only [Flow.terms, List.mem_append] at member
    rcases member with member | member
    · exact ⟨[], typed.2.1.each term member⟩
    · obtain ⟨inner, inside⟩ := typed.2.2.2.1.each term member
      exact ⟨inner ++ parameters, by simpa using inside⟩

end VastitasKernel.Indexed.Core.Typing
