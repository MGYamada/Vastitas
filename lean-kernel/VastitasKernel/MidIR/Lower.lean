import VastitasKernel.MidIR.Check
import VastitasKernel.IndexedObservation
import VastitasKernel.MidIR.ExactFold
import VastitasKernel.MidIR.Literal

set_option autoImplicit false

namespace VastitasKernel.MidIR
open Indexed

private structure Draft where
  params : Array Ty
  ops : Array (Op .optimization) := #[]
  terminator : Option Terminator := none
  /-- The program writes the first parameter when it enters the block. -/
  output : Option Core.Output := none

private abbrev Builder := StateT (Array Draft) Option

private def newBlock (params : Array Ty) : Builder Nat := do
  let blocks ← get
  set (blocks.push { params })
  return blocks.size

private def active : Builder Nat := do
  let blocks ← get
  guard (!blocks.isEmpty)
  return blocks.size - 1

private def finishBlock (i : Nat) (term : Terminator) : Builder Unit := do
  let blocks ← get
  let b ← liftM (blocks[i]?)
  guard b.terminator.isNone
  set (blocks.set! i { b with terminator := some term })

private def emit (code : Opcode .optimization) (args : List Ref) : Builder Ref := do
  let blocks ← get
  let i ← active
  let b ← liftM (blocks[i]?)
  guard b.terminator.isNone
  set (blocks.set! i { b with ops := b.ops.push ⟨code, args⟩ })
  return ⟨i, b.params.size + b.ops.size⟩

/-- A jump of a control-flow region that waits for the block of its label. -/
private structure Pending where
  block : Nat
  label : Nat
  args : List Ref

private def land (dest : Nat) (jumps : List Pending) : Builder Unit :=
  jumps.forM fun jump => finishBlock jump.block (.jump ⟨dest, ⟨jump.block⟩, jump.args⟩)

private def carriedTypes (parameters : List Core.Parameter) : Builder (Array Ty) := do
  return (← liftM (parameters.mapM fun param => Ty.ofResult param.result)).toArray

/-- Block parameters hold the carried values. -/
private def bindBlock (block : Nat) (parameters : List Core.Parameter) (ctx : List (Nat × Ref)) :
    List (Nat × Ref) :=
  parameters.zipIdx.map (fun (param, i) => (param.symbol, ⟨block, i⟩)) ++ ctx

/-- Open the block where the jumps to `label` meet. The other jumps still wait. -/
private def meet (label : Nat) (params : Array Ty) (jumps : List Pending) : Builder (Nat × List Pending) := do
  let (here, others) := jumps.partition (·.label == label)
  guard (!here.isEmpty)
  let dest ← newBlock params
  land dest here
  return (dest, others)

/-- Send every repeat path through one latch at the end of the loop. The last
block is that latch when it is the only path. -/
private def close (header : Nat) (params : Array Ty) (jumps : List Pending) : Builder Unit := do
  if let [jump] := jumps then
    if jump.block == (← active) then return ← land header jumps
  unless jumps.isEmpty do
    let latch ← newBlock params
    land latch jumps
    finishBlock latch (.jump ⟨header, ⟨latch⟩, (List.range params.size).map (⟨latch, ·⟩)⟩)

/-- The static operand types choose an instruction only after literal folding. -/
def binaryCode {phase : Phase} (op : BinaryOp) (left right : Core.DataType) : Option (Opcode phase) :=
  match op with
  | .complex f => some (.realOp f .complex)
  | .push => some (.vecOp (Ty.elementOf left) .push)
  | .item => some (.vecOp (Ty.elementOf left) .get)
  | .boundary => some (.textOp .boundary)
  | .and => some Opcode.boolAnd
  | .or => some Opcode.boolOr
  | .eq => (Ty.ofCore left).map (.compare .eq ·)
  | .ne => (Ty.ofCore left).map (.compare .ne ·)
  | .lt => (Ty.ofCore left).map (.compare .lt ·)
  | .le => (Ty.ofCore left).map (.compare .le ·)
  | .gt => (Ty.ofCore left).map (.compare .gt ·)
  | .ge => (Ty.ofCore left).map (.compare .ge ·)
  | _ => match left, right with
    | .pure (.real f), .pure (.real g) => do
      guard (f = g)
      return .realOp f (.binary (← Arithmetic.ofCore op))
    | _, _ => (ExactOp.binary op left right).map .exactOp

/-- The constant of a literal of an integer type of a fixed width: an `Int`
where the type has a sign and a `Nat` where it has none. -/
def fixedConstant {phase : Phase} (kind : FixedInt) (value : Int) : Opcode phase :=
  if kind.signed then .integer value else .natural value.toNat

/-- The type of the operand selects the negation. A literal of an integer
type of a fixed width is a constant after its operand, which it does not
read. `int(x)` of a value of such a type without a sign is the conversion of
a `Nat`; with a sign the value is the `Int`, and the lowering appends no
instruction. A value of an error type of one number is its `Nat`, so the two
steps between them append no instruction either, and no statement reads the
code that this function gives them. A constructor of `IOError` without a
part is a constant after its operand, as the literal is, and so is a string
literal. -/
def unaryCode (phase : Phase) (op : UnaryOp) (operand : Core.DataType) : Opcode phase :=
  match op, operand with
  | .not, _ => .boolNot
  | .scalar f k, _ => .realOp f (.scalar k)
  | .absent payload, _ => .optionOp (Ty.ofPure payload) .none
  | .present, type => .optionOp (Ty.pureOf type) .some
  | .isPresent, type => .optionOp (Ty.payloadOf type) .isSome
  | .payload type, _ => .optionOp (Ty.ofPure type) .get
  | .emptyVec element, _ => .vecOp element .new
  | .length, type => .vecOp (Ty.elementOf type) .len
  | .literal kind value, _ => fixedConstant kind value
  | .widen _, _ | .encode _, _ | .decode _, _ => .exactOp .natToInt
  | .success error, type => .resultOp (Ty.pureOf type) (Ty.ofPure error) .ok
  | .failure value, type => .resultOp (Ty.ofPure value) (Ty.pureOf type) .err
  | .isSuccess, type => .resultOp (Ty.valueOf type) (Ty.errorOf type) .isOk
  | .successValue value error, _ => .resultOp (Ty.ofPure value) (Ty.ofPure error) .getOk
  | .failureValue value error, _ => .resultOp (Ty.ofPure value) (Ty.ofPure error) .getErr
  | .fault tag, _ => .exactOp (.fault tag)
  | .faultTag, _ => .exactOp .faultTag
  | .faultPart part, _ => .exactOp (.faultPart part)
  | .text value, _ => .text value
  | .byteLength, _ => .textOp .bytes
  | .scalarLength, _ => .textOp .scalars
  | .neg, .pure (.real f) => .realOp f .neg
  | .neg, _ => .exactOp .neg

/-- The declarations that a body refers to: the targets of its calls and the
declared cases of its package types. -/
structure Links where
  call : Nat → Option CallTarget
  package : Application → Option PackageShape := fun _ => none
  /-- The label of a binding whose value the entry point writes. -/
  output : Nat → Option (Option String) := fun _ => none

instance : CoeFun Links (fun _ => Nat → Option CallTarget) := ⟨Links.call⟩

/-- The operation of a direct call. Only a call with object arguments has a
substitution. -/
def callCode {phase : Phase} (target : CallTarget) :
    List (Indexed.ObjectRef × Indexed.ObjectRef) → Opcode phase
  | [] => .call target
  | substitution => .callWith target substitution

/-- Give a value the object reference of its annotation. Only an object has one. -/
private def name (result : Core.Result) (ref : Ref) : Builder Ref :=
  match result.type, result.reference with
  | .object type, some reference => emit (.view type none type (some reference)) [ref]
  | _, some _ => failure
  | _, none => pure ref

/-- Give an object the implementation domain and the reference of a type. A
value of any other type stays the same. -/
private def adapt (result : Core.Result) (want : Ty) (ref : Ref) : Builder Ref :=
  match result.type, want with
  | .object source, .object type reference =>
    if source = type ∧ result.reference = reference then pure ref
    else emit (.view source result.reference type reference) [ref]
  | _, _ => pure ref

/-- Adapt the arguments of a call to the operand types of its operation. -/
private def adaptAll : List Core.Term → List Ty → List Ref → Builder (List Ref)
  | arg :: args, want :: wants, ref :: refs => do
    let ref ← adapt arg.result want ref
    return ref :: (← adaptAll args wants refs)
  | _, _, _ => return []

/-- The operation of an ascription that widens the implementation domain of an
object. -/
def widenCode {phase : Phase} (result : Core.Result) (want : Core.DataType) : Option (Opcode phase) :=
  match result.type, want with
  | .object source, .object type => some (.view source result.reference type result.reference)
  | _, _ => none

/-- Open the fields of a package over its witness, in order. -/
private def openFields (application : Application) (type : ObjectType) (brand : Nat) (package witness : Ref) :
    Nat → List Nat → List Application → Builder (List (Nat × Ref))
  | index, symbol :: symbols, field :: fields => do
    let ref ← emit (.packageField application type brand index field) [package, witness]
    return (symbol, ref) :: (← openFields application type brand package witness (index + 1) symbols fields)
  | _, [], [] => return []
  | _, _, _ => failure

/-- Open the package value `ref`: bind its witness and its fields, in order.
The symbol of the witness is the brand of the opened object. -/
private def openPackage (links : Links) (application : Application) (ref : Ref) (witnessSymbol : Nat)
    (fieldSymbols : List Nat) : Builder (List (Nat × Ref)) := do
  let shape ← liftM (links.package application)
  let type := shape.witnessType
  let witness ← emit (.packageWitness application type witnessSymbol) [ref]
  let fields ← openFields application type witnessSymbol ref witness 0 fieldSymbols
    (shape.instantiate (.local type witnessSymbol))
  return (witnessSymbol, witness) :: fields

/-- A value that the program writes enters a block of its own as the first
parameter. The rest of the program reads this parameter. -/
private def writeOutput (links : Links) (symbol : Nat) (result : Core.Result) (ref : Ref) : Builder Ref := do
  let some label := links.output symbol | return ref
  let type ← liftM (Ty.ofResult result)
  let origin ← active
  let next := origin + 1
  finishBlock origin (.jump ⟨next, ⟨origin⟩, [ref]⟩)
  modify (·.push {params := #[type], output := some ⟨symbol, label⟩})
  return ⟨next, 0⟩

mutual
private def lowerTerm (resolve : Links) (ctx : List (Nat × Ref)) : Core.Term → Builder Ref
  | .finiteLookup site symbols => do
    let refs ← liftM (symbols.mapM (fun symbol => ctx.lookup symbol))
    emit (.lookupTag site) refs
  | .call id arguments [] annotation => do
    let target ← liftM (resolve id)
    guard (Ty.ofCore annotation.type == some target.result)
    let refs ← lowerArguments resolve ctx arguments
    name annotation (← emit (.call target) refs)
  | .call id arguments (pair :: rest) annotation => do
    let target ← liftM (resolve id)
    let code := Opcode.callWith target (pair :: rest)
    guard (Ty.ofCore annotation.type == some code.result)
    let refs ← lowerArguments resolve ctx arguments
    let refs ← adaptAll arguments code.operands refs
    name annotation (← emit code refs)
  | .primitive declaration arguments result => do
    -- The module checks the call against the declared primitive.
    let type ← liftM (Ty.ofResult result)
    let operands ← liftM (arguments.mapM fun argument => Ty.ofResult argument.result)
    let refs ← lowerArguments resolve ctx arguments
    emit (.primitive declaration operands type) refs
  | .finiteTag c tag => emit (.finiteTag c tag) []
  | .unit => emit .unit []
  | .boolean b => emit (.boolean b) []
  | .real f bits => emit (.real f bits) []
  | .unary (.scalar f k) arg _ => do emit (.realOp f (.scalar k)) [← lowerTerm resolve ctx arg]
  | .unary .not arg _ => do emit .boolNot [← lowerTerm resolve ctx arg]
  | .unary (.absent payload) arg _ => do emit (.optionOp (Ty.ofPure payload) .none) [← lowerTerm resolve ctx arg]
  | .unary .present arg _ => do emit (.optionOp (Ty.pureOf arg.result.type) .some) [← lowerTerm resolve ctx arg]
  | .unary .isPresent arg _ => do
    emit (.optionOp (Ty.payloadOf arg.result.type) .isSome) [← lowerTerm resolve ctx arg]
  | .unary (.payload type) arg _ => do emit (.optionOp (Ty.ofPure type) .get) [← lowerTerm resolve ctx arg]
  | .unary (.emptyVec element) arg _ => do emit (.vecOp element .new) [← lowerTerm resolve ctx arg]
  | .unary .length arg _ => do emit (.vecOp (Ty.elementOf arg.result.type) .len) [← lowerTerm resolve ctx arg]
  | .unary (.literal kind value) arg _ => do
    let _ ← lowerTerm resolve ctx arg
    emit (fixedConstant kind value) []
  | .unary (.widen kind) arg _ => do
    if kind.signed then lowerTerm resolve ctx arg
    else emit (.exactOp .natToInt) [← lowerTerm resolve ctx arg]
  | .unary (.encode _) arg _ | .unary (.decode _) arg _ => lowerTerm resolve ctx arg
  | .unary (.success error) arg _ => do
    emit (.resultOp (Ty.pureOf arg.result.type) (Ty.ofPure error) .ok) [← lowerTerm resolve ctx arg]
  | .unary (.failure value) arg _ => do
    emit (.resultOp (Ty.ofPure value) (Ty.pureOf arg.result.type) .err) [← lowerTerm resolve ctx arg]
  | .unary .isSuccess arg _ => do
    emit (.resultOp (Ty.valueOf arg.result.type) (Ty.errorOf arg.result.type) .isOk) [← lowerTerm resolve ctx arg]
  | .unary (.successValue value error) arg _ => do
    emit (.resultOp (Ty.ofPure value) (Ty.ofPure error) .getOk) [← lowerTerm resolve ctx arg]
  | .unary (.failureValue value error) arg _ => do
    emit (.resultOp (Ty.ofPure value) (Ty.ofPure error) .getErr) [← lowerTerm resolve ctx arg]
  | .unary (.fault tag) arg _ =>
    match tag.part? with
    | some _ => do emit (.exactOp (.fault tag)) [← lowerTerm resolve ctx arg]
    | none => do
      let _ ← lowerTerm resolve ctx arg
      emit (.exactOp (.fault tag)) []
  | .unary .faultTag arg _ => do emit (.exactOp .faultTag) [← lowerTerm resolve ctx arg]
  | .unary (.faultPart part) arg _ => do emit (.exactOp (.faultPart part)) [← lowerTerm resolve ctx arg]
  | .unary (.text value) arg _ => do
    let _ ← lowerTerm resolve ctx arg
    emit (.text value) []
  | .unary .byteLength arg _ => do emit (.textOp .bytes) [← lowerTerm resolve ctx arg]
  | .unary .scalarLength arg _ => do emit (.textOp .scalars) [← lowerTerm resolve ctx arg]
  | .natural n => emit (.natural n) []
  | .integer n => emit (.integer n) []
  | .unary .neg arg ann => do
    if let some ⟨literal, _⟩ := IntLiteral.inspect (.unary .neg arg ann) then
      emit (.integer literal.value) []
    else emit (unaryCode _ .neg arg.result.type) [← lowerTerm resolve ctx arg]
  | .pair element first second => do
    let left ← lowerTerm resolve ctx first
    let right ← lowerTerm resolve ctx second
    emit (.exactOp (.pair element)) [left, right]
  | .project element first arg => do
    emit (.exactOp (.project element first)) [← lowerTerm resolve ctx arg]
  | .natToInt arg => do emit (.exactOp .natToInt) [← lowerTerm resolve ctx arg]
  | .variable symbol _ => liftM (ctx.lookup symbol)
  | .scope body => lowerTerm resolve ctx body
  | .ascribe t body => do
    if t = body.result.type then lowerTerm resolve ctx body
    else
      let code ← liftM (widenCode body.result t)
      emit code [← lowerTerm resolve ctx body]
  | .letE symbol rhs body => do
    let x ← writeOutput resolve symbol rhs.result (← lowerTerm resolve ctx rhs)
    lowerTerm resolve ((symbol, x) :: ctx) body
  | .binary op left right _ => do
    if let some value := ExactFold.literalComparison op left right then
      return ← emit (.boolean value) []
    let code ← liftM (binaryCode op left.result.type right.result.type)
    let l ← lowerTerm resolve ctx left
    let r ← lowerTerm resolve ctx right
    emit code [l, r]
  | .branch cond yes no result => do
    -- Two different objects meet without a reference. The result names the
    -- object that the taken arm gives.
    let same := yes.result.reference = no.result.reference
    let t ← liftM (if same then Ty.ofResult result else Ty.ofCore result.type)
    let choice ← lowerTerm resolve ctx cond
    let origin ← active
    let yesStart ← newBlock #[]
    let y ← lowerTerm resolve ctx yes
    let y ← if same then pure y else adapt yes.result t y
    let yesEnd ← active
    let noStart ← newBlock #[]
    let n ← lowerTerm resolve ctx no
    let n ← if same then pure n else adapt no.result t n
    let noEnd ← active
    let joinId ← newBlock #[t]
    finishBlock origin (.branch choice ⟨yesStart, ⟨origin⟩, []⟩ ⟨noStart, ⟨origin⟩, []⟩)
    finishBlock yesEnd (.jump ⟨joinId, ⟨yesEnd⟩, [y]⟩)
    finishBlock noEnd (.jump ⟨joinId, ⟨noEnd⟩, [n]⟩)
    if same then return ⟨joinId, 0⟩ else name result ⟨joinId, 0⟩
  | .pack application witness fields => do
    let .object type := witness.result.type | failure
    let reference ← liftM witness.result.reference
    let applications ← liftM (Core.Typing.indexedFields (fields.map Core.Term.result))
    let ref ← lowerTerm resolve ctx witness
    let refs ← lowerArguments resolve ctx fields
    emit (.pack application type reference applications) (ref :: refs)
  | .unpack witnessSymbol fieldSymbols package body => do
    let .package application := package.result.type | failure
    let ref ← lowerTerm resolve ctx package
    lowerTerm resolve ((← openPackage resolve application ref witnessSymbol fieldSymbols) ++ ctx) body
  | .region label parameters flow body => do
    let types ← carriedTypes parameters
    let (start, []) ← meet label types (← lowerFlow resolve ctx flow) | failure
    lowerTerm resolve (bindBlock start parameters ctx) body

/-- Lower a control-flow region up to its open jumps, in block order. Every
term of the region is lowered once. -/
private def lowerFlow (resolve : Links) (ctx : List (Nat × Ref)) :
    Core.Flow → Builder (List Pending)
  | .jump label arguments => do
    let refs ← lowerArguments resolve ctx arguments
    return [⟨← active, label, refs⟩]
  | .branch cond yes no => do
    let choice ← lowerTerm resolve ctx cond
    let origin ← active
    let yesStart ← newBlock #[]
    let left ← lowerFlow resolve ctx yes
    let noStart ← newBlock #[]
    let right ← lowerFlow resolve ctx no
    finishBlock origin (.branch choice ⟨yesStart, ⟨origin⟩, []⟩ ⟨noStart, ⟨origin⟩, []⟩)
    return left ++ right
  | .letE symbol rhs body => do
    let x ← writeOutput resolve symbol rhs.result (← lowerTerm resolve ctx rhs)
    lowerFlow resolve ((symbol, x) :: ctx) body
  | .join label parameters body rest => do
    let types ← carriedTypes parameters
    let (start, others) ← meet label types (← lowerFlow resolve ctx rest)
    return others ++ (← lowerFlow resolve (bindBlock start parameters ctx) body)
  | .loop label parameters initial _ body => do
    let types ← carriedTypes parameters
    let refs ← lowerArguments resolve ctx initial
    let origin ← active
    let header ← newBlock types
    finishBlock origin (.jump ⟨header, ⟨origin⟩, refs⟩)
    let (again, others) := (← lowerFlow resolve (bindBlock header parameters ctx) body).partition (·.label == label)
    close header types again
    return others

private def lowerArguments (resolve : Links) (ctx : List (Nat × Ref)) :
    List Core.Term → Builder (List Ref)
  | [] => pure []
  | arg :: rest => do
    let ref ← lowerTerm resolve ctx arg
    return ref :: (← lowerArguments resolve ctx rest)
end

private theorem lower_literal_action (lit : Literal) (resolve : Links) (ctx : List (Nat × Ref)) :
    lowerTerm resolve ctx lit.term = emit (lit.opcode .optimization) [] := by
  cases lit <;> rfl

/-- The production builder appends one nullary instruction to the live block
and returns its SSA slot. All preceding blocks and instructions are preserved. -/
def AppendsNullary (term : Core.Term) (code : Opcode .optimization) : Prop :=
  ∀ resolve ctx (prior : Array Draft) (params : Array Ty) (output : Option Core.Output) (prefixOps : Array (Op .optimization)),
    (lowerTerm resolve ctx term).run (prior.push {params, output, ops := prefixOps}) =
      some (⟨prior.size, params.size + prefixOps.size⟩,
        prior.push {params, output, ops := prefixOps.push ⟨code, []⟩})

private theorem emit_live (code : Opcode .optimization) (args : List Ref) (prior : Array Draft)
    (params : Array Ty) {output : Option Core.Output} (prefixOps : Array (Op .optimization)) :
    (emit code args).run (prior.push {params, output, ops := prefixOps}) =
      some (⟨prior.size, params.size + prefixOps.size⟩,
        prior.push {params, output, ops := prefixOps.push ⟨code, args⟩}) := by
  simp [emit, active, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, guard, StateT.pure, liftM, monadLift, MonadLift.monadLift, StateT.lift,
    set, StateT.set, Array.set!, Array.setIfInBounds, Array.set_push]

private theorem appends_nullary {term code}
    (lower : ∀ resolve ctx, lowerTerm resolve ctx term = emit code []) : AppendsNullary term code := by
  intro resolve ctx prior params output prefixOps
  rw [lower resolve ctx]
  exact emit_live _ _ _ _ _

def AppendsLiteral (lit : Literal) : Prop := AppendsNullary lit.term (lit.opcode .optimization)

theorem appends_literal (lit : Literal) : AppendsLiteral lit :=
  appends_nullary (lower_literal_action lit)

theorem appends_real (format : BinaryFloat.Format) (bits : Nat) :
    AppendsNullary (.real format bits) (.real format bits) :=
  appends_nullary (fun _ _ => rfl)

theorem appends_finite_tag (carrier : FiniteSort) (tag : String) :
    AppendsNullary (.finiteTag carrier tag) (.finiteTag carrier tag) :=
  appends_nullary (fun _ _ => rfl)

/-- The name of this opcode is shared by every nominal carrier and Hom fiber.
The opcode itself carries the actual sort and tag. -/
def finiteTagRegistryRow : Lean.Name × String := (``Core.Term.finiteTag, "finite.tag.v1")

/-- Read every Core symbol in order. Missing symbols fail before emission.
The successful instruction contains exactly the resolved SSA references. -/
def AppendsLookup (site : FiniteLookup) (symbols : List Nat) : Prop :=
  ∀ resolve (ctx : List (Nat × Ref)) (prior : Array Draft) (params : Array Ty) (output : Option Core.Output) (prefixOps : Array (Op .optimization)),
    (lowerTerm resolve ctx (.finiteLookup site symbols)).run (prior.push {params, output, ops := prefixOps}) =
      (symbols.mapM (fun sym => ctx.lookup sym)).map fun args =>
        (⟨prior.size, params.size + prefixOps.size⟩,
          prior.push {params, output, ops := prefixOps.push ⟨.lookupTag site, args⟩})

theorem appends_lookup (site : FiniteLookup) (symbols : List Nat) : AppendsLookup site symbols := by
  intro resolve ctx prior params output prefixOps
  change ((do let refs ← liftM (symbols.mapM (fun sym => ctx.lookup sym)); emit (.lookupTag site) refs) : Builder Ref).run _ = _
  cases found : symbols.mapM (fun sym => ctx.lookup sym) with
  | none => rfl
  | some args => exact emit_live _ _ _ _ _

def lookupRegistryRow : Lean.Name × String := (``Core.Term.finiteLookup, "finite.lookup.tag.v1")

private theorem lowerArguments_in_order (resolve : Links) (ctx : List (Nat × Ref))
    (terms : List Core.Term) :
    lowerArguments resolve ctx terms = terms.mapM (lowerTerm resolve ctx) := by
  induction terms with
  | nil => rfl
  | cons arg rest ih => simp [lowerArguments, List.mapM_cons, ih]

/-- Lower two operands left to right. Both operand actions may create
blocks. Only the live exit of the second operand receives the instruction. -/
def AppendsOperands (term left right : Core.Term) (code : Opcode .optimization) : Prop :=
  ∀ resolve ctx blocks,
    (lowerTerm resolve ctx term).run blocks =
      (do let (a, intermediate) ← (lowerTerm resolve ctx left).run blocks
          let (b, after) ← (lowerTerm resolve ctx right).run intermediate
          (emit code [a,b]).run after) ∧
    ∀ a intermediate b (prior : Array Draft) (params : Array Ty) (output : Option Core.Output) (ops : Array (Op .optimization)),
      (lowerTerm resolve ctx left).run blocks = some (a, intermediate) →
      (lowerTerm resolve ctx right).run intermediate = some (b, prior.push {params, output, ops}) →
      (lowerTerm resolve ctx term).run blocks =
        some (⟨prior.size, params.size + ops.size⟩,
          prior.push {params, output, ops := ops.push ⟨code, [a,b]⟩})

private theorem appends_operands {term left right : Core.Term} {code : Opcode .optimization}
    (equation : ∀ resolve ctx, lowerTerm resolve ctx term =
      (do let a ← lowerTerm resolve ctx left
          let b ← lowerTerm resolve ctx right
          emit code [a,b])) : AppendsOperands term left right code := by
  intro resolve ctx blocks
  rw [equation]
  constructor
  · rfl
  · intro a intermediate b prior params output ops first second
    change ((lowerTerm resolve ctx left).run blocks >>= fun (x, state) =>
      (lowerTerm resolve ctx right).run state >>= fun (y, after) =>
        (emit code [x,y]).run after) = _
    rw [first]
    change ((lowerTerm resolve ctx right).run intermediate >>= fun (y, after) =>
      (emit code [a,y]).run after) = _
    rw [second]
    exact emit_live _ _ _ _ _

abbrev AppendsPair (element : PairElem) (left right : Core.Term) :=
  AppendsOperands (.pair element left right) left right (.exactOp (.pair element))

theorem appends_pair (element : PairElem) (left right : Core.Term) : AppendsPair element left right :=
  appends_operands (fun _ _ => rfl)

/-- Lower an operand once and append one operation at its live exit, including
when the operand introduces control flow. -/
def AppendsOperand (term arg : Core.Term) (code : Opcode .optimization) : Prop :=
  ∀ resolve ctx blocks,
    (lowerTerm resolve ctx term).run blocks =
      (do let (ref, after) ← (lowerTerm resolve ctx arg).run blocks
          (emit code [ref]).run after) ∧
    ∀ ref (prior : Array Draft) (params : Array Ty) (output : Option Core.Output) (ops : Array (Op .optimization)),
      (lowerTerm resolve ctx arg).run blocks = some (ref, prior.push {params, output, ops}) →
      (lowerTerm resolve ctx term).run blocks =
        some (⟨prior.size, params.size + ops.size⟩,
          prior.push {params, output, ops := ops.push ⟨code, [ref]⟩})

private theorem appends_operand {term arg : Core.Term} {code : Opcode .optimization}
    (action : ∀ resolve ctx, lowerTerm resolve ctx term = (do emit code [← lowerTerm resolve ctx arg])) :
    AppendsOperand term arg code := by
  intro resolve ctx blocks
  rw [action]
  refine ⟨rfl, ?_⟩
  intro ref prior params output ops lowered
  change ((lowerTerm resolve ctx arg).run blocks >>= fun (r, after) => (emit code [r]).run after) = _
  rw [lowered]
  exact emit_live _ _ _ _ _

/-- Lower an operand once and append one constant at its live exit. The
constant does not read the operand. -/
def AppendsConstant (term arg : Core.Term) (code : Opcode .optimization) : Prop :=
  ∀ resolve ctx blocks,
    (lowerTerm resolve ctx term).run blocks =
      (do let (_, after) ← (lowerTerm resolve ctx arg).run blocks
          (emit code []).run after) ∧
    ∀ ref (prior : Array Draft) (params : Array Ty) (output : Option Core.Output) (ops : Array (Op .optimization)),
      (lowerTerm resolve ctx arg).run blocks = some (ref, prior.push {params, output, ops}) →
      (lowerTerm resolve ctx term).run blocks =
        some (⟨prior.size, params.size + ops.size⟩,
          prior.push {params, output, ops := ops.push ⟨code, []⟩})

private theorem appends_constant {term arg : Core.Term} {code : Opcode .optimization}
    (action : ∀ resolve ctx, lowerTerm resolve ctx term = (do let _ ← lowerTerm resolve ctx arg; emit code [])) :
    AppendsConstant term arg code := by
  intro resolve ctx blocks
  rw [action]
  refine ⟨rfl, ?_⟩
  intro ref prior params output ops lowered
  change ((lowerTerm resolve ctx arg).run blocks >>= fun (_, after) => (emit code []).run after) = _
  rw [lowered]
  exact emit_live _ _ _ _ _

/-- The binary constructor has three routes. Fold an exact comparison of literals,
emit the statically selected opcode after evaluating both operands, or reject. -/
def LowersBinary (op : BinaryOp) (left right : Core.Term) (result : Core.Result) : Prop :=
  let term := Core.Term.binary op left right result
  match ExactFold.literalComparison op left right with
  | some answer => AppendsNullary term (.boolean answer)
  | none =>
    match binaryCode (phase := .optimization) op left.result.type right.result.type with
    | some code => AppendsOperands term left right code
    | none => ∀ resolve ctx blocks, (lowerTerm resolve ctx term).run blocks = none

theorem lowers_binary (op : BinaryOp) (left right : Core.Term) (result : Core.Result) :
    LowersBinary op left right result := by
  unfold LowersBinary
  dsimp only
  cases folded : ExactFold.literalComparison op left right with
  | some answer =>
    intro resolve ctx prior params output ops
    rw [lowerTerm, folded]
    exact emit_live _ _ _ _ _
  | none =>
    cases selected : binaryCode (phase := .optimization) op left.result.type right.result.type with
    | some code =>
      apply appends_operands
      intro resolve ctx
      rw [lowerTerm, folded, selected]
      rfl
    | none =>
      intro resolve ctx blocks
      rw [lowerTerm, folded, selected]
      rfl

/-- The exact operand types. A represented scalar has the same operator, and
`unaryCode` selects its operation from the operand type. A step on an option
or on a result has one type for each type of its parts, and these definitions
take the integer. -/
def unaryType : UnaryOp → VastitasKernel.MidIR.Ty
  | .not => .bool
  | .neg => .int
  | .scalar _ .ofInt => .int
  | .scalar f (.component _) => .complex f
  | .scalar f _ => .real f
  | .absent _ => .unit
  | .present => .int
  | .isPresent | .payload _ => .option .int
  | .emptyVec _ => .unit
  | .length => .vec .int
  | .literal .. => .unit
  | .widen kind => Ty.ofFixed kind
  | .encode _ | .decode _ => .nat
  | .success _ | .failure _ => .int
  | .isSuccess | .successValue .. | .failureValue .. => .result .int .int
  | .fault tag => Ty.ofPure tag.operand
  | .faultTag | .faultPart _ => .ioError
  | .text _ => .unit
  | .byteLength | .scalarLength => .string

def unaryParameter (op : UnaryOp) : Core.Result :=
  ⟨match op with
    | .not => .pure .bool | .neg => .pure .int
    | .scalar f k => Core.scalarOperand f k
    | .absent _ => .pure .unit
    | .present => .pure .int
    | .isPresent | .payload _ => .pure (.option .int)
    | .emptyVec _ => .pure .unit
    | .length => .pure (.vec .int)
    | .literal .. => .pure .unit
    | .widen kind => .pure (.fixed kind)
    | .encode _ => .pure .nat
    | .decode kind => .pure (.code kind)
    | .success _ | .failure _ => .pure .int
    | .isSuccess | .successValue .. | .failureValue .. => .pure (.result .int .int)
    | .fault tag => .pure tag.operand
    | .faultTag | .faultPart _ => .pure .ioError
    | .text _ => .pure .unit
    | .byteLength | .scalarLength => .pure .string, none⟩

def unaryOutput : UnaryOp → Ty
  | .scalar f k => RealOp.result f (.scalar k)
  | .absent payload => .option (Ty.ofPure payload)
  | .present => .option .int
  | .isPresent => .bool
  | .payload type => Ty.ofPure type
  | .emptyVec element => .vec element
  | .length => .nat
  | .literal kind _ => Ty.ofFixed kind
  | .widen _ => .int
  | .success error => .result .int (Ty.ofPure error)
  | .failure value => .result (Ty.ofPure value) .int
  | .isSuccess => .bool
  | .successValue value _ => Ty.ofPure value
  | .failureValue _ error => Ty.ofPure error
  | .fault _ => .ioError
  | .faultTag => .nat
  | .faultPart part => Ty.ofPure part.type
  | .text _ => .string
  | .byteLength | .scalarLength => .nat
  | op => unaryType op

def unaryResult : UnaryOp → Core.Result
  | .scalar f k => ⟨Core.scalarResult f k, none⟩
  | .absent payload => ⟨.pure (.option payload), none⟩
  | .present => ⟨.pure (.option .int), none⟩
  | .isPresent => ⟨.pure .bool, none⟩
  | .payload type => ⟨.pure type, none⟩
  | .emptyVec element => ⟨.pure (.vec element), none⟩
  | .length => ⟨.pure .nat, none⟩
  | .literal kind _ => ⟨.pure (.fixed kind), none⟩
  | .widen _ => ⟨.pure .int, none⟩
  | .encode kind => ⟨.pure (.code kind), none⟩
  | .decode _ => ⟨.pure .nat, none⟩
  | .success error => ⟨.pure (.result .int error), none⟩
  | .failure value => ⟨.pure (.result value .int), none⟩
  | .isSuccess => ⟨.pure .bool, none⟩
  | .successValue value _ => ⟨.pure value, none⟩
  | .failureValue _ error => ⟨.pure error, none⟩
  | .fault _ => ⟨.pure .ioError, none⟩
  | .faultTag => ⟨.pure .nat, none⟩
  | .faultPart part => ⟨.pure part.type, none⟩
  | .text _ => ⟨.pure .string, none⟩
  | .byteLength | .scalarLength => ⟨.pure .nat, none⟩
  | op => unaryParameter op

/-- `None` and the read of a payload name the payload type, and the steps on
a result name the types of its parts. The statements
about a function with one parameter take the integer, as for the other steps
on an option. They are about a step that is one instruction on its operand,
which a literal of an integer type of a fixed width, `int(x)` of a value of
such a type with a sign, the two steps on an error type of one number, a
constructor of `IOError` without a part and a string literal are not. -/
def unaryCanonical : UnaryOp → Bool
  | .absent payload | .payload payload => payload == .int
  | .literal .. | .encode _ | .decode _ | .text _ => false
  | .widen kind => !kind.signed
  | .fault tag => tag.part?.isSome
  | .success type | .failure type => type == .int
  | .successValue value error | .failureValue value error => value == .int && error == .int
  | _ => true

/-- A unary step that is one instruction on its operand. A literal of an
integer type of a fixed width is a constant after its operand. `int(x)` of a
value of such a type with a sign appends no instruction, and neither do the
two steps on an error type of one number. A constructor of `IOError` without
a part is a constant after its operand, and so is a string literal. -/
def unaryInstruction : UnaryOp → Bool
  | .literal .. | .encode _ | .decode _ | .text _ => false
  | .widen kind => !kind.signed
  | .fault tag => tag.part?.isSome
  | _ => true

/-- Boolean negation always lowers its operand. Integer negation has an
additional path for an exact signed literal with the required Core result. -/
def LowersUnary (op : UnaryOp) (arg : Core.Term) (result : Core.Result) : Prop :=
  match op with
  | .scalar f k => AppendsOperand (.unary op arg result) arg (.realOp f (.scalar k))
  | .absent _ | .present | .isPresent | .payload _ | .emptyVec _ | .length
  | .success _ | .failure _ | .isSuccess | .successValue .. | .failureValue .. | .faultTag | .faultPart _
  | .byteLength | .scalarLength =>
    AppendsOperand (.unary op arg result) arg (unaryCode _ op arg.result.type)
  | .text value => AppendsConstant (.unary op arg result) arg (.text value)
  | .fault tag =>
    match tag.part? with
    | some _ => AppendsOperand (.unary op arg result) arg (.exactOp (.fault tag))
    | none => AppendsConstant (.unary op arg result) arg (.exactOp (.fault tag))
  | .literal kind value => AppendsConstant (.unary op arg result) arg (fixedConstant kind value)
  | .widen kind =>
    if kind.signed then ∀ resolve ctx, lowerTerm resolve ctx (.unary op arg result) = lowerTerm resolve ctx arg
    else AppendsOperand (.unary op arg result) arg (.exactOp .natToInt)
  | .encode _ | .decode _ => ∀ resolve ctx, lowerTerm resolve ctx (.unary op arg result) = lowerTerm resolve ctx arg
  | .not => AppendsOperand (.unary .not arg result) arg .boolNot
  | .neg =>
    match IntLiteral.inspect (.unary .neg arg result) with
    | some ⟨lit, _⟩ => AppendsNullary (.unary .neg arg result) (.integer lit.value)
    | none => AppendsOperand (.unary .neg arg result) arg (unaryCode _ .neg arg.result.type)

theorem lowers_unary (op : UnaryOp) (arg : Core.Term) (result : Core.Result) : LowersUnary op arg result := by
  cases op with
  | scalar f k => exact appends_operand (fun _ _ => rfl)
  | not => exact appends_operand (fun _ _ => rfl)
  | absent payload => exact appends_operand (fun _ _ => rfl)
  | present => exact appends_operand (fun _ _ => rfl)
  | isPresent => exact appends_operand (fun _ _ => rfl)
  | payload type => exact appends_operand (fun _ _ => rfl)
  | emptyVec element => exact appends_operand (fun _ _ => rfl)
  | length => exact appends_operand (fun _ _ => rfl)
  | success error => exact appends_operand (fun _ _ => rfl)
  | failure value => exact appends_operand (fun _ _ => rfl)
  | isSuccess => exact appends_operand (fun _ _ => rfl)
  | successValue value error => exact appends_operand (fun _ _ => rfl)
  | failureValue value error => exact appends_operand (fun _ _ => rfl)
  | fault tag =>
    cases tag with
    | unexpectedEof | invalidInteger | outOfRange => exact appends_constant (fun _ _ => rfl)
    | _ => exact appends_operand (fun _ _ => rfl)
  | faultTag => exact appends_operand (fun _ _ => rfl)
  | faultPart part => exact appends_operand (fun _ _ => rfl)
  | text value => exact appends_constant (fun _ _ => rfl)
  | byteLength => exact appends_operand (fun _ _ => rfl)
  | scalarLength => exact appends_operand (fun _ _ => rfl)
  | literal kind value => exact appends_constant (fun _ _ => rfl)
  | widen kind =>
    simp only [LowersUnary]
    split
    next signed =>
      intro resolve ctx
      rw [lowerTerm]
      simp only [signed, ↓reduceIte]
    next unsigned =>
      apply appends_operand
      intro resolve ctx
      rw [lowerTerm]
      simp only [unsigned, Bool.false_eq_true, ↓reduceIte]
  | encode kind => exact fun _ _ => by rw [lowerTerm]
  | decode kind => exact fun _ _ => by rw [lowerTerm]
  | neg =>
    unfold LowersUnary
    cases literal : IntLiteral.inspect (.unary .neg arg result) with
    | none =>
      apply appends_operand
      intro resolve ctx
      rw [lowerTerm]
      simp only [literal]
    | some witness =>
      obtain ⟨lit, _⟩ := witness
      apply appends_nullary
      intro resolve ctx
      rw [lowerTerm]
      simp only [literal]

/-- Project a field from the actual operand reference, preserving the element
type and the field selector when that operand introduces a join. -/
def AppendsProjection (element : PairElem) (first : Bool) (arg : Core.Term) : Prop :=
  AppendsOperand (.project element first arg) arg (.exactOp (.project element first))

theorem appends_projection (element : PairElem) (first : Bool) (arg : Core.Term) :
    AppendsProjection element first arg :=
  appends_operand (fun _ _ => rfl)

/-- The conversion evaluates its operand once, threading any blocks it
introduces. On a live exit it appends one instruction using the returned
reference. If lowering the operand fails, the entire action fails. -/
def AppendsNatToInt (arg : Core.Term) : Prop := AppendsOperand (.natToInt arg) arg (.exactOp .natToInt)

theorem appends_nat_to_int (arg : Core.Term) : AppendsNatToInt arg := appends_operand (fun _ _ => rfl)

def natToIntRegistryRow : Lean.Name × String := (``Core.Term.natToInt, "nat_to_int.v1")

/-- The call checks its resolved result and then threads the builder through
each actual argument in source order, including any blocks they introduce. An
object result takes the reference of its annotation. -/
def LowersStaticCall (id : Nat) (terms : List Core.Term) (annotation : Core.Result) : Prop :=
  ∀ resolve ctx, lowerTerm resolve ctx (.call id terms [] annotation) = (do
    let target ← liftM (resolve id)
    guard (Ty.ofCore annotation.type == some target.result)
    let refs ← terms.mapM (lowerTerm resolve ctx)
    name annotation (← emit (.call target) refs))

theorem lowers_static_call (id : Nat) (terms : List Core.Term) (annotation : Core.Result) :
    LowersStaticCall id terms annotation := by
  intro resolve ctx
  simp only [lowerTerm, lowerArguments_in_order]

/-- A call with object arguments evaluates them in the same order. Views then
give each object the implementation domain that its parameter admits, and the
instruction keeps the substitution of the callee's references. -/
def LowersObjectCall (id : Nat) (terms : List Core.Term) (pair : Indexed.ObjectRef × Indexed.ObjectRef)
    (rest : List (Indexed.ObjectRef × Indexed.ObjectRef)) (annotation : Core.Result) : Prop :=
  ∀ resolve ctx, lowerTerm resolve ctx (.call id terms (pair :: rest) annotation) = (do
    let target ← liftM (resolve id)
    let code := Opcode.callWith target (pair :: rest)
    guard (Ty.ofCore annotation.type == some code.result)
    let refs ← terms.mapM (lowerTerm resolve ctx)
    let refs ← adaptAll terms code.operands refs
    name annotation (← emit code refs))

theorem lowers_object_call (id : Nat) (terms : List Core.Term) (pair : Indexed.ObjectRef × Indexed.ObjectRef)
    (rest : List (Indexed.ObjectRef × Indexed.ObjectRef)) (annotation : Core.Result) :
    LowersObjectCall id terms pair rest annotation := by
  intro resolve ctx
  simp only [lowerTerm, lowerArguments_in_order]

/-- A package takes its witness and then its fields, in order. The instruction
names the object that the witness names. -/
def PacksPackage (application : Application) (witness : Core.Term) (fields : List Core.Term) : Prop :=
  ∀ resolve ctx type reference applications, witness.result = ⟨.object type, some reference⟩ →
    Core.Typing.indexedFields (fields.map Core.Term.result) = some applications →
    lowerTerm resolve ctx (.pack application witness fields) = (do
      let ref ← lowerTerm resolve ctx witness
      let refs ← fields.mapM (lowerTerm resolve ctx)
      emit (.pack application type reference applications) (ref :: refs))

theorem packs_package (application : Application) (witness : Core.Term) (fields : List Core.Term) :
    PacksPackage application witness fields := by
  intro resolve ctx type reference applications named typed
  have lift {α : Type} (x : α) : (liftM (some x) : Builder α) = pure x := rfl
  simp only [lowerTerm, named, typed, lift, pure_bind, lowerArguments_in_order]

/-- An unpack lowers the package once. Its witness and its fields come from
that one reference, and the body reads them under their own symbols. -/
def OpensPackage (witness : Nat) (fields : List Nat) (package body : Core.Term) : Prop :=
  ∀ resolve ctx application, package.result.type = .package application →
    lowerTerm resolve ctx (.unpack witness fields package body) = (do
      let ref ← lowerTerm resolve ctx package
      let opened ← openPackage resolve application ref witness fields
      lowerTerm resolve (opened ++ ctx) body)

theorem opens_package (witness : Nat) (fields : List Nat) (package body : Core.Term) :
    OpensPackage witness fields package body := by
  intro resolve ctx application typed
  simp only [lowerTerm, typed]

private theorem adapt_int (result : Core.Result) (ref : Ref) : adapt result .int ref = pure ref := by
  unfold adapt
  split
  · rename_i impossible; cases impossible
  · rfl

private theorem name_plain {annotation : Core.Result} (plain : annotation.reference = none) (ref : Ref) :
    name annotation ref = pure ref := by
  obtain ⟨type, reference⟩ := annotation
  cases plain
  cases type <;> rfl

/-- After argument evaluation, the call appends the exact target and ordered
references to the current live block and returns their instruction's slot. -/
def AppendsStaticCall (id : Nat) (terms : List Core.Term) (annotation : Core.Result) : Prop :=
  ∀ (resolve : Links) ctx target blocks refs (prior : Array Draft) (params : Array Ty) (output : Option Core.Output)
    (prefixOps : Array (Op .optimization)), resolve id = some target →
    (annotation.reference.isNone && Ty.ofCore annotation.type == some target.result) = true →
    (terms.mapM (lowerTerm resolve ctx)).run blocks = some (refs, prior.push {params, output, ops := prefixOps}) →
    (lowerTerm resolve ctx (.call id terms [] annotation)).run blocks =
      some (⟨prior.size, params.size + prefixOps.size⟩,
        prior.push {params, output, ops := prefixOps.push ⟨.call target, refs⟩})

theorem appends_static_call (id : Nat) (terms : List Core.Term) (annotation : Core.Result) :
    AppendsStaticCall id terms annotation := by
  intro resolve ctx target blocks refs prior params output prefixOps found fits args
  obtain ⟨plain, fits⟩ := Bool.and_eq_true_iff.mp fits
  rw [lowers_static_call id terms annotation resolve ctx]
  simp only [found, fits, name_plain (Option.isNone_iff_eq_none.mp plain), StateT.run, bind, StateT.bind, liftM,
    monadLift, MonadLift.monadLift, StateT.lift, Option.bind_some, guard, pure, StateT.pure,
    ↓reduceIte] at *
  rw [args]
  have live := emit_live (.call target) refs prior params (output := output) prefixOps
  simp only [StateT.run] at live
  simp only [Option.bind_some, live]

/-- Missing targets and conflicting result annotations reject at the call site
before lowering any argument. -/
def RejectsStaticCall (id : Nat) (terms : List Core.Term) (substitution : List (Indexed.ObjectRef × Indexed.ObjectRef))
    (annotation : Core.Result) : Prop :=
  ∀ (resolve : Links) ctx blocks, (resolve id).all (fun target =>
      !(Ty.ofCore annotation.type == some (callCode (phase := .optimization) target substitution).result)) →
    (lowerTerm resolve ctx (.call id terms substitution annotation)).run blocks = none

theorem rejects_static_call (id : Nat) (terms : List Core.Term) (substitution : List (Indexed.ObjectRef × Indexed.ObjectRef))
    (annotation : Core.Result) : RejectsStaticCall id terms substitution annotation := by
  intro resolve ctx blocks invalid
  cases found : resolve id with
  | none =>
    cases substitution <;> simp [lowerTerm, found, StateT.run, bind, StateT.bind, liftM, monadLift,
      MonadLift.monadLift, StateT.lift]
  | some target =>
    rw [found, Option.all_some, Bool.not_eq_true'] at invalid
    cases substitution with
    | nil =>
      have rejected : Ty.ofCore annotation.type ≠ some target.result := by
        simpa [callCode, Opcode.result] using invalid
      simp [lowerTerm, found, rejected, StateT.run, bind, StateT.bind, liftM, monadLift,
        MonadLift.monadLift, StateT.lift, guard, failure, StateT.failure]
    | cons pair rest =>
      have rejected : Ty.ofCore annotation.type ≠
          some (Opcode.callWith (p := .optimization) target (pair :: rest)).result := by
        simpa [callCode] using invalid
      simp [lowerTerm, found, rejected, StateT.run, bind, StateT.bind, liftM, monadLift,
        MonadLift.monadLift, StateT.lift, guard, failure, StateT.failure]

def staticCallRegistryRow : Lean.Name × String := (``Core.Term.call, "static.call.v1")

/-- A primitive checks that its result and operands have MidIR types and then
threads the builder through each argument in source order, including any
blocks they introduce. -/
def LowersPrimitive (declaration : Indexed.DeclId) (terms : List Core.Term) (annotation : Core.Result) : Prop :=
  ∀ resolve ctx, lowerTerm resolve ctx (.primitive declaration terms annotation) = (do
    let type ← liftM (Ty.ofResult annotation)
    let operands ← liftM (terms.mapM fun argument => Ty.ofResult argument.result)
    let refs ← terms.mapM (lowerTerm resolve ctx)
    emit (.primitive declaration operands type) refs)

theorem lowers_primitive (declaration : Indexed.DeclId) (terms : List Core.Term) (annotation : Core.Result) :
    LowersPrimitive declaration terms annotation := by
  intro resolve ctx
  simp only [lowerTerm, lowerArguments_in_order]

/-- After argument evaluation, the primitive appends one instruction with the
declared identifier, the operand types and the ordered references to the
current live block and returns its slot. -/
def AppendsPrimitive (declaration : Indexed.DeclId) (terms : List Core.Term) (annotation : Core.Result) : Prop :=
  ∀ resolve ctx type operands blocks refs (prior : Array Draft) (params : Array Ty) (output : Option Core.Output)
    (prefixOps : Array (Op .optimization)), Ty.ofResult annotation = some type →
    terms.mapM (fun argument => Ty.ofResult argument.result) = some operands →
    (terms.mapM (lowerTerm resolve ctx)).run blocks = some (refs, prior.push {params, output, ops := prefixOps}) →
    (lowerTerm resolve ctx (.primitive declaration terms annotation)).run blocks =
      some (⟨prior.size, params.size + prefixOps.size⟩,
        prior.push {params, output, ops := prefixOps.push ⟨.primitive declaration operands type, refs⟩})

theorem appends_primitive (declaration : Indexed.DeclId) (terms : List Core.Term) (annotation : Core.Result) :
    AppendsPrimitive declaration terms annotation := by
  intro resolve ctx type operands blocks refs prior params output prefixOps result inputs args
  rw [lowers_primitive declaration terms annotation resolve ctx]
  simp only [result, inputs, StateT.run, bind, StateT.bind, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, Option.bind_some, pure] at *
  rw [args]
  exact emit_live _ _ _ _ _

/-- A result or an argument whose reference does not fit its type rejects at
the call site before lowering any argument. Checked Core has no such term
(`Ty.ofResult_valid`). -/
def RejectsPrimitive (declaration : Indexed.DeclId) (terms : List Core.Term) (annotation : Core.Result) : Prop :=
  ∀ resolve ctx blocks, (Ty.ofResult annotation = none ∨
    terms.mapM (fun argument => Ty.ofResult argument.result) = none) →
    (lowerTerm resolve ctx (.primitive declaration terms annotation)).run blocks = none

theorem rejects_primitive (declaration : Indexed.DeclId) (terms : List Core.Term) (annotation : Core.Result) :
    RejectsPrimitive declaration terms annotation := by
  intro resolve ctx blocks invalid
  rw [lowers_primitive declaration terms annotation resolve ctx]
  cases result : Ty.ofResult annotation <;>
    cases inputs : terms.mapM (fun argument => Ty.ofResult argument.result) <;>
    simp_all [StateT.run, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift]

def primitiveRegistryRow : Lean.Name × String := (``Core.Term.primitive, "indexed.primitive.v1")

/-- Variables reuse the defining SSA reference in every builder state. An
unbound symbol fails before changing any block. -/
def ReadsVariable (symbol : Nat) (result : Core.Result) : Prop :=
  ∀ resolve (ctx : List (Nat × Ref)) blocks,
    (lowerTerm resolve ctx (.variable symbol result)).run blocks =
      (ctx.lookup symbol).map fun ref => (ref, blocks)

theorem reads_variable (symbol : Nat) (result : Core.Result) : ReadsVariable symbol result := by
  intro resolve ctx blocks
  cases found : ctx.lookup symbol <;> simp [lowerTerm, found, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, StateT.run]

/-- A lexical scope forwards the entire child action, including failure and
changes to the active block inside the child. -/
def ForwardsScope (body : Core.Term) : Prop :=
  ∀ resolve ctx, lowerTerm resolve ctx (.scope body) = lowerTerm resolve ctx body

theorem forwards_scope (body : Core.Term) : ForwardsScope body := fun _ _ => rfl

/-- Ascription forwards a child of the exact Core type. An object can have a
wider implementation domain instead, which one view adds to the lowered child.
Every other pair of types rejects before the child. -/
def ChecksAscription (annotation : Core.DataType) (body : Core.Term) : Prop :=
  ∀ resolve ctx blocks, (lowerTerm resolve ctx (.ascribe annotation body)).run blocks =
    if annotation = body.result.type then (lowerTerm resolve ctx body).run blocks
    else (widenCode body.result annotation).bind fun code =>
      (do emit code [← lowerTerm resolve ctx body]).run blocks

theorem checks_ascription (annotation : Core.DataType) (body : Core.Term) :
    ChecksAscription annotation body := by
  intro resolve ctx blocks
  by_cases h : annotation = body.result.type
  · simp [lowerTerm, h]
  · cases wide : widenCode (phase := .optimization) body.result annotation <;>
      simp [lowerTerm, h, wide, liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run, bind, StateT.bind]

private theorem active_push (pre : Array Draft) (last : Draft) :
    active.run (pre.push last) = some (pre.size, pre.push last) := by
  simp [active, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, guard, StateT.pure]

private theorem runBind {α β : Type} (a : Builder α) (b : α → Builder β) (blocks : Array Draft) :
    (a >>= b).run blocks = ((a.run blocks).bind fun (v, state) => (b v).run state) := rfl

private theorem runNew (params : Array Ty) (blocks : Array Draft) :
    (newBlock params).run blocks = some (blocks.size, blocks.push {params}) := rfl

private theorem runPure {α : Type} (a : α) (blocks : Array Draft) :
    (pure a : Builder α).run blocks = some (a, blocks) := rfl

private theorem runLift {α : Type} (x : Option α) (blocks : Array Draft) :
    (liftM x : Builder α).run blocks = x.map (fun v => (v, blocks)) := by cases x <;> rfl

/-- The blocks after an output of `ref`: the live block `last` jumps to the
block of the output. -/
private def written (prior : Array Draft) (last : Draft) (ref : Ref) (type : Ty) (output : Core.Output) :
    Array Draft :=
  (prior.push {last with terminator := some (.jump ⟨prior.size + 1, ⟨prior.size⟩, [ref]⟩)}).push
    {params := #[type], output := some output}

private theorem writes_output {links : Links} {symbol label} {result : Core.Result} {type ref}
    {prior : Array Draft} {last : Draft} (found : links.output symbol = some label)
    (typed : Ty.ofResult result = some type) (live : last.terminator = none) :
    (writeOutput links symbol result ref).run (prior.push last) =
      some (⟨prior.size + 1, 0⟩, written prior last ref type ⟨symbol, label⟩) := by
  simp only [writeOutput, found, runBind, runLift, typed, Option.map_some, Option.bind_some, active_push]
  simp [finishBlock, written, live, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, pure, StateT.pure, liftM, monadLift, MonadLift.monadLift, StateT.lift, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, Array.set!, Array.setIfInBounds, Array.set_push, guard]

/-- The initializer is lowered once. Without an output, its reference and the
updated blocks pass to the body. For an output, the live block ends with a jump
to a block of its own, and the body reads the parameter of that block. Failure
of either action propagates. -/
def BindsLet (symbol : Nat) (rhs body : Core.Term) : Prop :=
  ∀ resolve ctx blocks,
    (resolve.output symbol = none →
      (lowerTerm resolve ctx (.letE symbol rhs body)).run blocks =
        (do let (ref, after) ← (lowerTerm resolve ctx rhs).run blocks
            (lowerTerm resolve ((symbol, ref) :: ctx) body).run after)) ∧
    ∀ label type ref (prior : Array Draft) (last : Draft), resolve.output symbol = some label →
      Ty.ofResult rhs.result = some type → last.terminator = none →
      (lowerTerm resolve ctx rhs).run blocks = some (ref, prior.push last) →
      (lowerTerm resolve ctx (.letE symbol rhs body)).run blocks =
        (lowerTerm resolve ((symbol, ⟨prior.size + 1, 0⟩) :: ctx) body).run (written prior last ref type ⟨symbol, label⟩)

theorem binds_let (symbol : Nat) (rhs body : Core.Term) : BindsLet symbol rhs body := by
  intro resolve ctx blocks
  refine ⟨fun silent => ?_, fun label type ref prior last found typed live lowered => ?_⟩
  · rw [lowerTerm]
    simp [writeOutput, silent, StateT.run, bind, StateT.bind, pure, StateT.pure]
  · rw [lowerTerm]
    simp only [runBind, lowered, Option.bind_some, writes_output found typed live]

/-- Each child may end in a different block from the one where it started.
The branch uses those actual exits as predecessors and forwards their result
references to the single typed join parameter. Both arms of a plain type, and
two arms with the same object, have equal references. -/
def JoinsBranches (condition yes no : Core.Term) (result : Core.Result) : Prop :=
  ∀ resolve ctx blocks type choice y n
      (cPrefix yPrefix nPrefix : Array Draft) (cLast yLast nLast : Draft),
    yes.result.reference = no.result.reference → Ty.ofResult result = some type →
    (lowerTerm resolve ctx condition).run blocks = some (choice, cPrefix.push cLast) →
    (lowerTerm resolve ctx yes).run ((cPrefix.push cLast).push {params := #[]}) = some (y, yPrefix.push yLast) →
    (lowerTerm resolve ctx no).run ((yPrefix.push yLast).push {params := #[]}) = some (n, nPrefix.push nLast) →
    let joinId := nPrefix.size + 1
    (lowerTerm resolve ctx (.branch condition yes no result)).run blocks =
      (do finishBlock cPrefix.size (.branch choice
            ⟨cPrefix.size + 1, ⟨cPrefix.size⟩, []⟩ ⟨yPrefix.size + 1, ⟨cPrefix.size⟩, []⟩)
          finishBlock yPrefix.size (.jump ⟨joinId, ⟨yPrefix.size⟩, [y]⟩)
          finishBlock nPrefix.size (.jump ⟨joinId, ⟨nPrefix.size⟩, [n]⟩)
          pure (⟨joinId, 0⟩ : Ref)).run ((nPrefix.push nLast).push {params := #[type]})

theorem joins_branches (condition yes no : Core.Term) (result : Core.Result) :
    JoinsBranches condition yes no result := by
  intro resolve ctx blocks type choice y n cp yp np cl yl nl same htype hc hy hn
  dsimp only
  rw [lowerTerm]
  simp only [same, ↓reduceIte, runBind, runLift, runPure, htype, Option.map_some, Option.bind_some, hc, hy, hn,
    active_push, runNew, Array.size_push]

/-- Both arm actions must compile even for a statically known condition. A
failure before the join is propagated without a partial function. An arm with
its own object ends with the view that hides the reference. -/
def ChecksBothArms (condition yes no : Core.Term) (result : Core.Result) : Prop :=
  ∀ resolve ctx blocks type choice (cp : Array Draft) (cl : Draft),
    (if yes.result.reference = no.result.reference then Ty.ofResult result else Ty.ofCore result.type) = some type →
    (lowerTerm resolve ctx condition).run blocks = some (choice, cp.push cl) →
    let yesBlocks := (cp.push cl).push {params := #[]}
    let whole := (lowerTerm resolve ctx (.branch condition yes no result)).run blocks
    ((lowerTerm resolve ctx yes).run yesBlocks = none → whole = none) ∧
    ∀ y (yp : Array Draft) (yl : Draft),
      (do let y ← lowerTerm resolve ctx yes
          if yes.result.reference = no.result.reference then pure y else adapt yes.result type y : Builder Ref).run
        yesBlocks = some (y, yp.push yl) →
      (lowerTerm resolve ctx no).run ((yp.push yl).push {params := #[]}) = none → whole = none

theorem checks_both_arms (condition yes no : Core.Term) (result : Core.Result) :
    ChecksBothArms condition yes no result := by
  intro resolve ctx blocks type choice cp cl htype hc
  dsimp only
  constructor
  · intro hy
    rw [lowerTerm]
    simp only [runBind, runLift, htype, Option.map_some, Option.bind_some, hc, active_push, runNew, hy, Option.bind_none]
  · intro y yp yl hy hn
    rw [lowerTerm]
    simp only [runBind, runLift, htype, Option.map_some, Option.bind_some, hc, active_push, runNew]
    rw [runBind] at hy
    cases lowered : (lowerTerm resolve ctx yes).run ((cp.push cl).push {params := #[]}) with
    | none => rfl
    | some arm =>
      obtain ⟨z, state⟩ := arm
      rw [lowered] at hy
      by_cases same : yes.result.reference = no.result.reference
      · simp only [same, ↓reduceIte, runPure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        simp only [same, ↓reduceIte, runBind, runPure, Option.bind_some, active_push, runNew, hn, Option.bind_none]
      · simp only [same, ↓reduceIte, Option.bind_some] at hy
        simp only [same, ↓reduceIte, runBind, hy, Option.bind_some, active_push, runNew, hn, Option.bind_none]

/-- A region lowers its flow once. Every jump that is still open enters the
block of the exit label, whose parameters are the values that the region
defines. The body follows with these parameters in scope. -/
def OpensRegion (label : Nat) (parameters : List Core.Parameter) (flow : Core.Flow) (body : Core.Term) : Prop :=
  ∀ resolve ctx, lowerTerm resolve ctx (.region label parameters flow body) =
    (do let types ← carriedTypes parameters
        let (start, []) ← meet label types (← lowerFlow resolve ctx flow) | failure
        lowerTerm resolve (bindBlock start parameters ctx) body)

theorem opens_region (label : Nat) (parameters : List Core.Parameter) (flow : Core.Flow) (body : Core.Term) :
    OpensRegion label parameters flow body := fun _ _ => rfl

/-- A jump evaluates its values in order and stays open at the live block. -/
def LeavesJump (label : Nat) (arguments : List Core.Term) : Prop :=
  ∀ resolve ctx blocks, (lowerFlow resolve ctx (.jump label arguments)).run blocks =
    (do let (refs, after) ← (lowerArguments resolve ctx arguments).run blocks
        let (block, after) ← active.run after
        return ([⟨block, label, refs⟩], after))

theorem leaves_jump (label : Nat) (arguments : List Core.Term) : LeavesJump label arguments :=
  fun _ _ _ => rfl

/-- Both arms are lowered, each once, and the open jumps of both remain. -/
def SplitsFlow (condition : Core.Term) (yes no : Core.Flow) : Prop :=
  ∀ resolve ctx, lowerFlow resolve ctx (.branch condition yes no) =
    (do let choice ← lowerTerm resolve ctx condition
        let origin ← active
        let yesStart ← newBlock #[]
        let left ← lowerFlow resolve ctx yes
        let noStart ← newBlock #[]
        let right ← lowerFlow resolve ctx no
        finishBlock origin (.branch choice ⟨yesStart, ⟨origin⟩, []⟩ ⟨noStart, ⟨origin⟩, []⟩)
        return left ++ right)

theorem splits_flow (condition : Core.Term) (yes no : Core.Flow) : SplitsFlow condition yes no :=
  fun _ _ => rfl

/-- The rest of a flow uses the reference of the initializer, or the parameter
of the block of an output. -/
def BindsFlow (symbol : Nat) (rhs : Core.Term) (body : Core.Flow) : Prop :=
  ∀ resolve ctx blocks,
    (resolve.output symbol = none →
      (lowerFlow resolve ctx (.letE symbol rhs body)).run blocks =
        (do let (ref, after) ← (lowerTerm resolve ctx rhs).run blocks
            (lowerFlow resolve ((symbol, ref) :: ctx) body).run after)) ∧
    ∀ label type ref (prior : Array Draft) (last : Draft), resolve.output symbol = some label →
      Ty.ofResult rhs.result = some type → last.terminator = none →
      (lowerTerm resolve ctx rhs).run blocks = some (ref, prior.push last) →
      (lowerFlow resolve ctx (.letE symbol rhs body)).run blocks =
        (lowerFlow resolve ((symbol, ⟨prior.size + 1, 0⟩) :: ctx) body).run (written prior last ref type ⟨symbol, label⟩)

theorem binds_flow (symbol : Nat) (rhs : Core.Term) (body : Core.Flow) : BindsFlow symbol rhs body := by
  intro resolve ctx blocks
  refine ⟨fun silent => ?_, fun label type ref prior last found typed live lowered => ?_⟩
  · rw [lowerFlow]
    simp [writeOutput, silent, StateT.run, bind, StateT.bind, pure, StateT.pure]
  · rw [lowerFlow]
    simp only [runBind, lowered, Option.bind_some, writes_output found typed live]

/-- The open jumps to the label of a join enter one block. The other jumps stay
open, and the continuation is lowered once. -/
def MeetsJoin (label : Nat) (parameters : List Core.Parameter) (body rest : Core.Flow) : Prop :=
  ∀ resolve ctx, lowerFlow resolve ctx (.join label parameters body rest) =
    (do let types ← carriedTypes parameters
        let (start, others) ← meet label types (← lowerFlow resolve ctx rest)
        return others ++ (← lowerFlow resolve (bindBlock start parameters ctx) body))

theorem meets_join (label : Nat) (parameters : List Core.Parameter) (body rest : Core.Flow) :
    MeetsJoin label parameters body rest := fun _ _ => rfl

/-- The initial values enter the header block, whose parameters are the
variables of the loop. The body is lowered once. Its jumps to the label return
to the header through one latch, and the others leave the loop. The rank is
evidence for the type audit and does not reach the lowering. -/
def RepeatsLoop (label : Nat) (parameters : List Core.Parameter) (initial : List Core.Term)
    (rank : List Core.Measure) (body : Core.Flow) : Prop :=
  ∀ resolve ctx, lowerFlow resolve ctx (.loop label parameters initial rank body) =
    (do let types ← carriedTypes parameters
        let refs ← lowerArguments resolve ctx initial
        let origin ← active
        let header ← newBlock types
        finishBlock origin (.jump ⟨header, ⟨origin⟩, refs⟩)
        let (again, others) := (← lowerFlow resolve (bindBlock header parameters ctx) body).partition (·.label == label)
        close header types again
        return others)

theorem repeats_loop (label : Nat) (parameters : List Core.Parameter) (initial : List Core.Term)
    (rank : List Core.Measure) (body : Core.Flow) : RepeatsLoop label parameters initial rank body :=
  fun _ _ => rfl

/-- Structural lowering of one exact body. Acceptance of a source module and
its family identities belongs to the checked request adapter in MidIR.Checked. -/
def lowerLinkedFunction (env : Environment) (origin : FunctionSource.Compiler.Key)
    (f : Core.Function) (resolve : Links) : Option (Function .optimization) := do
  let params ← f.parameters.mapM fun param => Ty.ofResult param.result
  let result ← Ty.ofCore f.returnType
  let folded := if params.isEmpty && result == .int then ExactFold.integer f.body else none
  let blocks : Array (Block .optimization) ← match folded with
    | some ⟨n, _⟩ => pure #[(IntLiteral.integer n).block .optimization]
    | none => do
      let ctx := f.parameters.zipIdx.map fun (param, i) => (param.symbol, ⟨0, i⟩)
      let (value, drafts) ← (do adapt f.body.result result (← lowerTerm resolve ctx f.body)).run
        #[{ params := params.toArray }]
      let last := drafts.size - 1
      let (_, drafts) ← (finishBlock last (.ret ⟨last⟩ value)).run drafts
      drafts.mapM fun d => do return ⟨d.params, d.ops, ← d.terminator⟩
  let out : Function .optimization := {
    id := ⟨f.definition⟩, coreId := f.id, specialization := origin
    params := params.toArray, result, blocks }
  guard (validFunction env out)
  return out

/-- An observed entry cannot fold away its bindings. Each output has its own
block, whose first parameter is the value to write. In a loop, the program
enters this block once for each time that the statement runs. -/
def lowerObservedEntry (env : Environment) (origin : FunctionSource.Compiler.Key)
    (f : Core.Function) (resolve : Links) (outputs : List Core.Output) :
    Option (Function .optimization × Array (Nat × Option String)) := do
  guard (f.parameters.isEmpty && f.returnType == .pure .int)
  let labels := Std.HashMap.ofList (outputs.map fun output => (output.symbol, output.label))
  let (result, drafts) ← (lowerTerm {resolve with output := (labels[·]?)} [] f.body).run #[{params := #[]}]
  let last := drafts.size - 1
  let (_, drafts) ← (finishBlock last (.ret ⟨last⟩ result)).run drafts
  let blocks ← drafts.mapM fun d => do return (⟨d.params, d.ops, ← d.terminator⟩ : Block .optimization)
  let written := drafts.toList.zipIdx.filterMap fun (d, i) => d.output.map (i, ·)
  -- Each output has one place. Its block index is independent of the
  -- descriptor count, which the link checks over the complete module.
  guard (written.length == outputs.length && labels.size == outputs.length &&
    (Std.HashSet.ofList (written.map (·.2.symbol))).size == outputs.length)
  let out : Function .optimization := ⟨⟨f.definition⟩, f.id, origin, #[], .int, blocks⟩
  guard (validFunction env out)
  return (out, (written.map fun (i, output) => (i, output.label)).toArray)

/-! ## Pure bodies end no block in a storage call

The schedule of a resource entry adds the storage calls and the refusals of a
module (`MidIR.StorageEntry`). The lowering of a Core body adds neither. -/

/-- A terminator that performs no storage call and refuses nothing. -/
def Terminator.pure : Terminator → Bool
  | .ret .. | .jump _ | .branch .. => true
  | .invoke .. | .fail .. => false

private def Closed (blocks : Array Draft) : Prop :=
  ∀ b ∈ blocks, ∀ term, b.terminator = some term → term.pure = true

private def Keeps {α : Type} (step : Builder α) : Prop :=
  ∀ blocks value after, step.run blocks = some (value, after) → Closed blocks → Closed after

private theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : Builder α) := by
  intro blocks value after ran closed
  cases ran
  exact closed

private theorem keeps_bind {α β : Type} {a : Builder α} {b : α → Builder β} (first : Keeps a)
    (rest : ∀ x, Keeps (b x)) : Keeps (a >>= b) := by
  intro blocks value after ran closed
  simp only [StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
  obtain ⟨⟨x, middle⟩, left, right⟩ := ran
  exact rest x _ _ _ right (first _ _ _ left closed)

private theorem keeps_lift {α : Type} (x : Option α) : Keeps (liftM x : Builder α) := by
  intro blocks value after ran closed
  cases x with
  | none => cases ran
  | some a => cases ran; exact closed

private theorem keeps_failure {α : Type} : Keeps (failure : Builder α) := by
  intro blocks value after ran _
  cases ran

private theorem keeps_guard (p : Prop) [Decidable p] : Keeps (guard p : Builder Unit) := by
  unfold guard
  split
  · exact keeps_pure ()
  · exact keeps_failure

private theorem keeps_get {β : Type} {rest : Array Draft → Builder β}
    (step : ∀ blocks value after, (rest blocks).run blocks = some (value, after) → Closed blocks → Closed after) :
    Keeps (get >>= rest) := fun blocks value after ran closed => step blocks value after ran closed

private theorem Closed.push {blocks : Array Draft} (closed : Closed blocks) {b : Draft}
    (live : ∀ term, b.terminator = some term → term.pure = true) : Closed (blocks.push b) := by
  intro c member
  rcases Array.mem_push.mp member with member | rfl
  · exact closed c member
  · exact live

private theorem Closed.set {blocks : Array Draft} (closed : Closed blocks) {i : Nat} {b : Draft}
    (live : ∀ term, b.terminator = some term → term.pure = true) : Closed (blocks.set! i b) := by
  intro c member
  rw [Array.set!_eq_setIfInBounds] at member
  rcases Array.mem_or_eq_of_mem_setIfInBounds member with member | rfl
  · exact closed c member
  · exact live

private theorem keeps_newBlock (params : Array Ty) : Keeps (newBlock params) := by
  intro blocks value after ran closed
  cases ran
  exact closed.push (fun _ h => nomatch h)

private theorem keeps_active : Keeps active :=
  keeps_get fun blocks value after ran closed =>
    keeps_bind (keeps_guard _) (fun _ => keeps_pure _) blocks value after ran closed

private theorem keeps_finishBlock (i : Nat) {term : Terminator} (ends : term.pure = true) :
    Keeps (finishBlock i term) := by
  refine keeps_get fun blocks value after ran closed => ?_
  simp only [StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
  obtain ⟨⟨b, _⟩, lookup, ⟨_, _⟩, live, written⟩ := ran
  cases found : blocks[i]? with
  | none => rw [found] at lookup; cases lookup
  | some c =>
    rw [found] at lookup
    cases lookup
    unfold guard at live
    split at live
    · cases live
      cases written
      exact closed.set fun t h => by cases h; exact ends
    · cases live

private theorem keeps_emit (code : Opcode .optimization) (args : List Ref) : Keeps (emit code args) := by
  refine keeps_get fun blocks value after ran whole => ?_
  refine keeps_bind keeps_active (fun i => ?_) blocks value after ran whole
  intro _ value after ran _
  simp only [StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
  obtain ⟨⟨b, _⟩, lookup, ⟨_, _⟩, live, ⟨_, _⟩, written, last⟩ := ran
  cases found : blocks[i]? with
  | none => rw [found] at lookup; cases lookup
  | some c =>
    rw [found] at lookup
    cases lookup
    unfold guard at live
    split at live
    next empty =>
      cases live
      cases written
      cases last
      exact whole.set fun term h => by simp [show b.terminator = some term from h] at empty
    next => cases live

private theorem keeps_forM {α : Type} {step : α → Builder Unit} (each : ∀ x, Keeps (step x)) :
    ∀ xs : List α, Keeps (xs.forM step)
  | [] => keeps_pure ()
  | x :: xs => keeps_bind (each x) fun _ => keeps_forM each xs

/-- Follow the steps of a builder. -/
local macro "keeps" : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible refine keeps_bind ?_ fun _ => ?_
  | with_reducible first
    | exact keeps_pure _ | exact keeps_lift _ | exact keeps_failure | exact keeps_guard _
    | exact keeps_newBlock _ | exact keeps_active | exact keeps_emit _ _ | exact keeps_finishBlock _ rfl
    | refine keeps_forM (fun _ => ?_) _
  | split)

private theorem keeps_land (dest : Nat) (jumps : List Pending) : Keeps (land dest jumps) := by
  unfold land; keeps

private theorem keeps_carriedTypes (parameters : List Core.Parameter) : Keeps (carriedTypes parameters) := by
  unfold carriedTypes; keeps

private theorem keeps_meet (label : Nat) (params : Array Ty) (jumps : List Pending) :
    Keeps (meet label params jumps) := by
  unfold meet
  have := keeps_land
  keeps
  all_goals exact keeps_land _ _

private theorem keeps_close (header : Nat) (params : Array Ty) (jumps : List Pending) :
    Keeps (close header params jumps) := by
  unfold close
  keeps
  all_goals exact keeps_land _ _

private theorem keeps_name (result : Core.Result) (ref : Ref) : Keeps (name result ref) := by
  unfold name; keeps

private theorem keeps_adapt (result : Core.Result) (want : Ty) (ref : Ref) : Keeps (adapt result want ref) := by
  unfold adapt; keeps

private theorem keeps_adaptAll : ∀ (args : List Core.Term) (wants : List Ty) (refs : List Ref),
    Keeps (adaptAll args wants refs)
  | _ :: args, _ :: wants, _ :: refs => by
    unfold adaptAll
    exact keeps_bind (keeps_adapt _ _ _) fun _ => keeps_bind (keeps_adaptAll args wants refs) fun _ => keeps_pure _
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by unfold adaptAll; exact keeps_pure _

private theorem keeps_openFields (application : Application) (type : ObjectType) (brand : Nat) (package witness : Ref) :
    ∀ (index : Nat) (symbols : List Nat) (fields : List Application),
      Keeps (openFields application type brand package witness index symbols fields)
  | index, _ :: symbols, _ :: fields => by
    unfold openFields
    exact keeps_bind (keeps_emit _ _) fun _ => keeps_bind
      (keeps_openFields application type brand package witness (index + 1) symbols fields) fun _ => keeps_pure _
  | _, [], [] => by unfold openFields; exact keeps_pure _
  | _, [], _ :: _ | _, _ :: _, [] => by unfold openFields; exact keeps_failure

private theorem keeps_openPackage (links : Links) (application : Application) (ref : Ref) (witness : Nat)
    (fields : List Nat) : Keeps (openPackage links application ref witness fields) := by
  unfold openPackage
  keeps
  all_goals exact keeps_openFields _ _ _ _ _ _ _ _

private theorem keeps_writeOutput (links : Links) (symbol : Nat) (result : Core.Result) (ref : Ref) :
    Keeps (writeOutput links symbol result ref) := by
  unfold writeOutput
  keeps
  intro blocks value after ran closed
  cases ran
  exact closed.push (fun _ h => nomatch h)

mutual
private theorem keeps_lowerTerm (resolve : Links) (ctx : List (Nat × Ref)) (term : Core.Term) :
    Keeps (lowerTerm resolve ctx term) := by
  unfold lowerTerm
  split <;> keeps
  all_goals with_reducible first
    | exact keeps_lowerTerm _ _ _ | exact keeps_lowerFlow _ _ _ | exact keeps_lowerArguments _ _ _
    | exact keeps_name _ _ | exact keeps_adapt _ _ _ | exact keeps_adaptAll _ _ _
    | exact keeps_writeOutput _ _ _ _ | exact keeps_openPackage _ _ _ _ _
    | exact keeps_carriedTypes _ | exact keeps_meet _ _ _
termination_by sizeOf term

private theorem keeps_lowerFlow (resolve : Links) (ctx : List (Nat × Ref)) (flow : Core.Flow) :
    Keeps (lowerFlow resolve ctx flow) := by
  unfold lowerFlow
  split <;> keeps
  all_goals with_reducible first
    | exact keeps_lowerTerm _ _ _ | exact keeps_lowerFlow _ _ _ | exact keeps_lowerArguments _ _ _
    | exact keeps_writeOutput _ _ _ _ | exact keeps_carriedTypes _ | exact keeps_meet _ _ _
    | exact keeps_close _ _ _
termination_by sizeOf flow

private theorem keeps_lowerArguments (resolve : Links) (ctx : List (Nat × Ref)) (terms : List Core.Term) :
    Keeps (lowerArguments resolve ctx terms) := by
  cases terms with
  | nil => unfold lowerArguments; exact keeps_pure _
  | cons term rest =>
    unfold lowerArguments
    exact keeps_bind (keeps_lowerTerm resolve ctx term) fun _ =>
      keeps_bind (keeps_lowerArguments resolve ctx rest) fun _ => keeps_pure _
termination_by sizeOf terms
end

/-- No block of the function performs a storage call or stops the program. -/
def Function.PureExits {p : Phase} (f : Function p) : Prop := ∀ b ∈ f.blocks, b.term.pure = true

/-- Each output of a successful `Array.mapM` in `Option` is the image of an input. -/
theorem mapM_image {α β : Type} {step : α → Option β} {xs : Array α} {ys : Array β} (made : xs.mapM step = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, step x = some y := by
  have each : ∀ (as : List α) (bs : List β), as.mapM step = some bs → ∀ b ∈ bs, ∃ a ∈ as, step a = some b := by
    intro as
    induction as with
    | nil => intro bs made; cases made; exact fun _ member => nomatch member
    | cons a as ih =>
      intro bs made
      simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨head, found, tail, rest, rfl⟩ := made
      intro b member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨a, List.mem_cons_self, found⟩
      · obtain ⟨x, known, found⟩ := ih tail rest b member
        exact ⟨x, List.mem_cons_of_mem a known, found⟩
  have listed : xs.toList.mapM step = some ys.toList := by rw [← Array.toList_mapM, made]; rfl
  intro y member
  obtain ⟨x, known, found⟩ := each _ _ listed y (Array.mem_toList_iff.mpr member)
  exact ⟨x, Array.mem_toList_iff.mp known, found⟩

private theorem finished_pure {drafts : Array Draft} (closed : Closed drafts) {blocks : Array (Block .optimization)}
    (made : (drafts.mapM fun d => d.terminator.bind fun term =>
      (pure ⟨d.params, d.ops, term⟩ : Option (Block .optimization))) = some blocks) :
    ∀ b ∈ blocks, b.term.pure = true := by
  intro b member
  obtain ⟨d, known, step⟩ := mapM_image made b member
  obtain ⟨term, ended, same⟩ := Option.bind_eq_some_iff.mp step
  cases same
  exact closed d known term ended

private theorem closed_start (params : Array Ty) : Closed #[{ params }] := by
  intro b member
  simp only [List.mem_toArray, List.mem_singleton] at member
  subst member
  exact fun _ h => nomatch h

theorem lowerLinkedFunction_pure {env : Environment} {origin : FunctionSource.Compiler.Key} {f : Core.Function}
    {resolve : Links} {out : Function .optimization} (lowered : lowerLinkedFunction env origin f resolve = some out) :
    out.PureExits := by
  simp only [lowerLinkedFunction, bind, Option.bind_eq_some_iff] at lowered
  obtain ⟨params, _, result, _, lowered⟩ := lowered
  split at lowered
  · simp only [Option.bind_eq_some_iff] at lowered
    obtain ⟨blocks, made, _, _, last⟩ := lowered
    cases made
    cases last
    intro b member
    simp only [List.mem_toArray, List.mem_singleton] at member
    subst member
    rfl
  · simp only [Option.bind_eq_some_iff] at lowered
    obtain ⟨⟨value, drafts⟩, body, ⟨_, ended⟩, close, blocks, made, _, _, last⟩ := lowered
    cases last
    refine finished_pure (keeps_finishBlock _ rfl _ _ _ close ?_) made
    exact keeps_bind (keeps_lowerTerm _ _ _) (fun _ => keeps_adapt _ _ _) _ _ _ body (closed_start _)

theorem lowerObservedEntry_pure {env : Environment} {origin : FunctionSource.Compiler.Key} {f : Core.Function}
    {resolve : Links} {outputs : List Core.Output} {out : Function .optimization} {written : Array (Nat × Option String)}
    (lowered : lowerObservedEntry env origin f resolve outputs = some (out, written)) : out.PureExits := by
  simp only [lowerObservedEntry, bind, Option.bind_eq_some_iff] at lowered
  obtain ⟨_, _, ⟨value, drafts⟩, body, ⟨_, ended⟩, close, blocks, made, _, _, _, _, last⟩ := lowered
  cases last
  exact finished_pure (keeps_finishBlock _ rfl _ _ _ close (keeps_lowerTerm _ _ _ _ _ _ body (closed_start _))) made

/-- Complete lowering of the explicit conversion in a one-parameter method.
The selected definition, local symbol and specialization carry through the
ordinary function compiler and its SSA validator. -/
theorem lower_nat_to_int_parameter (env : Environment) (key : FunctionSource.Compiler.Key)
    (id : Nat) (owner : Namespace.Owner) (symbol : Nat) (span : Span) (resolve : Links) :
    let ann : Core.Result := ⟨.pure .nat, none⟩
    let body := Core.Term.scope (.natToInt (.variable symbol ann))
    lowerLinkedFunction env key ⟨id, owner, [⟨symbol, ann⟩], .pure .int, body, span⟩ resolve =
      some ⟨⟨owner⟩, id, key, #[.nat], .int,
        #[⟨#[.nat], #[⟨.exactOp .natToInt, [⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,1⟩⟩]⟩ := by
  dsimp only
  let ann : Core.Result := ⟨.pure .nat, none⟩
  let ctx : List (Nat × Ref) := [(symbol, ⟨0,0⟩)]
  let start : Array Draft := #[{params := #[.nat]}]
  have arg : (lowerTerm resolve ctx (.variable symbol ann)).run start = some (⟨0,0⟩, start) := by
    rw [reads_variable symbol ann resolve ctx start]
    simp [ctx]
  have step := (appends_nat_to_int (.variable symbol ann) resolve ctx start).2
    ⟨0,0⟩ #[] #[.nat] none #[] arg
  simp [lowerLinkedFunction, Ty.ofResult, Ty.ofCore]
  rw [forwards_scope (.natToInt (.variable symbol ann)) resolve ctx, step]
  set_option maxRecDepth 8192 in
    with_unfolding_all rfl

/-- A method projecting a field of its pair parameter lowers to one
instruction even when reached through an assembled specialization. -/
theorem lower_project_parameter (env : Environment) (key : FunctionSource.Compiler.Key)
    (id : Nat) (owner : Namespace.Owner) (symbol : Nat) (span : Span) (resolve : Links)
    (e : PairElem) (first : Bool) :
    let ann : Core.Result := ⟨.pure (.pair e), none⟩
    let projection := Core.Term.project e first (.variable symbol ann)
    lowerLinkedFunction env key ⟨id, owner, [⟨symbol, ann⟩], projection.result.type, .scope projection, span⟩ resolve =
      some ⟨⟨owner⟩, id, key, #[.pair e], pairScalar e,
        #[⟨#[.pair e], #[⟨.exactOp (.project e first), [⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,1⟩⟩]⟩ := by
  dsimp only
  let ann : Core.Result := ⟨.pure (.pair e), none⟩
  let ctx : List (Nat × Ref) := [(symbol, ⟨0,0⟩)]
  let start : Array Draft := #[{params := #[.pair e]}]
  have arg : (lowerTerm resolve ctx (.variable symbol ann)).run start = some (⟨0,0⟩, start) := by
    rw [reads_variable symbol ann resolve ctx start]
    simp [ctx]
  have step := (appends_projection e first (.variable symbol ann) resolve ctx start).2
    ⟨0,0⟩ #[] #[.pair e] none #[] arg
  simp [lowerLinkedFunction, Ty.ofResult, Ty.ofCore]
  rw [forwards_scope (.project e first (.variable symbol ann)) resolve ctx, step]
  set_option maxRecDepth 8192 in
    cases e <;> cases first <;> with_unfolding_all rfl

/-- A checked one-parameter unary operation keeps its dense target
and specialization. The operand is a parameter, so it always remains a runtime operation. -/
theorem lower_unary_parameter (env : Environment) (key : FunctionSource.Compiler.Key)
    (id : Nat) (owner : Namespace.Owner) (symbol : Nat) (span : Span) (resolve : Links)
    (op : UnaryOp) (canonical : unaryCanonical op = true) :
    let ann := unaryParameter op
    let body := Core.Term.unary op (.variable symbol ann) (unaryResult op)
    lowerLinkedFunction env key ⟨id, owner, [⟨symbol, ann⟩], (unaryResult op).type, .scope body, span⟩ resolve =
      some ⟨⟨owner⟩, id, key, #[unaryType op], unaryOutput op,
        #[⟨#[unaryType op], #[⟨unaryCode .optimization op ann.type, [⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,1⟩⟩]⟩ := by
  dsimp only
  have fixed : ∀ payload, op = .absent payload ∨ op = .payload payload → payload = .int := by
    intro payload named
    rcases named with named | named <;> subst named <;> simpa [unaryCanonical] using canonical
  have one : ∀ type, op = .success type ∨ op = .failure type → type = .int := by
    intro type named
    rcases named with named | named <;> subst named <;> simpa [unaryCanonical] using canonical
  have two : ∀ value error, op = .successValue value error ∨ op = .failureValue value error →
      value = .int ∧ error = .int := by
    intro value error named
    rcases named with named | named <;> subst named <;> simpa [unaryCanonical] using canonical
  let ann := unaryParameter op
  let ctx : List (Nat × Ref) := [(symbol, ⟨0,0⟩)]
  let start : Array Draft := #[{params := #[unaryType op]}]
  have arg : (lowerTerm resolve ctx (.variable symbol ann)).run start = some (⟨0,0⟩, start) := by
    rw [reads_variable symbol ann resolve ctx start]
    simp [ctx]
  have append : AppendsOperand (.unary op (.variable symbol ann) (unaryResult op)) (.variable symbol ann)
      (unaryCode .optimization op ann.type) := by
    cases op with
    | neg => exact lowers_unary .neg (.variable symbol ann) ann
    | not => exact lowers_unary .not (.variable symbol ann) ann
    | scalar f k => exact lowers_unary (.scalar f k) (.variable symbol ann) (unaryResult (.scalar f k))
    | absent payload => exact lowers_unary (.absent payload) (.variable symbol ann) (unaryResult (.absent payload))
    | present => exact lowers_unary .present (.variable symbol ann) (unaryResult .present)
    | isPresent => exact lowers_unary .isPresent (.variable symbol ann) (unaryResult .isPresent)
    | payload type => exact lowers_unary (.payload type) (.variable symbol ann) (unaryResult (.payload type))
    | emptyVec element =>
      exact lowers_unary (.emptyVec element) (.variable symbol ann) (unaryResult (.emptyVec element))
    | length => exact lowers_unary .length (.variable symbol ann) (unaryResult .length)
    | literal kind value => cases canonical
    | widen kind =>
      have unsigned : kind.signed = false := by simpa [unaryCanonical] using canonical
      have lowered := lowers_unary (.widen kind) (.variable symbol ann) (unaryResult (.widen kind))
      simp only [LowersUnary, unsigned, Bool.false_eq_true, ↓reduceIte] at lowered
      exact lowered
    | encode kind => cases canonical
    | decode kind => cases canonical
    | success error => exact lowers_unary (.success error) (.variable symbol ann) (unaryResult (.success error))
    | failure value => exact lowers_unary (.failure value) (.variable symbol ann) (unaryResult (.failure value))
    | isSuccess => exact lowers_unary .isSuccess (.variable symbol ann) (unaryResult .isSuccess)
    | successValue value error =>
      exact lowers_unary (.successValue value error) (.variable symbol ann) (unaryResult (.successValue value error))
    | failureValue value error =>
      exact lowers_unary (.failureValue value error) (.variable symbol ann) (unaryResult (.failureValue value error))
    | fault tag =>
      cases tag with
      | unexpectedEof | invalidInteger | outOfRange => cases canonical
      | invalidUtf8 =>
        exact lowers_unary (.fault .invalidUtf8) (.variable symbol ann) (unaryResult (.fault .invalidUtf8))
      | readFault => exact lowers_unary (.fault .readFault) (.variable symbol ann) (unaryResult (.fault .readFault))
      | writeFault => exact lowers_unary (.fault .writeFault) (.variable symbol ann) (unaryResult (.fault .writeFault))
      | os => exact lowers_unary (.fault .os) (.variable symbol ann) (unaryResult (.fault .os))
      | kind => exact lowers_unary (.fault .kind) (.variable symbol ann) (unaryResult (.fault .kind))
    | faultTag => exact lowers_unary .faultTag (.variable symbol ann) (unaryResult .faultTag)
    | faultPart part => exact lowers_unary (.faultPart part) (.variable symbol ann) (unaryResult (.faultPart part))
    | text value => cases canonical
    | byteLength => exact lowers_unary .byteLength (.variable symbol ann) (unaryResult .byteLength)
    | scalarLength => exact lowers_unary .scalarLength (.variable symbol ann) (unaryResult .scalarLength)
  have step := (append resolve ctx start).2 ⟨0,0⟩ #[] #[unaryType op] none #[] arg
  have type : Ty.ofCore (unaryResult op).type = some (unaryOutput op) := by
    cases op <;> try rfl
    case scalar f k => cases k <;> rfl
    case payload payload =>
      cases fixed payload (.inr rfl)
      rfl
    case successValue value error =>
      obtain ⟨rfl, rfl⟩ := two value error (.inl rfl)
      rfl
    case failureValue value error =>
      obtain ⟨rfl, rfl⟩ := two value error (.inr rfl)
      rfl
    case faultPart part => cases part <;> rfl
  have named : Ty.ofResult (unaryParameter op) = some (unaryType op) := by
    cases op <;> try rfl
    case scalar f k => cases k <;> rfl
    case fault tag => cases tag <;> rfl
  simp [lowerLinkedFunction, type, named]
  rw [forwards_scope, step]
  set_option maxRecDepth 8192 in
    cases op <;> try with_unfolding_all rfl
    case scalar f k => cases f <;> cases k <;> with_unfolding_all rfl
    case absent payload =>
      cases fixed payload (.inl rfl)
      with_unfolding_all rfl
    case payload payload =>
      cases fixed payload (.inr rfl)
      with_unfolding_all rfl
    case literal kind value => cases canonical
    case widen kind => cases kind <;> first | with_unfolding_all rfl | cases canonical
    case encode kind => cases canonical
    case decode kind => cases canonical
    case success error =>
      cases one error (.inl rfl)
      with_unfolding_all rfl
    case failure value =>
      cases one value (.inr rfl)
      with_unfolding_all rfl
    case successValue value error =>
      obtain ⟨rfl, rfl⟩ := two value error (.inl rfl)
      with_unfolding_all rfl
    case failureValue value error =>
      obtain ⟨rfl, rfl⟩ := two value error (.inr rfl)
      with_unfolding_all rfl
    case fault tag =>
      cases tag with
      | unexpectedEof | invalidInteger | outOfRange => cases canonical
      | _ => with_unfolding_all rfl
    case faultPart part => cases part <;> with_unfolding_all rfl
    case text value => cases canonical

/-- The incoming integer on each edge is a different entry slot, even though
the two parameters have identical types. Both jump to one typed join. -/
def parameterBranch (p : Phase) : Array (Block p) := #[
  ⟨#[.bool, .int, .int], #[], .branch ⟨0,0⟩ ⟨1,⟨0⟩,[]⟩ ⟨2,⟨0⟩,[]⟩⟩,
  ⟨#[], #[], .jump ⟨3,⟨1⟩,[⟨0,1⟩]⟩⟩,
  ⟨#[], #[], .jump ⟨3,⟨2⟩,[⟨0,2⟩]⟩⟩,
  ⟨#[.int], #[], .ret ⟨3⟩ ⟨3,0⟩⟩]

/-- Elaboration gives each arm of a written integer conditional a scope and a
checked result ascription, including an arm that just returns a parameter. -/
def scopedIntParameter (symbol : Nat) : Core.Term :=
  let ann : Core.Result := ⟨.pure .int, none⟩
  .ascribe ann.type (.scope (.variable symbol ann))

private theorem read_scoped_int_parameter (symbol : Nat) (resolve : Links)
    (ctx : List (Nat × Ref)) (blocks : Array Draft) :
    (lowerTerm resolve ctx (scopedIntParameter symbol)).run blocks =
      (ctx.lookup symbol).map fun ref => (ref, blocks) := by
  unfold scopedIntParameter
  rw [checks_ascription]
  change (lowerTerm resolve ctx (.scope (.variable symbol ⟨.pure .int, none⟩))).run blocks = _
  rw [forwards_scope, reads_variable]

set_option maxHeartbeats 400000 in
theorem lower_parameter_branch (env : Environment) (key : FunctionSource.Compiler.Key)
    (id : Nat) (owner : Namespace.Owner) (c y n : Nat) (span : Span) (resolve : Links)
    (cy : c ≠ y) (cn : c ≠ n) (yn : y ≠ n) :
    let bool : Core.Result := ⟨.pure .bool, none⟩
    let int : Core.Result := ⟨.pure .int, none⟩
    let body := Core.Term.branch (.variable c bool) (scopedIntParameter y) (scopedIntParameter n) int
    lowerLinkedFunction env key ⟨id, owner, [⟨c,bool⟩,⟨y,int⟩,⟨n,int⟩], int.type, .scope body, span⟩ resolve =
      some ⟨⟨owner⟩, id, key, #[.bool,.int,.int], .int, parameterBranch .optimization⟩ := by
  dsimp only
  let bool : Core.Result := ⟨.pure .bool, none⟩
  let int : Core.Result := ⟨.pure .int, none⟩
  let ctx : List (Nat × Ref) := [(c,⟨0,0⟩),(y,⟨0,1⟩),(n,⟨0,2⟩)]
  let entry : Draft := {params := #[.bool,.int,.int]}
  let arm : Draft := {params := #[]}
  have choice : (lowerTerm resolve ctx (.variable c bool)).run #[entry] = some (⟨0,0⟩, #[entry]) := by
    rw [reads_variable c bool resolve ctx #[entry]]
    simp [ctx]
  have onYes : (lowerTerm resolve ctx (scopedIntParameter y)).run #[entry,arm] = some (⟨0,1⟩, #[entry,arm]) := by
    rw [read_scoped_int_parameter y resolve ctx #[entry,arm]]
    simp [ctx, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm cy)]
  have onNo : (lowerTerm resolve ctx (scopedIntParameter n)).run #[entry,arm,arm] = some (⟨0,2⟩, #[entry,arm,arm]) := by
    rw [read_scoped_int_parameter n resolve ctx #[entry,arm,arm]]
    simp [ctx, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm cn), beq_eq_false_iff_ne.mpr (Ne.symm yn)]
  have step := joins_branches (.variable c bool) (scopedIntParameter y) (scopedIntParameter n) int
    resolve ctx #[entry] .int ⟨0,0⟩ ⟨0,1⟩ ⟨0,2⟩ #[] #[entry] #[entry,arm] entry arm arm rfl rfl choice onYes onNo
  simp [lowerLinkedFunction, Ty.ofResult, Ty.ofCore]
  rw [forwards_scope _ resolve ctx]
  let branch := Terminator.branch ⟨0,0⟩ ⟨1,⟨0⟩,[]⟩ ⟨2,⟨0⟩,[]⟩
  let left := Terminator.jump ⟨3,⟨1⟩,[⟨0,1⟩]⟩
  let right := Terminator.jump ⟨3,⟨2⟩,[⟨0,2⟩]⟩
  let join : Draft := {params := #[.int]}
  let partialBlocks := #[{entry with terminator := branch}, {arm with terminator := left},
    {arm with terminator := right}, join]
  have ends : (lowerTerm resolve ctx (.branch (.variable c bool) (scopedIntParameter y) (scopedIntParameter n) int)).run #[entry] =
      some (⟨3,0⟩, partialBlocks) := by
    rw [step]
    rfl
  rw [ends]
  simp only [Option.bind_some, adapt_int, runPure]
  let ret := Terminator.ret ⟨3⟩ ⟨3,0⟩
  let closed := #[{entry with terminator := branch}, {arm with terminator := left},
    {arm with terminator := right}, {join with terminator := ret}]
  have last : (finishBlock (partialBlocks.size - 1) (.ret ⟨partialBlocks.size - 1⟩ ⟨3,0⟩)).run partialBlocks =
      some ((), closed) := rfl
  rw [last]
  simp only [Option.bind_some]
  have finalize : (closed.mapM fun d => d.terminator.bind fun t => some (⟨d.params, d.ops, t⟩ : Block .optimization)) =
      some (parameterBranch .optimization) := by
    with_unfolding_all rfl
  rw [finalize]
  simp only [Option.bind_some]
  let out : Function .optimization := ⟨⟨owner⟩, id, key, #[.bool,.int,.int], .int, parameterBranch .optimization⟩
  change (do guard (validFunction env out); pure out) = some out
  have valid : validFunction env out = true := by
    set_option maxRecDepth 8192 in
      with_unfolding_all rfl
  rw [valid]
  rfl

/-- Mark the call of each generated backward function as the pullback of its
compiled reverse site. No other operation changes. -/
def linkPullbacks {p : Phase} (entries : List Core.Reverse.Entry) (f : Function p) : Function p :=
  { f with blocks := f.blocks.map fun b => { b with ops := b.ops.map fun op => match op.code with
      | .call target => match entries.find? (·.function == target.symbol) with
        | some entry => ⟨.pullback entry target, op.args⟩
        | none => op
      | _ => op } }

/-- Without a compiled reverse site a function keeps every operation. -/
theorem linkPullbacks_nil {p : Phase} (f : Function p) : linkPullbacks [] f = f := by
  have same (op : Op p) : (match op.code with
      | .call target => match ([] : List Core.Reverse.Entry).find? (·.function == target.symbol) with
        | some entry => ⟨.pullback entry target, op.args⟩
        | none => op
      | _ => op) = op := by
    cases op with | mk code args => cases code <;> rfl
  simp only [linkPullbacks, same, Array.map_id']

theorem linkPullbacks_pure {p : Phase} (entries : List Core.Reverse.Entry) {f : Function p} (exits : f.PureExits) :
    (linkPullbacks entries f).PureExits := by
  intro b member
  obtain ⟨c, known, rfl⟩ := Array.mem_map.mp member
  exact exits c known

/-- Full modules keep the original dense Core symbol numbers. -/
def lowerFunction (env : Environment) (origin : FunctionSource.Compiler.Key)
    (f : Core.Function) (targets : Array CallTarget := #[]) : Option (Function .optimization) :=
  lowerLinkedFunction env origin f { call := fun id => do
    let t ← targets[id]?
    guard (t.symbol == id)
    return t }

end VastitasKernel.MidIR
