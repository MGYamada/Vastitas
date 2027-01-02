import VastitasKernel.MidIR.Check
import VastitasKernel.IndexedSemantics

set_option autoImplicit false

namespace VastitasKernel.MidIR.Evaluation
open Indexed Indexed.Core.Semantics

/-- Comparisons read both unbounded numbers, two tags of the exact declared
sort or two strings. -/
def compareValues (k : Comparison) : VastitasKernel.MidIR.Ty → Value → Value → Option Value
  | .nat, .natural a, .natural b => some (.boolean (k.numbers a b))
  | .int, .integer a, .integer b => some (.boolean (k.numbers a b))
  | .real f, .real l a, .real r b => do
    guard (f == l && f == r)
    return .boolean (k.reals (BinaryFloat.fromBits f a) (BinaryFloat.fromBits f b))
  | .unit, .unit, .unit => .boolean <$> k.equality true
  | .bool, .boolean a, .boolean b => .boolean <$> k.equality (a == b)
  | .string, .text a, .text b => .boolean <$> k.equality (a == b)
  | .finite s, .finiteTag l a, .finiteTag r b => do
    guard (s == l && s == r)
    .boolean <$> k.equality (a == b)
  | _, _, _ => none

/-- Read the ordered nominal arguments of a table, including the owner and
endpoints of each Hom fiber. Arity mismatches have no value. -/
def lookupKey : List FiniteSort → List Value → Option (List String)
  | [], [] => some []
  | sort :: sorts, .finiteTag actual tag :: args => do
    guard (actual == sort)
    return tag :: (← lookupKey sorts args)
  | _, _ => none

def lookupValue (env : Environment) (site : FiniteLookup) (args : List Value) : Option Value := do
  let plan ← site.plan? env
  let key ← lookupKey site.inputs args
  return .finiteTag site.output (← plan.atKey key)

/-- The values of the operations that refer to other declarations of a module:
its functions and its indexed primitives. -/
structure Resolver where
  call : CallTarget → List Value → Option Value
  primitive : DeclId → List Value → Option Value := fun _ _ => none

instance : CoeFun Resolver (fun _ => CallTarget → List Value → Option Value) := ⟨Resolver.call⟩

/-- Interpret only the operand list and kinds specified by the opcode. -/
def exactValue : ExactOp → List Value → Option Value
  | .nat op, [.natural a, .natural b] => some (.natural (match op with
    | .add => a + b | .sub => a - b | .mul => a * b | .div => a / b))
  | .int op, [.integer a, .integer b] => some (.integer (match op with
    | .add => a + b | .sub => a - b | .mul => a * b | .div => a / b))
  | .natIntDiv, [.natural a, .integer b] => some (.integer (Int.ofNat a / b))
  | .intNatDiv, [.integer a, .natural b] => some (.integer (a / Int.ofNat b))
  | .neg, [.integer a] => some (.integer (-a))
  | .natToInt, [.natural a] => some (.integer (Int.ofNat a))
  | .pair e, [a,b] => evalPair e a b
  | .project e first, [p] => evalProject e first p
  | .fault tag, args =>
    match tag.part?, args with
    | some _, [part] => if part.plain then some (.fault tag part) else none
    | none, [] => some (.fault tag .unit)
    | _, _ => none
  | .faultTag, [.fault tag _] => some (.natural tag.tag)
  | .faultPart part, [.fault tag value] => some (if tag == part.fault then value else Value.default part.type)
  | _, _ => none

/-- The default value of a type, as `Value.default` gives it for a pure type. -/
def defaultValue : Ty → Value
  | .nat => .natural 0
  | .int => .integer 0
  | .bool => .boolean false
  | .pair .nat => .pairNat 0 0
  | .pair .int => .pairInt 0 0
  | .real format => .real format 0
  | .complex format => .complex format 0 0
  | .option _ => .absent
  | .vec _ => .vector []
  | .result value _ => .success (defaultValue value)
  | .ioError => .fault .unexpectedEof .unit
  | .string => .text ""
  | _ => .unit

/-- The values of the steps on a string, as the operators of Core give them. -/
def textValue : TextOp → List Value → Option Value
  | .bytes, [.text value] => some (.natural value.utf8ByteSize)
  | .scalars, [.text value] => some (.natural value.length)
  | .boundary, [.text value, .integer index] => some (.boolean (textBoundary value index))
  | _, _ => none

/-- The values of the steps on a vector, as the operators of Core give them. -/
def vecValue : VecOp → List Value → Option Value
  | .new, [.unit] => some (.vector [])
  | .push, [.vector items, .integer item] => some (.vector (items ++ [item]))
  | .len, [.vector items] => some (.natural items.length)
  | .get, [.vector items, .integer index] =>
    some (if index < 0 then .absent else match items[index.toNat]? with
      | some value => .present (.integer value)
      | none => .absent)
  | _, _ => none

/-- The values of the steps on an option, as the operators of Core give them.
`fallback` is the default value of the payload type. -/
def optionValue (fallback : Value) : OptionOp → List Value → Option Value
  | .none, [.unit] => some .absent
  | .some, [value] => if value.plain then some (.present value) else none
  | .isSome, [.absent] => some (.boolean false)
  | .isSome, [.present _] => some (.boolean true)
  | .get, [.absent] => some fallback
  | .get, [.present value] => some value
  | _, _ => none

/-- The values of the steps on a result, as the operators of Core give them.
`value` and `error` are the default values of the two types. -/
def resultValue (value error : Value) : ResultOp → List Value → Option Value
  | .ok, [part] => if part.plain then some (.success part) else none
  | .err, [part] => if part.plain then some (.failure part) else none
  | .isOk, [.success _] => some (.boolean true)
  | .isOk, [.failure _] => some (.boolean false)
  | .getOk, [.success part] => some part
  | .getOk, [.failure _] => some value
  | .getErr, [.failure part] => some part
  | .getErr, [.success _] => some error
  | _, _ => none

/-- The reference operation of an instruction sequence. Division is totalized. -/
def realResult (f : BinaryFloat.Format) : RealOp → List Value → Option Value
  | .scalar k, [v] => evalScalar f k v
  | .complex, [.real l a, .real r b] => do
    guard (f == l && f == r)
    return .complex f (BinaryFloat.fromBits f a).bits.toNat (BinaryFloat.fromBits f b).bits.toNat
  | .neg, [.real l a] => do
    guard (f == l)
    return realValue (BinaryFloat.neg (BinaryFloat.fromBits f a))
  | .binary op, [.real l a, .real r b] => do
    guard (f == l && f == r)
    let a := BinaryFloat.fromBits f a
    let b := BinaryFloat.fromBits f b
    return realValue (match op with
      | .add => BinaryFloat.add a b | .sub => BinaryFloat.sub a b
      | .mul => BinaryFloat.mul a b | .div => BinaryFloat.realDiv a b)
  | _, _ => none

/-- A nonnegative integer as an extent. -/
def extent? : Value → Option Nat
  | .integer n => if 0 ≤ n then some n.toNat else none
  | _ => none

/-- The payload of a value of an indexed family. -/
def indexedValue : Value → Option IndexedValue
  | .indexed value => some value
  | _ => none

/-- The transcript of one entry run maps each unique exchange slot to
the raw payload that crossed it. A plain function has no such inputs. -/
abbrev Cells := Nat → Option Storage.Literal
def noCells : Cells := fun _ => none

def payload : Storage.Literal → Value
  | .f32 x => .real .binary32 x.toNat
  | .f64 x => .real .binary64 x.toNat
  | .complexF32 r i => .complex .binary32 r.toNat i.toNat
  | .complexF64 r i => .complex .binary64 r.toNat i.toNat

def transfer (cells : Cells) (s : Storage.Scalar) (slot : Nat) (reading : Bool)
    (args : List Value) : Option Value := do
  let x ← cells slot
  guard (x.scalar == s)
  if reading then
    guard args.isEmpty
    return payload x
  guard (args = [payload x])
  return .unit

def denote {p : Phase} (env : Environment) (op : Opcode p) (args : List Value)
    (resolve : Resolver := ⟨fun _ _ => none, fun _ _ => none⟩) (cells : Cells := noCells) : Option Value :=
  match op with
  | .unit => if args.isEmpty then some .unit else none
  | .boolean b => if args.isEmpty then some (.boolean b) else none
  | .natural n => if args.isEmpty then some (.natural n) else none
  | .exactOp op => Evaluation.exactValue op args
  | .integer n => if args.isEmpty then some (.integer n) else none
  | .real f bits => if args.isEmpty then some (.real f bits) else none
  | .realOp f op => realResult f op args
  | .optionOp payload op => optionValue (defaultValue payload) op args
  | .vecOp _ op => vecValue op args
  | .resultOp value error op => resultValue (defaultValue value) (defaultValue error) op args
  | .text value => if args.isEmpty then some (.text value) else none
  | .textOp op => textValue op args
  | .finiteTag c t => if args.isEmpty then some (.finiteTag c t) else none
  | .finiteOrdinal c n => do
    guard args.isEmpty
    let tags ← FiniteSort.tags env c
    return .finiteTag c (← tags[n]?)
  | .lookupTag s | .lookupOrdinal s => lookupValue env s args
  | .boolAnd => match args with
    | [.boolean a, .boolean b] => some (.boolean (a && b))
    | _ => none
  | .boolOr => match args with
    | [.boolean a, .boolean b] => some (.boolean (a || b))
    | _ => none
  | .boolNot => match args with
    | [.boolean a] => some (.boolean (!a))
    | _ => none
  | .call target => resolve target args
  | .compare k t => do
    let [a, b] := args | none
    compareValues k t a b
  -- The value of an effect is Unit. The visited blocks give the effects of a run.
  | .storage .. => if args.isEmpty then some .unit else none
  | .transfer s slot reading => transfer cells s slot reading args
  | .shaped effect => do
    guard (args.length == effect.slots.length && args.all fun v => (extent? v).isSome)
    return .unit
  | .primitive declaration .. => resolve.primitive declaration args
  -- A pullback calls its generated backward function.
  | .pullback _ target => resolve target args
  -- The types of an object do not change its value.
  | .view .. => match args with
    | [.object object] => some (.object object)
    | _ => none
  | .callWith target _ => resolve target args
  | .pack .. => do
    let .object witness :: fields := args | none
    return .package witness (← fields.mapM indexedValue)
  | .packageWitness .. => match args with
    | [.package witness _] => some (.object witness)
    | _ => none
  | .packageField _ _ _ index _ => match args with
    | [.package _ fields, .object _] => fields[index]?.map .indexed
    | _ => none

structure SemanticOp where
  args : List Ref
  eval : List Value → Option Value

structure SemanticBlock where
  params : Array VastitasKernel.MidIR.Ty
  ops : Array SemanticOp
  term : Terminator
  /-- The extents that the effects of the block read, by their names in the
  schedule. -/
  extents : List (Storage.Symbol × Ref) := []

/-- Blocks that an observation of a function with a loop can enter. The boxed
evaluator takes the same number. It pays at least one unit of
`LLVM.ExactFlow.maxWork` for each block, and these run out first. -/
def loopSteps := 32769

/-- Blocks that one observation can enter: each block once when every jump goes
forward. -/
def graphSteps (blocks : Array SemanticBlock) : Nat :=
  if blocks.toList.zipIdx.any fun (b,i) => (b.term.back? i).isSome then loopSteps else blocks.size

private abbrev Frame := Std.HashMap Ref Value

/-- What a run of a graph leaves. A run that stopped at a first-error exit has
no value. The lists are in the order of the run. -/
structure Trace where
  value : Option Value := none
  /-- The blocks that the run entered. -/
  path : List Nat := []
  /-- The extents that the effects of these blocks read. -/
  extents : List (Storage.Symbol × Nat) := []
  /-- The storage calls that ended these blocks. -/
  calls : List StorageEffects.Call := []

/-- The value of an extent in a frame. -/
def readExtent (frame : Std.HashMap Ref Value) (r : Ref) : Option Nat := frame[r]?.bind extent?

/-- Add a block to a trace that has its last block first. -/
def Trace.enter (t : Trace) (pc : Nat) (block : SemanticBlock) (frame : Std.HashMap Ref Value) : Trace :=
  {t with
    path := pc :: t.path
    extents := (block.extents.filterMap fun (name, r) => (readExtent frame r).map (name, ·)).reverse ++ t.extents}

def Trace.perform (t : Trace) (call : StorageEffects.Call) : Trace := {t with calls := call :: t.calls}

/-- The trace of a run that ends, in the order of the run. -/
def Trace.close (t : Trace) (value : Option Value) : Trace :=
  ⟨value, t.path.reverse, t.extents.reverse, t.calls.reverse⟩

/-- The run of a graph. The SSA environment records a value only after its
instruction ran. A later iteration of a loop replaces it. A storage call
succeeds here. -/
def traceGraph (blocks : Array SemanticBlock) (args : List Value) : Option Trace :=
  let rec go : Nat → Nat → Frame → List Value → Trace → Option Trace
    | 0, _, _, _, _ => none
    | fuel + 1, pc, frame, args, seen => do
      let block ← blocks[pc]?
      guard (args.length == block.params.size)
      let mut values := frame
      for (arg, i) in args.zipIdx do
        values := values.insert ⟨pc, i⟩ arg
      for (op, i) in block.ops.toList.zipIdx do
        let vals ← op.args.mapM (values[·]?)
        let value ← op.eval vals
        values := values.insert ⟨pc, block.params.size + i⟩ value
      let seen := seen.enter pc block values
      let (edge, seen) ← match block.term with
        | .ret _ ref => return seen.close (some (← values[ref]?))
        | .jump edge => pure (edge, seen)
        | .invoke site edge _ => do pure (edge, seen.perform (← site.call (readExtent values)))
        | .branch choice yes no => do
          let .boolean b ← values[choice]? | none
          pure (if b then yes else no, seen)
        | .fail .. => return seen.close none
      go fuel edge.dest values (← edge.args.mapM (values[·]?)) seen
  go (graphSteps blocks) 0 {} args {}

def runGraph (blocks : Array SemanticBlock) (args : List Value) : Option Value :=
  (traceGraph blocks args).bind Trace.value

def observeOp {p : Phase} (resolve : Resolver) (env : Environment) (op : Op p) : SemanticOp :=
  ⟨op.args, fun vs => denote env op.code vs resolve⟩

/-- The extents that an operation reads. -/
def opExtents {p : Phase} (op : Op p) : List (Storage.Symbol × Ref) :=
  match op.code with
  | .shaped effect => effect.slots.zip op.args
  | _ => []

def observeBlock {p : Phase} (resolve : Resolver) (env : Environment) (b : Block p) : SemanticBlock :=
  ⟨b.params, b.ops.map (observeOp resolve env), b.term, b.ops.toList.flatMap opExtents⟩

def runWith {p : Phase} (env : Environment) (f : MidIR.Function p) (resolve : Resolver)
    (args : List Value) : Option Value :=
  runGraph (f.blocks.map (observeBlock resolve env)) args

/-- Only the checked resource entry can supply a cell transcript. -/
def traceCells {p : Phase} (env : Environment) (f : MidIR.Function p) (resolve : Resolver)
    (cells : Cells) : Option Trace :=
  let observe (op : Op p) : SemanticOp := ⟨op.args, fun vs => denote env op.code vs resolve cells⟩
  traceGraph (f.blocks.map fun b => ⟨b.params, b.ops.map observe, b.term, b.ops.toList.flatMap opExtents⟩) []

/-- The run of a function. -/
def traceWith {p : Phase} (env : Environment) (f : MidIR.Function p) (resolve : Resolver)
    (args : List Value) : Option Trace :=
  traceGraph (f.blocks.map (observeBlock resolve env)) args

/-- The evaluator that the registry entry of a declared primitive gives, as in
the evaluation of Core. -/
def primitiveValue {p : Phase} (m : Module p) (declaration : DeclId) (args : List Value) : Option Value := do
  let named ← m.primitives.find? (·.id == declaration)
  evalPrimitive m.env named.binding args

/-- Interpret a direct call with the selected symbol in this exact module.
The decreasing call depth also bounds interpretation of malformed modules. -/
def invoke {p : Phase} (m : Module p) : Nat → CallTarget → List Value → Option Value
  | 0, _, _ => none
  | depth + 1, target, args => do
    let f ← m.functions[target.symbol]?
    guard (decide (f.target = target))
    runWith m.env f ⟨invoke m depth, primitiveValue m⟩ args

end VastitasKernel.MidIR.Evaluation
