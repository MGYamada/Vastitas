import Std.Data.HashMap.Lemmas
import VastitasKernel.MidIR.Evaluation
import VastitasKernel.IndexedSemantics
import VastitasOracle.ExactFold

set_option autoImplicit false

/-! Pure finite MidIR observations. The meaning is evaluated over values and
control flow, independent of the structural validator. The Opt-to-Exec pass
preserves function observations. Core-to-MidIR refinement is a separate obligation. -/
namespace VastitasOracle.MidIR
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics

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

/-- For any SSA operand list read from the Core environment, the two
representations of the arguments yield exactly the same lookup key. -/
private theorem lookupKey_eq (values : Values) (symbols : List Nat) (sorts : List FiniteSort) :
    (symbols.mapM values >>= lookupKey sorts) = readFiniteTags values symbols sorts := by
  induction symbols generalizing sorts with
  | nil => cases sorts <;> rfl
  | cons sym rest ih =>
    cases sorts with
    | nil =>
      cases h : values sym <;> cases r : rest.mapM values <;>
        simp [List.mapM_cons, h, r, lookupKey, readFiniteTags]
    | cons s ss =>
      cases h : values sym with
      | none => simp [List.mapM_cons, h, readFiniteTags]
      | some v =>
        cases args : rest.mapM values <;> have tail := ih ss <;>
          simp [args] at tail <;> cases v <;>
          simp [List.mapM_cons, h, args, lookupKey, readFiniteTags, ← tail, guard] <;>
          split <;> rfl

/-- Reading a missing Core operand and failing to select a table are both
observable as a failed lookup. The equality includes those partial cases. -/
theorem lookup_from_core_partial (env : Environment) (site : FiniteLookup) (values : Values)
    (symbols : List Nat) :
    (symbols.mapM values >>= lookupValue env site) = evalFiniteLookup env values site symbols := by
  have key := lookupKey_eq values symbols site.inputs
  cases args : symbols.mapM values <;> cases plan : site.plan? env <;>
    simp [lookupValue, evalFiniteLookup, ← key, args, plan]

/-- Applies equally to nullary tables, multiple columns and a dependent
composition table. The source and MidIR read the same checked plan. -/
theorem lookup_from_core (env : Environment) (site : FiniteLookup) (values : Values)
    (symbols : List Nat) (args : List Value) (read : symbols.mapM values = some args) :
    lookupValue env site args = evalFiniteLookup env values site symbols := by
  have key := lookupKey_eq values symbols site.inputs
  simp [read] at key
  simp [lookupValue, evalFiniteLookup, key]

abbrev Resolver := Evaluation.Resolver

/-- The fields of a package value, in order. Only a value of an indexed family
is a field. -/
def packageFields : List Value → Option (List IndexedValue)
  | [] => some []
  | .indexed value :: rest => (packageFields rest).map (value :: ·)
  | _ => none

def denote {p : Phase} (env : Environment) (op : Opcode p) (args : List Value)
    (resolve : Resolver := ⟨fun _ _ => none, fun _ _ => none⟩) : Option Value :=
  match op with
  | .unit => if args.isEmpty then some .unit else none
  | .boolean b => if args.isEmpty then some (.boolean b) else none
  | .natural n => if args.isEmpty then some (.natural n) else none
  | .exactOp op => Evaluation.exactValue op args
  | .integer n => if args.isEmpty then some (.integer n) else none
  | .real f bits => if args.isEmpty then some (.real f bits) else none
  | .realOp f op => Evaluation.realResult f op args
  -- The read of a payload gives the default value of the payload type for
  -- an option without a value.
  | .optionOp payload op => Evaluation.optionValue (Evaluation.defaultValue payload) op args
  | .vecOp _ op => Evaluation.vecValue op args
  | .text value => if args.isEmpty then some (.text value) else none
  | .textOp op => Evaluation.textValue op args
  -- The read of a part gives the default value of its type for a result
  -- that holds the other part.
  | .resultOp value error op =>
    Evaluation.resultValue (Evaluation.defaultValue value) (Evaluation.defaultValue error) op args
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
    Evaluation.compareValues k t a b
  -- An action of the storage checker has no value. `HostRun` runs its calls.
  | .storage .. => if args.isEmpty then some .unit else none
  -- Only the storage entry supplies the log of checked cell transfers.
  | .transfer .. => none
  -- One nonnegative integer for each extent that the action reads.
  | .shaped effect =>
    if args.length = effect.slots.length ∧ ∀ v ∈ args, (Evaluation.extent? v).isSome then some .unit else none
  | .primitive declaration .. => resolve.primitive declaration args
  -- A pullback calls the generated backward function of its site.
  | .pullback _ target => resolve target args
  -- A view changes the static type and the static name of an object only.
  | .view .. => match args with
    | [.object value] => some (.object value)
    | _ => none
  -- A substitution of static objects has no run-time meaning.
  | .callWith target _ => resolve target args
  | .pack .. => match args with
    | .object witness :: fields => (packageFields fields).map (.package witness)
    | _ => none
  | .packageWitness .. => match args with
    | [.package witness _] => some (.object witness)
    | _ => none
  | .packageField _ _ _ index _ => match args with
    | [.package _ fields, .object _] => fields[index]?.map .indexed
    | _ => none

/-- Resolving a tag to an ordinal in its checked nominal sort preserves its
logical value, including the endpoints of a Hom sort. Covers every operand
list, including malformed lists. -/
theorem execute_denote_with (resolve : Resolver) (env : Environment) (op : Opcode .optimization)
    (out : Opcode .execution) (args : List Value) (h : op.execute env = some out) :
    denote env out args resolve = denote env op args resolve := by
  cases op with
  | unit => cases h; rfl
  | boolean b => cases h; rfl
  | integer n | natural n => cases h; rfl
  | exactOp op => cases h; rfl
  | real f bits => cases h; rfl
  | realOp f op => cases h; rfl
  | optionOp payload op => cases h; rfl
  | vecOp element op => cases h; rfl
  | text value => cases h; rfl
  | textOp op => cases h; rfl
  | resultOp value error op => cases h; rfl
  | boolAnd | boolOr | boolNot => cases h; rfl
  | compare k t => cases h; rfl
  | lookupTag s => cases h; rfl
  | call target => cases h; rfl
  | storage s m => cases h
  | transfer s slot reading => cases h; rfl
  | shaped effect => cases h
  | primitive declaration operands result => cases h; rfl
  | pullback entry target => cases h; rfl
  | view | callWith | pack | packageWitness | packageField => cases h; rfl
  | finiteTag c t =>
    cases hc : FiniteSort.tags env c with
    | none => simp [Opcode.execute, hc] at h
    | some tags =>
      by_cases ht : tags[tags.idxOf t]? = some t
      · simp [Opcode.execute, hc, ht] at h
        subst out
        cases args <;> simp [denote, hc, ht, guard]
      · simp [Opcode.execute, hc, ht] at h

theorem execute_denote (env : Environment) (op : Opcode .optimization)
    (out : Opcode .execution) (args : List Value) (h : op.execute env = some out) :
    denote env out args = denote env op args := execute_denote_with _ env op out args h

/-- The actual Core selector and the runtime opcode agree on arbitrary scalar
values for every accepted source operator and ordered argument signature. -/
theorem exact_binary_from_core (op : BinaryOp) (a b : VastitasKernel.MidIR.ExactFold.Scalar)
    (selected : ExactOp) (choice : ExactOp.binary op a.type b.type = some selected) :
    Evaluation.exactValue selected [ExactFold.scalarValue a, ExactFold.scalarValue b] =
      evalBinary op (ExactFold.scalarValue a) (ExactFold.scalarValue b) := by
  cases a <;> cases b <;> cases op <;>
    simp [ExactOp.binary, Arithmetic.ofCore, VastitasKernel.MidIR.ExactFold.Scalar.type, guard,
      failure, pure, bind] at choice <;> subst selected <;> rfl

theorem exact_unary_from_core (n : Nat) (i : Int) :
    Evaluation.exactValue .neg [.integer i] = evalUnary .neg (.integer i) ∧
    Evaluation.exactValue .natToInt [.natural n] = some (.integer (Int.ofNat n)) := ⟨rfl, rfl⟩

/-- The operation that the lowering selects for two represented scalars has the
value of the Core operator, for all bits of both operands. -/
theorem real_binary_from_core (op : BinaryOp) (arithmetic : Arithmetic) (f : BinaryFloat.Format) (a b : Nat)
    (choice : Arithmetic.ofCore op = some arithmetic) :
    Evaluation.realResult f (.binary arithmetic) [.real f a, .real f b] =
      evalBinary op (.real f a) (.real f b) := by
  cases op <;> cases choice <;> simp [Evaluation.realResult, evalBinary, evalRealBinary, guard]

theorem real_neg_from_core (f : BinaryFloat.Format) (a : Nat) :
    Evaluation.realResult f .neg [.real f a] = evalUnary .neg (.real f a) := by
  simp [Evaluation.realResult, evalUnary, guard]

/-- Operands of two widths have no value in Core and in MidIR. -/
theorem real_mixed (op : BinaryOp) (arithmetic : Arithmetic) (f g : BinaryFloat.Format) (a b : Nat) (differ : f ≠ g) :
    evalBinary op (.real f a) (.real g b) = none ∧
      Evaluation.realResult f (.binary arithmetic) [.real f a, .real g b] = none := by
  constructor <;> simp [Evaluation.realResult, evalBinary, guard, differ, failure]

/-- At the declared arity, both element sorts use the Core construction and projection rules. -/
theorem pair_from_core (e : PairElem) (a b p : Value) (first : Bool) :
    Evaluation.exactValue (.pair e) [a,b] = evalPair e a b ∧
    Evaluation.exactValue (.project e first) [p] = evalProject e first p := ⟨rfl,rfl⟩

theorem pair_projections (e : PairElem) (x y : Value)
    (p : Value) (made : Evaluation.exactValue (.pair e) [x,y] = some p) :
    Evaluation.exactValue (.project e true) [p] = some x ∧
    Evaluation.exactValue (.project e false) [p] = some y := by
  cases e <;> cases x <;> cases y <;> cases made <;> exact ⟨rfl,rfl⟩

theorem boolAnd_from_core {p : Phase} (env : Environment) (a b : Bool) :
    denote env (.boolAnd : Opcode p) [.boolean a, .boolean b] =
      evalBinary .and (.boolean a) (.boolean b) := rfl

theorem boolOr_from_core {p : Phase} (env : Environment) (a b : Bool) :
    denote env (.boolOr : Opcode p) [.boolean a, .boolean b] =
      evalBinary .or (.boolean a) (.boolean b) := rfl

theorem boolNot_from_core {p : Phase} (env : Environment) (a : Bool) :
    denote env (.boolNot : Opcode p) [.boolean a] = evalUnary .not (.boolean a) := rfl

theorem unit_from_core {p : Phase} (m : Core.Module) (fuel : Nat) (values : Values) :
    denote m.declarations.indexed (.unit : Opcode p) [] =
      eval m (fuel + 1) values .unit := rfl

private abbrev SemanticOp := Evaluation.SemanticOp
private abbrev SemanticBlock := Evaluation.SemanticBlock
open Evaluation (runGraph)

/-- The value of a run from the block `pc`, without the rest of its trace. -/
private def valueFrom (blocks : Array SemanticBlock) :
    Nat → Nat → Std.HashMap Ref Value → List Value → Option Value
  | 0, _, _, _ => none
  | fuel + 1, pc, frame, args => do
    let block ← blocks[pc]?
    guard (args.length == block.params.size)
    let mut values := frame
    for (arg, i) in args.zipIdx do
      values := values.insert ⟨pc, i⟩ arg
    for (op, i) in block.ops.toList.zipIdx do
      let vals ← op.args.mapM (values[·]?)
      let value ← op.eval vals
      values := values.insert ⟨pc, block.params.size + i⟩ value
    let edge ← match block.term with
      | .ret _ ref => return ← values[ref]?
      | .jump edge => pure edge
      | .invoke site edge _ => do
        let _ ← site.call (Evaluation.readExtent values)
        pure edge
      | .branch choice yes no => do
        let .boolean b ← values[choice]? | none
        pure (if b then yes else no)
      | .fail .. => none
    valueFrom blocks fuel edge.dest values (← edge.args.mapM (values[·]?))

private theorem trace_valueFrom (blocks : Array SemanticBlock) :
    ∀ (fuel pc : Nat) (frame : Std.HashMap Ref Value) (args : List Value) (seen : Evaluation.Trace),
      (Evaluation.traceGraph.go blocks fuel pc frame args seen).bind Evaluation.Trace.value =
        valueFrom blocks fuel pc frame args
  | 0, _, _, _, _ => rfl
  | fuel + 1, pc, frame, args, seen => by
    rw [Evaluation.traceGraph.go, valueFrom]
    simp only [Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some]
    refine congrArg _ (funext fun block => congrArg _ (funext fun _ => ?_))
    congr 1
    funext _
    congr 1
    funext values
    have next (edge : Edge) (seen : Evaluation.Trace) :
        ((edge.args.mapM (values[·]?)).bind fun args =>
          Evaluation.traceGraph.go blocks fuel edge.dest values args seen).bind Evaluation.Trace.value =
        (edge.args.mapM (values[·]?)).bind fun args => valueFrom blocks fuel edge.dest values args := by
      rw [Option.bind_assoc]
      exact congrArg _ (funext fun args => trace_valueFrom blocks fuel edge.dest values args seen)
    cases block.term with
    | ret _ ref => dsimp only; cases values[ref]? <;> rfl
    | jump edge => exact next edge _
    | invoke site edge _ =>
      dsimp only
      cases site.call (Evaluation.readExtent values) with
      | none => rfl
      | some call => exact next edge _
    | branch choice yes no =>
      dsimp only
      cases values[choice]? with
      | none => rfl
      | some v => cases v with
        | boolean b => exact next (if b then yes else no) _
        | _ => rfl
    | fail => rfl

private theorem runGraph_value (blocks : Array SemanticBlock) (args : List Value) :
    runGraph blocks args = valueFrom blocks (Evaluation.graphSteps blocks) 0 {} args :=
  trace_valueFrom blocks _ 0 {} args {}

private def observeOp {p : Phase} (resolve : Resolver) (env : Environment) (op : Op p) : SemanticOp :=
  ⟨op.args, fun vs => denote env op.code vs resolve⟩

private def observeBlock {p : Phase} (resolve : Resolver) (env : Environment) (b : Block p) : SemanticBlock :=
  ⟨b.params, b.ops.map (observeOp resolve env), b.term, b.ops.toList.flatMap Evaluation.opExtents⟩

def run {p : Phase} (env : Environment) (f : MidIR.Function p) (args : List Value) : Option Value :=
  runGraph (f.blocks.map (observeBlock ⟨fun _ _ => none, fun _ _ => none⟩ env)) args

def runWith {p : Phase} (env : Environment) (f : MidIR.Function p) (resolve : Resolver)
    (args : List Value) : Option Value :=
  runGraph (f.blocks.map (observeBlock resolve env)) args

/-- The evaluator of Core for the binding that the module declares under this
identifier. -/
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

/-- What the operations of a function body resolve at a call depth. -/
abbrev resolver {p : Phase} (m : Module p) (depth : Nat) : Resolver := ⟨invoke m depth, primitiveValue m⟩

theorem checked_lookupKey (sorts : List FiniteSort) (values : List Value) :
    Evaluation.lookupKey sorts values = lookupKey sorts values := by
  induction sorts generalizing values with
  | nil => cases values <;> rfl
  | cons sort sorts ih =>
    cases values with
    | nil => rfl
    | cons v vs => cases v <;> simp only [Evaluation.lookupKey, lookupKey, ih]

private theorem checked_packageFields (values : List Value) :
    values.mapM Evaluation.indexedValue = packageFields values := by
  induction values with
  | nil => rfl
  | cons v vs ih =>
    cases v <;> simp [List.mapM_cons, Evaluation.indexedValue, packageFields, ih]
    cases packageFields vs <;> rfl

private theorem checked_denote {p : Phase} (env : Environment) (op : Opcode p)
    (args : List Value) (resolve : Resolver) : Evaluation.denote env op args resolve = denote env op args resolve := by
  cases op with
  | pack application type witness fields =>
    cases args with
    | nil => rfl
    | cons value values =>
      cases value <;> first | rfl | (simp only [Evaluation.denote, denote, checked_packageFields]
                                     cases packageFields values <;> rfl)
  | shaped effect =>
    simp only [Evaluation.denote, denote, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    split
    next h => rw [guard, ite_eq_left h]; rfl
    next h => rw [guard, ite_eq_right h]; rfl
  | _ => first | rfl | simp [Evaluation.denote, denote, Evaluation.lookupValue, lookupValue, checked_lookupKey]

private theorem checked_observeOp {p : Phase} (resolve : Resolver) (env : Environment) (op : Op p) :
    Evaluation.observeOp resolve env op = observeOp resolve env op := by
  simp [Evaluation.observeOp, observeOp, checked_denote]

theorem checked_runWith {p : Phase} (env : Environment) (f : MidIR.Function p)
    (resolve : Resolver) (args : List Value) :
    Evaluation.runWith env f resolve args = runWith env f resolve args := by
  have ops : Evaluation.observeOp (p := p) resolve env = observeOp resolve env :=
    funext (checked_observeOp resolve env)
  have blocks : Evaluation.observeBlock (p := p) resolve env = observeBlock resolve env := by
    funext b
    simp only [Evaluation.observeBlock, observeBlock, ops]
  simp only [Evaluation.runWith, runWith, blocks]

/-- The executable entry observer uses the same SSA denotation, including
malformed arguments and resolver failures, as the Oracle. -/
theorem checked_invoke {p : Phase} (m : Module p) (depth : Nat) :
    Evaluation.invoke m depth = invoke m depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    funext target args
    simp only [Evaluation.invoke, invoke, ih, checked_runWith]
    rfl

/-- A one-operand block reads the incoming SSA slot and returns the result of
its instruction, including an invalid operand's missing result. -/
theorem runWith_single_operand {p : Phase} (resolve : Resolver) (env : Environment)
    (f : MidIR.Function p) (op : Opcode p) (type : VastitasKernel.MidIR.Ty) (arg : Value)
    (shape : f.blocks = #[⟨#[type], #[⟨op,[⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,1⟩⟩]) :
    runWith env f resolve [arg] = denote env op [arg] resolve := by
  unfold runWith
  rw [shape]
  cases h : denote env op [arg] resolve <;>
    simp [runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, observeBlock, observeOp, guard, h]

/-- The single unary lookup block reads its argument and returns the result
of the lookup. The statement also covers a missing logical result. -/
theorem runWith_unary (resolve : Resolver) {p : Phase} (env : Environment) (s : UnaryLookup) (f : MidIR.Function p)
    (shape : f.blocks = #[s.block p]) (arg : Value) :
    runWith env f resolve [arg] = lookupValue env s.site [arg] := by
  cases p <;> exact runWith_single_operand resolve env f _ _ arg shape

theorem run_unary {p : Phase} (env : Environment) (s : UnaryLookup) (f : MidIR.Function p)
    (shape : f.blocks = #[s.block p]) (arg : Value) :
    run env f [arg] = lookupValue env s.site [arg] := runWith_unary _ _ _ _ shape _

/-- A two-argument SSA block passes its incoming values to its operation in
parameter order and returns precisely the value of that operation. -/
theorem runWith_binary {p : Phase} (resolve : Resolver) (env : Environment) (f : MidIR.Function p) (op : Opcode p)
    (a b : VastitasKernel.MidIR.Ty) (row col : Value)
    (shape : f.blocks = #[⟨#[a,b], #[⟨op,[⟨0,0⟩,⟨0,1⟩]⟩], .ret ⟨0⟩ ⟨0,2⟩⟩]) :
    runWith env f resolve [row,col] = denote env op [row,col] resolve := by
  unfold runWith
  rw [shape]
  cases h : denote env op [row,col] resolve <;>
    simp [runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, observeBlock, observeOp, Std.HashMap.getElem?_insert, guard, h]

theorem run_binary {p : Phase} (env : Environment) (f : MidIR.Function p) (op : Opcode p)
    (a b : VastitasKernel.MidIR.Ty) (row col : Value)
    (shape : f.blocks = #[⟨#[a,b], #[⟨op,[⟨0,0⟩,⟨0,1⟩]⟩], .ret ⟨0⟩ ⟨0,2⟩⟩]) :
    run env f [row,col] = denote env op [row,col] :=
  runWith_binary _ env f op a b row col shape

/-- The second argument can also occur first in the opcode's actual SSA operands. -/
theorem run_binary_swapped {p : Phase} (env : Environment) (f : MidIR.Function p) (op : Opcode p)
    (a b : VastitasKernel.MidIR.Ty) (row col : Value)
    (shape : f.blocks = #[⟨#[b,a], #[⟨op,[⟨0,1⟩,⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,2⟩⟩]) :
    run env f [col,row] = denote env op [row,col] := by
  unfold run
  rw [shape]
  cases h : denote env op [row,col] <;>
    simp [runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, observeBlock, observeOp, Std.HashMap.getElem?_insert, guard, h]

/-- A single unary call block invokes its exact target with the entry argument
and returns that result, including a failed resolution. -/
theorem runWith_call {p : Phase} (env : Environment) (resolve : Resolver) (f : MidIR.Function p)
    (target : CallTarget) (ty : VastitasKernel.MidIR.Ty) (arg : Value)
    (shape : f.blocks = #[⟨#[ty], #[⟨.call target,[⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,1⟩⟩]) :
    runWith env f resolve [arg] = resolve target [arg] := by
  unfold runWith
  rw [shape]
  cases found : resolve target [arg] <;>
    simp [runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, observeBlock, observeOp, denote, guard, found]

theorem runWith_intLiteral {p : Phase} (env : Environment) (resolve : Resolver)
    (f : MidIR.Function p) (lit : IntLiteral) (shape : f.blocks = #[lit.block p]) :
    runWith env f resolve [] = some (.integer lit.value) := by
  simp [runWith, shape, runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, IntLiteral.block, observeBlock, observeOp, denote, guard]

theorem runWith_boolParam {p : Phase} (env : Environment) (resolve : Resolver) (f : MidIR.Function p)
    (arg : Bool) (shape : f.blocks = #[⟨#[.bool],#[],.ret ⟨0⟩ ⟨0,0⟩⟩]) :
    runWith env f resolve [.boolean arg] = some (.boolean arg) := by
  simp [runWith, shape, runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, observeBlock, guard]

theorem runWith_boolConst {p : Phase} (env : Environment) (resolve : Resolver) (f : MidIR.Function p)
    (arg b : Bool) (shape : f.blocks = #[⟨#[.bool],#[⟨.boolean b,[]⟩],.ret ⟨0⟩ ⟨0,1⟩⟩]) :
    runWith env f resolve [.boolean arg] = some (.boolean b) := by
  simp [runWith, shape, runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, observeBlock, observeOp, denote, guard]

/-- Both actual predecessors feed the join argument. The condition must be
the result returned by the linked resolver for this exact target and operand. -/
theorem runWith_callBranch {p : Phase} (env : Environment) (resolve : Resolver) (f : MidIR.Function p)
    (target : CallTarget) (arg choice : Bool) (yes no : Int)
    (selected : resolve target [.boolean arg] = some (.boolean choice))
    (shape : f.blocks = #[
      ⟨#[], #[⟨.boolean arg,[]⟩,⟨.call target,[⟨0,0⟩]⟩], .branch ⟨0,1⟩ ⟨1,⟨0⟩,[]⟩ ⟨2,⟨0⟩,[]⟩⟩,
      ⟨#[], #[⟨.integer yes,[]⟩], .jump ⟨3,⟨1⟩,[⟨1,0⟩]⟩⟩,
      ⟨#[], #[⟨.integer no,[]⟩], .jump ⟨3,⟨2⟩,[⟨2,0⟩]⟩⟩,
      ⟨#[.int], #[], .ret ⟨3⟩ ⟨3,0⟩⟩]) :
    runWith env f resolve [] = some (.integer (if choice then yes else no)) := by
  cases choice <;> simp [runWith, shape, runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, observeBlock, observeOp,
    denote, guard, selected]

/-- The two branch arguments occupy distinct entry slots. Their types agree,
so reversing them can change the observed value without breaking the SSA types. -/
theorem runWith_parameterBranch {p : Phase} (env : Environment) (resolve : Resolver)
    (f : MidIR.Function p) (choice : Bool) (y n : Int)
    (shape : f.blocks = #[
      ⟨#[.bool,.int,.int], #[], .branch ⟨0,0⟩ ⟨1,⟨0⟩,[]⟩ ⟨2,⟨0⟩,[]⟩⟩,
      ⟨#[], #[], .jump ⟨3,⟨1⟩,[⟨0,1⟩]⟩⟩,
      ⟨#[], #[], .jump ⟨3,⟨2⟩,[⟨0,2⟩]⟩⟩,
      ⟨#[.int], #[], .ret ⟨3⟩ ⟨3,0⟩⟩]) :
    runWith env f resolve [.boolean choice,.integer y,.integer n] =
      some (.integer (if choice then y else n)) := by
  cases choice <;> simp [runWith, shape, runGraph_value, valueFrom, Evaluation.graphSteps, Terminator.back?, observeBlock, Std.HashMap.getElem?_insert, Std.HashMap.getElem_insert, Ref.mk.injEq, guard]

/-- A successful, pointwise translation preserves the observations of the
whole array. The same lemma applies to instruction sequences and to blocks. -/
private theorem mapM_observes {α β γ : Type} (f : α → Option β) (a : α → γ) (b : β → γ)
    (sound : ∀ x y, f x = some y → b y = a x)
    (xs : Array α) (ys : Array β) (h : xs.mapM f = some ys) :
    ys.map b = xs.map a := by
  have listResult (vs : List α) (ws : List β) (ok : vs.mapM f = some ws) :
      ws.map b = vs.map a := by
    induction vs generalizing ws with
    | nil => simp at ok; subst ws; rfl
    | cons x tail ih =>
      cases hx : f x with
      | none => simp [List.mapM_cons, hx] at ok
      | some y =>
        cases ht : tail.mapM f with
        | none => simp [List.mapM_cons, hx, ht] at ok
        | some rest =>
          simp [List.mapM_cons, hx, ht] at ok
          subst ws
          simp [sound x y hx, ih rest ht]
  apply Array.toList_inj.mp
  have lists := congrArg (Option.map Array.toList) h
  have mapped : xs.toList.mapM f = some ys.toList := by
    simpa only [← Array.toList_mapM, Functor.map, Option.map_some] using lists
  simpa using listResult _ _ mapped

private theorem execute_op (resolve : Resolver) (env : Environment) (x : Op .optimization) (y : Op .execution)
    (h : x.execute env = some y) : observeOp resolve env y = observeOp resolve env x := by
  cases hc : x.code.execute env with
  | none => simp [Op.execute, hc] at h
  | some code =>
    simp [Op.execute, hc] at h
    subst y
    simp only [observeOp]
    rw [show (fun vs => denote env code vs resolve) = (fun vs => denote env x.code vs resolve) from
      funext fun args => execute_denote_with resolve env _ _ args hc]

/-- An operation that reads extents of storage has no execution form of its own. -/
private theorem execute_extents (env : Environment) (x : Op .optimization) (y : Op .execution)
    (h : x.execute env = some y) : Evaluation.opExtents y = Evaluation.opExtents x := by
  obtain ⟨code, args⟩ := x
  cases hc : code.execute env with
  | none => simp [Op.execute, hc] at h
  | some out =>
    simp [Op.execute, hc] at h
    subst y
    have none (op : Opcode .execution) (args : List Ref) : Evaluation.opExtents ⟨op, args⟩ = [] := by
      cases op <;> rfl
    rw [none]
    cases code <;> first | rfl | cases hc

private theorem execute_block (resolve : Resolver) (env : Environment) (x : Block .optimization) (y : Block .execution)
    (h : x.execute env = some y) : observeBlock resolve env y = observeBlock resolve env x := by
  cases ho : x.ops.mapM (Op.execute env) with
  | none => simp [Block.execute, ho] at h
  | some ops =>
    simp [Block.execute, ho] at h
    subst y
    have extents := congrArg (fun rows => rows.toList.flatten)
      (mapM_observes _ _ _ (execute_extents env) _ _ ho)
    simp only [Array.toList_map, ← List.flatMap_def] at extents
    simp only [observeBlock, mapM_observes _ _ _ (execute_op resolve env) _ _ ho, extents]

/-- For every successfully converted finite function and all arguments, Opt
and Exec return the same value or the same failure. This includes joins and
non-taken branches, without assuming that a particular sample was run. -/
theorem execute_run_with (resolve : Resolver) (env : Environment) (f : MidIR.Function .optimization)
    (out : MidIR.Function .execution) (h : f.execute env = some out) (args : List Value) :
    runWith env out resolve args = runWith env f resolve args := by
  simp only [MidIR.Function.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, blocks, hb, _, _, ho⟩ := h
  cases Option.some.inj ho
  simp [runWith, mapM_observes _ _ _ (execute_block resolve env) _ _ hb]

theorem execute_run (env : Environment) (f : MidIR.Function .optimization)
    (out : MidIR.Function .execution) (h : f.execute env = some out) (args : List Value) :
    run env out args = run env f args := execute_run_with _ env f out h args

/-- The observable identity and signature stay attached to the computation
when the array of functions is transformed. This projection observes functions in isolation. -/
structure FunctionObservation where
  family : Namespace.FunctionId
  specialization : FunctionSource.Compiler.Key
  coreId : Nat
  params : Array VastitasKernel.MidIR.Ty
  result : VastitasKernel.MidIR.Ty
  apply : List Value → Option Value

def observeFunction {p : Phase} (env : Environment) (f : MidIR.Function p) : FunctionObservation :=
  ⟨f.id, f.specialization, f.coreId, f.params, f.result, run env f⟩

private theorem execute_function (env : Environment) (x : MidIR.Function .optimization)
    (y : MidIR.Function .execution) (h : x.execute env = some y) :
    observeFunction env y = observeFunction env x := by
  have hr := funext (execute_run env x y h)
  simp only [MidIR.Function.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, ho⟩ := h
  cases Option.some.inj ho
  simp [observeFunction, hr]

/-- Every admitted array of singleton functions retains the complete revision,
nominal declarations, entry, function order, identities and results. -/
theorem execute_module (x : Module .optimization) (y : Module .execution)
    (h : x.execute = some y) :
    y.revision = x.revision ∧ y.env = x.env ∧ y.entry = x.entry ∧
    y.functions.map (observeFunction y.env) = x.functions.map (observeFunction x.env) := by
  simp only [Module.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, functions, hfs, ho⟩ := h
  cases Option.some.inj ho
  exact ⟨rfl, rfl, rfl, mapM_observes _ _ _ (execute_function x.env) _ _ hfs⟩

private def linked {p : Phase} (env : Environment) (resolve : Resolver) (f : MidIR.Function p) :=
  (f.target, runWith env f resolve)

private theorem execute_link (resolve : Resolver) (env : Environment) (x : MidIR.Function .optimization)
    (y : MidIR.Function .execution) (h : x.execute env = some y) :
    linked env resolve y = linked env resolve x := by
  have result := funext (execute_run_with resolve env x y h)
  simp only [MidIR.Function.execute, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, ho⟩ := h
  cases Option.some.inj ho
  simp [linked, result, MidIR.Function.target]

private def applyLinked (symbols : Array (CallTarget × (List Value → Option Value))) :
    CallTarget → List Value → Option Value :=
  fun target args => do
    let (selected, apply) ← symbols[target.symbol]?
    guard (decide (selected = target))
    apply args

private theorem invoke_succ {p : Phase} (m : Module p) (depth : Nat) :
    invoke m (depth + 1) = applyLinked (m.functions.map (linked m.env ⟨invoke m depth, primitiveValue m⟩)) := by
  funext target args
  cases hs : m.functions[target.symbol]? <;> simp [invoke, applyLinked, Array.getElem?_map, hs, linked]

/-- For any fuel, target and argument list, Opt and Exec agree on resolved
calls throughout the module, including missing symbols and ABI mismatches. -/
theorem execute_invoke (x : Module .optimization) (y : Module .execution)
    (h : x.execute = some y) (depth : Nat) : invoke y depth = invoke x depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rw [invoke_succ y, invoke_succ x, ih]
    apply congrArg applyLinked
    simp only [Module.execute, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, fs, mapped, ho⟩ := h
    cases Option.some.inj ho
    exact mapM_observes _ _ _ (execute_link _ x.env) _ _ mapped

end VastitasOracle.MidIR
