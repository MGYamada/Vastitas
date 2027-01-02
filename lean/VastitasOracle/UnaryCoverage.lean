import VastitasKernel.MidIR.Lower
import VastitasOracle.StaticCallCoverage
import VastitasOracle.IndexedProgramSafety

set_option autoImplicit false

namespace VastitasOracle.MidIR
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.IndexedValueSafety (represented_format real_value)

/-- A signed literal folds to an integer constant. Other integer operands
use the runtime negation opcode and Boolean negation has its own opcode. Each
represented scalar type has its own negation. A step on an option has one tag
for every payload type. The vector without an item and the number of the
items of a vector are the steps on a vector with one operand. A literal of an
integer type of a fixed width is a constant of an `Int` or of a `Nat`, and
`int(x)` of a value of such a type without a sign is the conversion of a
`Nat`. A step on a result has one tag for every pair of types of its parts.
A step on an `IOError` has the tag of its operation: one for each constructor,
one for the tag and one for each part. A string literal is a constant with
one tag for every literal, and each size of a string has its tag. -/
def unaryTags : List String :=
  [(unaryCode .optimization .not (.pure .bool)).tag, (unaryCode .optimization .neg (.pure .int)).tag,
    (Opcode.integer (p := .optimization) 0).tag,
    (unaryCode .optimization .neg (.pure (.real .binary32))).tag,
    (unaryCode .optimization .neg (.pure (.real .binary64))).tag] ++
    ([BinaryFloat.Format.binary32,.binary64].flatMap fun f =>
      [ScalarMap.ofInt,.floor,.abs,.component false,.component true].map fun k =>
        (unaryCode .optimization (.scalar f k) (Core.scalarOperand f k)).tag) ++
    ([OptionOp.none,.some,.isSome,.get].map fun step => (Opcode.optionOp (p := .optimization) .int step).tag) ++
    ([VecOp.new,.len].map fun step => (Opcode.vecOp (p := .optimization) .int step).tag) ++
    [(Opcode.natural (p := .optimization) 0).tag, (Opcode.exactOp (p := .optimization) .natToInt).tag] ++
    ([ResultOp.ok,.err,.isOk,.getOk,.getErr].map fun step =>
      (Opcode.resultOp (p := .optimization) .int .int step).tag) ++
    (VastitasKernel.IOFault.all.map fun tag => (Opcode.exactOp (p := .optimization) (.fault tag)).tag) ++
    [(Opcode.exactOp (p := .optimization) .faultTag).tag] ++
    (VastitasKernel.IOPart.all.map fun part => (Opcode.exactOp (p := .optimization) (.faultPart part)).tag) ++
    [(Opcode.text (p := .optimization) "").tag] ++
    ([TextOp.bytes,.scalars].map fun step => (Opcode.textOp (p := .optimization) step).tag)

/-- The steps on an option, with the types of the operand and of the result. -/
def OptionShape (op : UnaryOp) (l out : Core.DataType) : Prop :=
  (∃ payload, op = .absent payload ∧ l = .pure .unit ∧ out = .pure (.option payload)) ∨
  (∃ payload, op = .present ∧ l = .pure payload ∧ out = .pure (.option payload)) ∨
  (∃ payload, op = .isPresent ∧ l = .pure (.option payload) ∧ out = .pure .bool) ∨
  (∃ payload, op = .payload payload ∧ l = .pure (.option payload) ∧ out = .pure payload)

/-- The steps on a vector with one operand, with the types of the operand and
of the result. -/
def VecShape (op : UnaryOp) (l out : Core.DataType) : Prop :=
  (∃ element, op = .emptyVec element ∧ l = .pure .unit ∧ out = .pure (.vec element)) ∨
  (∃ element, op = .length ∧ l = .pure (.vec element) ∧ out = .pure .nat)

/-- The steps on a result, with the types of the operand and of the result. -/
def ResultShape (op : UnaryOp) (l out : Core.DataType) : Prop :=
  (∃ value error, op = .success error ∧ l = .pure value ∧ out = .pure (.result value error)) ∨
  (∃ value error, op = .failure value ∧ l = .pure error ∧ out = .pure (.result value error)) ∨
  (∃ value error, op = .isSuccess ∧ l = .pure (.result value error) ∧ out = .pure .bool) ∨
  (∃ value error, op = .successValue value error ∧ l = .pure (.result value error) ∧ out = .pure value) ∨
  (∃ value error, op = .failureValue value error ∧ l = .pure (.result value error) ∧ out = .pure error)

/-- The steps on an `IOError` with one operand, with the types of the operand
and of the result: a constructor with its part, the tag and a part. -/
def FaultShape (op : UnaryOp) (l out : Core.DataType) : Prop :=
  (∃ part : VastitasKernel.IOPart, op = .fault part.fault ∧ l = .pure part.type ∧ out = .pure .ioError) ∨
  (op = .faultTag ∧ l = .pure .ioError ∧ out = .pure .nat) ∨
  (∃ part, op = .faultPart part ∧ l = .pure .ioError ∧ out = .pure part.type)

/-- The sizes of a string, with the types of the operand and of the result:
the number of its bytes and the number of its scalars. -/
def TextShape (op : UnaryOp) (l out : Core.DataType) : Prop :=
  (op = .byteLength ∨ op = .scalarLength) ∧ l = .pure .string ∧ out = .pure .nat

/-- The operand type of an accepted application selects the instruction. -/
private theorem unary_shapes {op : UnaryOp} {l out : Core.DataType} (instruction : unaryInstruction op = true)
    (typed : Core.Typing.UnaryTyping op l out) :
    (∃ f k, op = .scalar f k ∧ l = Core.scalarOperand f k ∧ out = Core.scalarResult f k) ∨
    OptionShape op l out ∨ VecShape op l out ∨ ResultShape op l out ∨ FaultShape op l out ∨
    TextShape op l out ∨
    (∃ kind, op = .widen kind ∧ kind.signed = false ∧ l = .pure (.fixed kind) ∧ out = .pure .int) ∨
    (out = l ∧ ((op = .not ∧ l = .pure .bool) ∨ (op = .neg ∧ l = .pure .int) ∨
      ∃ f, op = .neg ∧ l = .pure (.real f))) := by
  cases op
  case scalar f k => exact .inl ⟨f,k,rfl,typed⟩
  case literal kind value => cases instruction
  case encode kind => cases instruction
  case decode kind => cases instruction
  case widen kind =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨kind, rfl, by simpa [unaryInstruction] using instruction, rfl, rfl⟩))))))
  case not => obtain ⟨rfl, rfl⟩ := typed; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩))))))
  case emptyVec element =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inr (.inl (.inl ⟨element, rfl, rfl, rfl⟩)))
  case length =>
    obtain ⟨holds, rfl⟩ := typed
    cases l with
    | pure type =>
      cases type with
      | vec element => exact .inr (.inr (.inl (.inr ⟨element, rfl, rfl, rfl⟩)))
      | _ => cases holds
    | _ => cases holds
  case neg =>
    obtain ⟨rfl | h, rfl⟩ := typed
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩))))))
    · obtain ⟨f, rfl⟩ := represented_format h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, .inr (.inr ⟨f, rfl, rfl⟩)⟩))))))
  case absent payload =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inl (.inl ⟨payload, rfl, rfl, rfl⟩))
  case present =>
    cases l <;> cases typed
    exact .inr (.inl (.inr (.inl ⟨_, rfl, rfl, rfl⟩)))
  case isPresent =>
    obtain ⟨holds, rfl⟩ := typed
    cases l with
    | pure type =>
      cases type with
      | option payload => exact .inr (.inl (.inr (.inr (.inl ⟨payload, rfl, rfl, rfl⟩))))
      | _ => cases holds
    | _ => cases holds
  case payload type =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inl (.inr (.inr (.inr ⟨type, rfl, rfl, rfl⟩))))
  case success error =>
    cases l <;> cases typed
    exact .inr (.inr (.inr (.inl (.inl ⟨_, error, rfl, rfl, rfl⟩))))
  case failure value =>
    cases l <;> cases typed
    exact .inr (.inr (.inr (.inl (.inr (.inl ⟨value, _, rfl, rfl, rfl⟩)))))
  case isSuccess =>
    obtain ⟨holds, rfl⟩ := typed
    cases l with
    | pure type =>
      cases type with
      | result value error =>
        exact .inr (.inr (.inr (.inl (.inr (.inr (.inl ⟨value, error, rfl, rfl, rfl⟩))))))
      | _ => cases holds
    | _ => cases holds
  case successValue value error =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl ⟨value, error, rfl, rfl, rfl⟩)))))))
  case failureValue value error =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr ⟨value, error, rfl, rfl, rfl⟩)))))))
  case fault tag =>
    obtain ⟨rfl, rfl⟩ := typed
    have held : ∀ part : VastitasKernel.IOPart, tag = part.fault →
        FaultShape (.fault tag) (.pure tag.operand) (.pure .ioError) := by
      rintro part rfl
      exact .inl ⟨part, rfl, by cases part <;> rfl, rfl⟩
    cases tag
    case invalidUtf8 => exact .inr (.inr (.inr (.inr (.inl (held .invalidUtf8 rfl)))))
    case readFault => exact .inr (.inr (.inr (.inr (.inl (held .readFault rfl)))))
    case writeFault => exact .inr (.inr (.inr (.inr (.inl (held .writeFault rfl)))))
    case os => exact .inr (.inr (.inr (.inr (.inl (held .os rfl)))))
    case kind => exact .inr (.inr (.inr (.inr (.inl (held .kind rfl)))))
    all_goals cases instruction
  case faultTag =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inr (.inr (.inr (.inl (.inr (.inl ⟨rfl, rfl, rfl⟩))))))
  case faultPart part =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inr (.inr (.inr (.inl (.inr (.inr ⟨part, rfl, rfl, rfl⟩))))))
  case text value => cases instruction
  case byteLength =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, rfl, rfl⟩)))))
  case scalarLength =>
    obtain ⟨rfl, rfl⟩ := typed
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.inr rfl, rfl, rfl⟩)))))

/-- A step on an option has its tag among the tags of a unary operator. -/
private theorem option_tag (payload : MidIR.Ty) (step : OptionOp) :
    (Opcode.optionOp (p := .optimization) payload step).tag ∈ unaryTags := by
  have all : ∀ step : OptionOp, (step.name ++ ".v1") ∈ unaryTags := by
    intro step
    cases step <;> decide
  exact all step

/-- A step on an option reads one operand. -/
private theorem option_arity (env : Environment) (phase : Phase) (payload : MidIR.Ty) (step : OptionOp)
    (r : Resolver) (args : List Value) (wrong : args.length ≠ 1) :
    denote env (.optionOp (p := phase) payload step) args r = none := by
  rcases args with _ | ⟨v, _ | ⟨w, rest⟩⟩
  · cases step <;> rfl
  · cases wrong rfl
  · cases step <;> cases v <;> rfl

/-- A step on a result has its tag among the tags of a unary operator. -/
private theorem result_tag (value error : MidIR.Ty) (step : ResultOp) :
    (Opcode.resultOp (p := .optimization) value error step).tag ∈ unaryTags := by
  have all : ∀ step : ResultOp, (step.name ++ ".v1") ∈ unaryTags := by
    intro step
    cases step <;> decide
  exact all step

/-- A step on a result reads one operand. -/
private theorem result_arity (env : Environment) (phase : Phase) (value error : MidIR.Ty) (step : ResultOp)
    (r : Resolver) (args : List Value) (wrong : args.length ≠ 1) :
    denote env (.resultOp (p := phase) value error step) args r = none := by
  rcases args with _ | ⟨v, _ | ⟨w, rest⟩⟩
  · cases step <;> rfl
  · cases wrong rfl
  · cases step <;> cases v <;> rfl

/-- A step on a result of two pure types is a valid instruction. -/
private theorem result_valid (env : Environment) (phase : Phase) (value error : Core.PureType) (step : ResultOp) :
    (Opcode.resultOp (p := phase) (Ty.ofPure value) (Ty.ofPure error) step).valid env = true := by
  show ((Ty.ofPure value).valid env && (Ty.ofPure error).valid env) = true
  rw [Ty.ofPure_valid, Ty.ofPure_valid]
  rfl

/-- A step on a vector with one operand has its tag among the tags of a unary
operator. -/
private theorem vec_tag (element : VecElem) (step : VecOp) (unary : step = .new ∨ step = .len) :
    (Opcode.vecOp (p := .optimization) element step).tag ∈ unaryTags := by
  cases element
  rcases unary with rfl | rfl <;> decide

/-- Such a step reads one operand. -/
private theorem vec_arity (env : Environment) (phase : Phase) (element : VecElem) (step : VecOp)
    (unary : step = .new ∨ step = .len) (r : Resolver) (args : List Value) (wrong : args.length ≠ 1) :
    denote env (.vecOp (p := phase) element step) args r = none := by
  rcases args with _ | ⟨v, _ | ⟨w, rest⟩⟩
  · rcases unary with rfl | rfl <;> rfl
  · cases wrong rfl
  · rcases unary with rfl | rfl <;> cases v <;> rfl

/-- A step on a vector with one operand computes the value of its operator of
Core. -/
theorem vec_from_core (env : Environment) (phase : Phase) (op : UnaryOp) (l out : Core.DataType)
    (shape : VecShape op l out) (v : Value) (r : Resolver) :
    denote env (unaryCode phase op l) [v] r = evalUnary op v := by
  rcases shape with ⟨element, rfl, rfl, _⟩ | ⟨element, rfl, rfl, _⟩
  all_goals cases v <;> rfl

/-- A pure type of Core has one type of MidIR. -/
private theorem pure_type (type : Core.PureType) : Ty.ofCore (.pure type) = some (Ty.ofPure type) := by
  cases type <;> rfl

/-- The default value of a type of MidIR is the default value of its pure type. -/
theorem default_from_core (type : Core.PureType) :
    Evaluation.defaultValue (Ty.ofPure type) = Value.default type := by
  induction type with
  | pair element => cases element <;> rfl
  | fixed kind => cases kind <;> rfl
  | result value error same _ => exact congrArg Value.success same
  | _ => rfl

/-- A step on an option computes the value of its operator of Core. The read
of a payload gives the same default value for an option without a value. -/
theorem option_from_core (env : Environment) (phase : Phase) (op : UnaryOp) (l out : Core.DataType)
    (shape : OptionShape op l out) (v : Value) (r : Resolver) :
    denote env (unaryCode phase op l) [v] r = evalUnary op v := by
  rcases shape with ⟨payload, rfl, rfl, _⟩ | ⟨payload, rfl, rfl, _⟩ | ⟨payload, rfl, rfl, _⟩ | ⟨payload, rfl, rfl, _⟩
  all_goals cases v <;> first | rfl | exact congrArg some (default_from_core _)

/-- A step on an `IOError` has its tag among the tags of a unary operator. -/
private theorem fault_tag (step : ExactOp)
    (named : (∃ tag, step = .fault tag) ∨ step = .faultTag ∨ ∃ part, step = .faultPart part) :
    (Opcode.exactOp (p := .optimization) step).tag ∈ unaryTags := by
  rcases named with ⟨tag, rfl⟩ | rfl | ⟨part, rfl⟩
  · cases tag <;> decide
  · decide
  · cases part <;> decide

/-- A step on an `IOError` computes the value of its operator of Core. The
read of a part gives the same default value for another constructor. -/
theorem fault_from_core (env : Environment) (phase : Phase) (op : UnaryOp) (l out : Core.DataType)
    (shape : FaultShape op l out) (v : Value) (r : Resolver) :
    denote env (unaryCode phase op l) [v] r = evalUnary op v := by
  rcases shape with ⟨part, rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨part, rfl, rfl, _⟩
  · cases part <;> rfl
  · cases v <;> rfl
  · cases v <;> rfl

/-- A size of a string has its tag among the tags of a unary operator. -/
private theorem text_tag (step : TextOp) (unary : step = .bytes ∨ step = .scalars) :
    (Opcode.textOp (p := .optimization) step).tag ∈ unaryTags := by
  rcases unary with rfl | rfl <;> decide

/-- A size of a string computes the value of its operator of Core. -/
theorem text_from_core (env : Environment) (phase : Phase) (op : UnaryOp) (l out : Core.DataType)
    (shape : TextShape op l out) (v : Value) (r : Resolver) :
    denote env (unaryCode phase op l) [v] r = evalUnary op v := by
  obtain ⟨rfl | rfl, rfl, _⟩ := shape <;> cases v <;> rfl

/-- A step on a result computes the value of its operator of Core. The read of
a part gives the same default value for a result that holds the other part. -/
theorem result_from_core (env : Environment) (phase : Phase) (op : UnaryOp) (l out : Core.DataType)
    (shape : ResultShape op l out) (v : Value) (r : Resolver) :
    denote env (unaryCode phase op l) [v] r = evalUnary op v := by
  rcases shape with ⟨value, error, rfl, rfl, _⟩ | ⟨value, error, rfl, rfl, _⟩ | ⟨value, error, rfl, rfl, _⟩ |
    ⟨value, error, rfl, rfl, _⟩ | ⟨value, error, rfl, rfl, _⟩
  all_goals cases v <;> first | rfl | exact congrArg some (default_from_core _)

theorem scalar_from_core (env : Environment) (phase : Phase) (f : BinaryFloat.Format)
    (k : ScalarMap) (v : Value) (r : Resolver) :
    denote env (.realOp (p := phase) f (.scalar k)) [v] r = evalUnary (.scalar f k) v := rfl

/-- A step that is one instruction on its operand computes the value of its
operator of Core. A literal of an integer type of a fixed width is a constant
after its operand, with the value of the step for every value of the operand.
`int(x)` of a value of such a type with a sign appends no instruction, and the
step gives the value of its operand. A step of an error type of one number
appends no instruction either: the value of the type is its number. A
constructor of `IOError` without a part and a string literal are constants
after their operands, as the literal of an integer type is. -/
theorem unary_constructor_coverage (m : Core.Module) (op : UnaryOp) (arg : Core.Term)
    (ann : Core.Result) (vs : Values) (fuel : Nat) (resolve : Resolver) (world : World) :
    LowersUnary op arg ann ∧
    (unaryInstruction op = true → Core.Typing.UnaryTyping op arg.result.type ann.type →
      (unaryCode .optimization op arg.result.type).tag ∈ unaryTags ∧
      (unaryCode .optimization op arg.result.type).execute m.declarations.indexed =
        some (unaryCode .execution op arg.result.type) ∧
      ∀ phase, let code := unaryCode phase op arg.result.type
        code.valid m.declarations.indexed = true ∧ code.operands.length = 1 ∧
        (Ty.ofCore arg.result.type).map (fun t => [t]) = some code.operands ∧ Ty.ofCore ann.type = some code.result ∧
        (∀ v, ValueHasType m.declarations world v arg.result.type →
          denote m.declarations.indexed code [v] resolve = evalUnary op v ∧
          (eval m fuel vs arg = some v →
            denote m.declarations.indexed code [v] resolve = eval m (fuel+1) vs (.unary op arg ann))) ∧
        ∀ args, args.length ≠ 1 → denote m.declarations.indexed code args resolve = none) ∧
    (∀ (lit : IntLiteral) (h : Core.Term.unary op arg ann = lit.term),
      IntLiteral.inspect (.unary op arg ann) = some ⟨lit, h⟩ →
      ∀ phase, let code := Opcode.integer (p := phase) lit.value
        code.tag ∈ unaryTags ∧ code.valid m.declarations.indexed = true ∧ code.operands = [] ∧
        code.result = .int ∧ denote m.declarations.indexed code [] resolve =
          eval m (fuel+2) vs (.unary op arg ann)) ∧
    (∀ kind value, op = .literal kind value → Core.Typing.UnaryTyping op arg.result.type ann.type →
      ∀ phase, let code := fixedConstant (phase := phase) kind value
        code.tag ∈ unaryTags ∧ code.valid m.declarations.indexed = true ∧ code.operands = [] ∧
        Ty.ofCore ann.type = some code.result ∧
        ∀ v, ValueHasType m.declarations world v arg.result.type → eval m fuel vs arg = some v →
          denote m.declarations.indexed code [] resolve = eval m (fuel+1) vs (.unary op arg ann)) ∧
    (∀ kind, op = .widen kind → kind.signed = true → Core.Typing.UnaryTyping op arg.result.type ann.type →
      Ty.ofCore ann.type = Ty.ofCore arg.result.type ∧
      ∀ v, ValueHasType m.declarations world v arg.result.type → eval m fuel vs arg = some v →
        eval m (fuel+1) vs (.unary op arg ann) = some v) ∧
    (∀ kind, op = .encode kind ∨ op = .decode kind → Core.Typing.UnaryTyping op arg.result.type ann.type →
      Ty.ofCore ann.type = Ty.ofCore arg.result.type ∧
      ∀ v, ValueHasType m.declarations world v arg.result.type → eval m fuel vs arg = some v →
        eval m (fuel+1) vs (.unary op arg ann) = some v) ∧
    (∀ tag, op = .fault tag → tag.part? = none → Core.Typing.UnaryTyping op arg.result.type ann.type →
      ∀ phase, let code := Opcode.exactOp (p := phase) (.fault tag)
        code.tag ∈ unaryTags ∧ code.valid m.declarations.indexed = true ∧ code.operands = [] ∧
        Ty.ofCore ann.type = some code.result ∧
        ∀ v, ValueHasType m.declarations world v arg.result.type → eval m fuel vs arg = some v →
          denote m.declarations.indexed code [] resolve = eval m (fuel+1) vs (.unary op arg ann)) ∧
    (∀ value, op = .text value → Core.Typing.UnaryTyping op arg.result.type ann.type →
      ∀ phase, let code := Opcode.text (p := phase) value
        code.tag ∈ unaryTags ∧ code.valid m.declarations.indexed = true ∧ code.operands = [] ∧
        Ty.ofCore ann.type = some code.result ∧
        ∀ v, ValueHasType m.declarations world v arg.result.type → eval m fuel vs arg = some v →
          denote m.declarations.indexed code [] resolve = eval m (fuel+1) vs (.unary op arg ann)) := by
  refine ⟨lowers_unary .., ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro instruction typed
    have observed : ∀ {code : Option Value} {v : Value}, code = evalUnary op v →
        code = evalUnary op v ∧ (eval m fuel vs arg = some v → code = eval m (fuel+1) vs (.unary op arg ann)) := by
      intro code v equal
      refine ⟨equal, fun evaluated => ?_⟩
      rw [eval, evaluated, equal]; rfl
    rcases unary_shapes instruction typed with
      ⟨f,k,rfl,input,output⟩ | option | vec | outcome | fault | text | ⟨kind, rfl, unsigned, input, output⟩ |
      ⟨same,shape⟩
    · rw [input,output]
      refine ⟨?_, rfl, fun phase => ⟨rfl, ?_, ?_, ?_, fun v _ => observed (scalar_from_core ..), ?_⟩⟩
      · cases f <;> cases k with
        | component im => cases im <;> decide
        | _ => decide
      · cases k <;> rfl
      · cases k <;> rfl
      · cases k <;> rfl
      · rintro (_ | ⟨v, _ | ⟨w, rest⟩⟩) wrong
        · rfl
        · cases wrong rfl
        · rfl
    · have computes := fun phase v => option_from_core m.declarations.indexed phase op _ _ option v resolve
      rcases option with ⟨payload, rfl, input, output⟩ | ⟨payload, rfl, input, output⟩ |
        ⟨payload, rfl, input, output⟩ | ⟨payload, rfl, input, output⟩
      all_goals
        rw [input] at computes
        rw [input, output]
        refine ⟨option_tag _ _, rfl, fun phase =>
          ⟨Ty.ofPure_valid _ _, rfl, ?_, ?_, fun v _ => observed (computes phase v),
            fun args wrong => option_arity _ _ _ _ _ args wrong⟩⟩
        · first | rfl | (rw [pure_type]; rfl)
        · first | rfl | exact pure_type _
    · have computes := fun phase v => vec_from_core m.declarations.indexed phase op _ _ vec v resolve
      rcases vec with ⟨element, rfl, input, output⟩ | ⟨element, rfl, input, output⟩
      all_goals
        rw [input] at computes
        rw [input, output]
        cases element
        exact ⟨vec_tag _ _ (by simp), rfl, fun phase =>
          ⟨rfl, rfl, rfl, rfl, fun v _ => observed (computes phase v),
            fun args wrong => vec_arity _ _ _ _ (by simp) _ args wrong⟩⟩
    · have computes := fun phase v => result_from_core m.declarations.indexed phase op _ _ outcome v resolve
      rcases outcome with ⟨value, error, rfl, input, output⟩ | ⟨value, error, rfl, input, output⟩ |
        ⟨value, error, rfl, input, output⟩ | ⟨value, error, rfl, input, output⟩ |
        ⟨value, error, rfl, input, output⟩
      all_goals
        rw [input] at computes
        rw [input, output]
        refine ⟨result_tag _ _ _, rfl, fun phase =>
          ⟨result_valid _ phase value error _, rfl, ?_, ?_, fun v _ => observed (computes phase v),
            fun args wrong => result_arity _ _ _ _ _ _ args wrong⟩⟩
        · first | rfl | (rw [pure_type]; rfl)
        · first | rfl | exact pure_type _
    · have computes := fun phase v => fault_from_core m.declarations.indexed phase op _ _ fault v resolve
      rcases fault with ⟨part, rfl, input, output⟩ | ⟨rfl, input, output⟩ | ⟨part, rfl, input, output⟩
      · rw [input] at computes
        rw [input, output]
        refine ⟨fault_tag _ (.inl ⟨_, rfl⟩), rfl, fun phase =>
          ⟨rfl, ?_, ?_, rfl, fun v _ => observed (computes phase v), ?_⟩⟩
        · cases part <;> rfl
        · cases part <;> rfl
        · rintro (_ | ⟨v, _ | ⟨w, rest⟩⟩) wrong
          · cases part <;> rfl
          · cases wrong rfl
          · cases part <;> rfl
      · rw [input] at computes
        rw [input, output]
        refine ⟨fault_tag _ (.inr (.inl rfl)), rfl, fun phase =>
          ⟨rfl, rfl, rfl, rfl, fun v _ => observed (computes phase v), ?_⟩⟩
        rintro (_ | ⟨v, _ | ⟨w, rest⟩⟩) wrong
        · rfl
        · cases wrong rfl
        · cases v <;> rfl
      · rw [input] at computes
        rw [input, output]
        refine ⟨fault_tag _ (.inr (.inr ⟨_, rfl⟩)), rfl, fun phase =>
          ⟨rfl, rfl, rfl, ?_, fun v _ => observed (computes phase v), ?_⟩⟩
        · cases part <;> rfl
        · rintro (_ | ⟨v, _ | ⟨w, rest⟩⟩) wrong
          · rfl
          · cases wrong rfl
          · cases v <;> rfl
    · have computes := fun phase v => text_from_core m.declarations.indexed phase op _ _ text v resolve
      rcases text with ⟨rfl | rfl, input, output⟩
      all_goals
        rw [input] at computes
        rw [input, output]
        refine ⟨text_tag _ (by simp), rfl, fun phase =>
          ⟨rfl, rfl, rfl, rfl, fun v _ => observed (computes phase v), ?_⟩⟩
        rintro (_ | ⟨v, _ | ⟨w, rest⟩⟩) wrong
        · rfl
        · cases wrong rfl
        · cases v <;> rfl
    · rw [input, output]
      refine ⟨?_, rfl, fun phase => ⟨rfl, rfl, ?_, rfl, fun v held => ?_, ?_⟩⟩
      · show (Opcode.exactOp (p := .optimization) .natToInt).tag ∈ unaryTags
        decide
      · cases kind <;> first | rfl | cases unsigned
      · refine observed ?_
        rcases fixed_value held with ⟨n, rfl, signed, _⟩ | ⟨n, rfl, _⟩
        · rw [unsigned] at signed; cases signed
        · rfl
      · rintro (_ | ⟨v, _ | ⟨w, rest⟩⟩) wrong
        · rfl
        · cases wrong rfl
        · cases v <;> rfl
    rw [same]
    rcases shape with ⟨rfl, input⟩ | ⟨rfl, input⟩ | ⟨f, rfl, input⟩ <;> simp only [input]
    case inr.inr =>
      refine ⟨by cases f <;> decide, rfl, fun phase => ⟨rfl, rfl, rfl, rfl, fun v held => ?_, ?_⟩⟩
      · obtain ⟨bits, rfl⟩ := real_value held
        exact observed (real_neg_from_core f bits)
      · rintro (_ | ⟨v, _ | ⟨w, rest⟩⟩) wrong
        · rfl
        · cases wrong rfl
        · cases v <;> rfl
    all_goals
      refine ⟨by decide, rfl, fun phase => ⟨rfl, rfl, rfl, rfl, fun v held => ?_, ?_⟩⟩
      · refine observed ?_
        cases v <;> first | rfl | cases held
      · rintro (_ | ⟨v, _ | ⟨w, rest⟩⟩) wrong
        · rfl
        · cases wrong rfl
        · cases v <;> rfl
  · intro lit eq _ phase
    rw [eq]
    refine ⟨by simp [unaryTags, Opcode.tag, unaryCode], rfl, rfl, rfl, ?_⟩
    cases lit <;> rfl
  · rintro kind value rfl typed phase
    obtain ⟨input, output, _⟩ := typed
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases kind <;> simp [fixedConstant, FixedInt.signed, unaryTags, Opcode.tag, unaryCode]
    · cases kind <;> rfl
    · cases kind <;> rfl
    · rw [output]; cases kind <;> rfl
    · intro v held evaluated
      rw [input] at held
      cases v <;> try exact False.elim held
      rw [eval, evaluated]
      cases kind <;> rfl
  · rintro kind rfl signed typed
    obtain ⟨input, output⟩ := typed
    refine ⟨?_, ?_⟩
    · rw [input, output]; cases kind <;> first | rfl | cases signed
    · intro v held evaluated
      rw [input] at held
      rw [eval, evaluated]
      rcases fixed_value held with ⟨n, rfl, _⟩ | ⟨n, rfl, unsigned, _⟩
      · rfl
      · rw [signed] at unsigned; cases unsigned
  · rintro kind (rfl | rfl) typed
    all_goals
      obtain ⟨input, output⟩ := typed
      refine ⟨by rw [input, output]; rfl, ?_⟩
      intro v held evaluated
      rw [input] at held
      rw [eval, evaluated]
      cases v <;> first | rfl | exact False.elim held
  · rintro tag rfl plain typed phase
    obtain ⟨input, output⟩ := typed
    cases tag <;> first | exact absurd plain (by decide) | skip
    all_goals
      refine ⟨by cases phase <;> decide, rfl, rfl, by rw [output]; rfl, ?_⟩
      intro v held evaluated
      rw [input] at held
      cases v <;> try exact False.elim held
      rw [eval, evaluated]
      rfl
  · rintro value rfl typed phase
    obtain ⟨input, output⟩ := typed
    have tagged : (Opcode.text (p := .optimization) "").tag ∈ unaryTags := by decide
    refine ⟨tagged, rfl, rfl, by rw [output]; rfl, ?_⟩
    intro v held evaluated
    rw [input] at held
    cases v <;> try exact False.elim held
    rw [eval, evaluated]
    rfl

/-- The admitted method's owner, specialization and Core call select the same
typed result at every call depth in both linked MidIR modules. -/
theorem linked_unary_method {json main} {req : PackageLink.Request json main}
    (a : PackageLink.Artifact req) {i id : Nat} {f : MidIR.Function .optimization}
    (original : a.originals[i]? = some id) (present : a.opt.functions[i]? = some f)
    (owner : Namespace.Owner) (symbol : Nat) (span : Span) (op : UnaryOp) (canonical : unaryCanonical op = true)
    (shape : let ann : Core.Result := unaryParameter op
      let expression := Core.Term.unary op (.variable symbol ann) (unaryResult op)
      (PackageLink.core req).functions.toArray[id]? = some
        ⟨id, owner, [⟨symbol, ann⟩], (unaryResult op).type, .scope expression, span⟩) :
    let revision := ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json) req.checked
    a.opt.revision = revision ∧ a.exe.revision = revision ∧
    ∃ key, (PackageLink.passes req).executable.lowered.origins[id]? = some key ∧
      f.target = ⟨⟨owner⟩, i, key, [unaryType op], unaryOutput op⟩ ∧
      ∀ (v : Value) (world : World) (fuel depth : Nat) (values : Values) (actual : Nat),
        ValueHasType (PackageLink.core req).declarations world v (unaryParameter op).type → values actual = some v →
        let ann : Core.Result := unaryParameter op
        eval (PackageLink.core req) (fuel+4) values (.call id [.variable actual ann] [] (unaryResult op)) = evalUnary op v ∧
        Evaluation.invoke a.opt (depth+1) f.target [v] = evalUnary op v ∧
        Evaluation.invoke a.exe (depth+1) f.target [v] = evalUnary op v := by
  dsimp only at shape
  obtain ⟨orig, key, localId, resolve, atFn, atKey, _, _, step⟩ := linked_function_lowering a original present
  rw [shape] at atFn
  cases Option.some.inj atFn
  have lowered := parameter_lowering step rfl
  rw [lower_unary_parameter (canonical := canonical)] at lowered
  cases Option.some.inj lowered
  obtain ⟨_, _, _, _, _, _, _, _, _, target⟩ := PackageLink.aligned_target req a.noReverse _ _ a.lowering i _ present
  have address := congrArg CallTarget.symbol target.2
  change localId = i at address
  subst localId
  refine ⟨a.revision, (execute_identity _ _ a.executed).2.trans a.revision, key, atKey, rfl, ?_⟩
  intro v world fuel depth values actual typed supplied
  have member := List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using shape)
  have found := IndexedProgramSafety.function_lookup (PackageLink.passes req).compiled.core.typed.uniqueFunctions member
  let fn : MidIR.Function .optimization := ⟨⟨owner⟩, i, key, #[unaryType op], unaryOutput op,
    #[⟨#[unaryType op], #[⟨unaryCode .optimization op (unaryParameter op).type,[⟨0,0⟩]⟩], .ret ⟨0⟩ ⟨0,1⟩⟩]⟩
  have atLocal : a.opt.functions[fn.target.symbol]? = some fn := present
  have mid : invoke a.opt (depth+1) fn.target [v] = evalUnary op v := by
    rw [invoke, atLocal]
    have observed := runWith_single_operand (resolver a.opt depth) a.opt.env fn
      (unaryCode .optimization op (unaryParameter op).type) (unaryType op) v rfl
    cases op
    case scalar f k =>
      cases k <;> cases f <;> simpa [fn,guard,denote,unaryCode,unaryParameter,unaryType,unaryOutput,
        evalUnary,Evaluation.realResult,Core.scalarOperand,RealOp.result] using observed
    case absent payload =>
      obtain rfl : payload = .int := by simpa [unaryCanonical] using canonical
      cases v <;> try exact False.elim typed
      simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.optionValue] using observed
    case payload type =>
      obtain rfl : type = .int := by simpa [unaryCanonical] using canonical
      cases v <;> try exact False.elim typed
      all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.optionValue, Evaluation.defaultValue, Value.default, Ty.ofPure] using observed
    case emptyVec element =>
      cases element
      cases v <;> try exact False.elim typed
      simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.vecValue] using observed
    case success type =>
      obtain rfl : type = .int := by simpa [unaryCanonical] using canonical
      cases v <;> try exact False.elim typed
      simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.resultValue, Value.plain, Ty.pureOf, Ty.ofPure] using observed
    case failure type =>
      obtain rfl : type = .int := by simpa [unaryCanonical] using canonical
      cases v <;> try exact False.elim typed
      simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.resultValue, Value.plain, Ty.pureOf, Ty.ofPure] using observed
    case isSuccess =>
      cases v <;> try exact False.elim typed
      all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.resultValue, Ty.valueOf, Ty.errorOf, Ty.ofPure] using observed
    case successValue valueType errorType =>
      obtain ⟨rfl, rfl⟩ : valueType = .int ∧ errorType = .int := by simpa [unaryCanonical] using canonical
      cases v <;> try exact False.elim typed
      all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.resultValue, Evaluation.defaultValue, Value.default, Ty.ofPure] using observed
    case failureValue valueType errorType =>
      obtain ⟨rfl, rfl⟩ : valueType = .int ∧ errorType = .int := by simpa [unaryCanonical] using canonical
      cases v <;> try exact False.elim typed
      all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.resultValue, Evaluation.defaultValue, Value.default, Ty.ofPure] using observed
    case length =>
      cases v <;> try exact False.elim typed
      simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.vecValue, Ty.elementOf] using observed
    case literal kind value => cases canonical
    case encode kind => cases canonical
    case decode kind => cases canonical
    case fault tag =>
      cases tag
      case unexpectedEof | invalidInteger | outOfRange => cases canonical
      all_goals
        cases v <;> try exact False.elim typed
        all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
          Evaluation.exactValue, Value.plain, Ty.ofPure, VastitasKernel.IOFault.part?,
          VastitasKernel.IOFault.operand, VastitasKernel.IOPart.type] using observed
    case faultTag =>
      cases v <;> try exact False.elim typed
      all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.exactValue] using observed
    case faultPart part =>
      cases part <;> cases v <;> try exact False.elim typed
      all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.exactValue, Ty.ofPure, VastitasKernel.IOPart.type, VastitasKernel.IOPart.fault] using observed
    case text value => cases canonical
    case byteLength =>
      cases v <;> try exact False.elim typed
      all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.textValue] using observed
    case scalarLength =>
      cases v <;> try exact False.elim typed
      all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
        Evaluation.textValue] using observed
    case widen kind =>
      have unsigned : kind.signed = false := by simpa [unaryCanonical] using canonical
      rcases fixed_value typed with ⟨n, rfl, signed, _⟩ | ⟨n, rfl, _⟩
      · rw [unsigned] at signed; cases signed
      · simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
          Evaluation.exactValue, Ty.ofFixed, unsigned] using observed
    all_goals cases v <;> try exact False.elim typed
    all_goals simpa [fn, guard, denote, unaryCode, unaryParameter, unaryType, unaryOutput, evalUnary,
      Evaluation.exactValue, Evaluation.optionValue, Ty.pureOf, Ty.payloadOf, Ty.ofPure] using observed
  refine ⟨?_, ?_, ?_⟩
  · have look (n : Nat) (vs : Values) (s : Nat) (r : Core.Result) :
        eval (PackageLink.core req) (n+1) vs (.variable s r) = vs s := by rw [eval]
    have opened (n : Nat) (vs : Values) (e : Core.Term) :
        eval (PackageLink.core req) (n+1) vs (.scope e) = eval (PackageLink.core req) n vs e := by rw [eval]
    have step (n : Nat) (vs : Values) (e : Core.Term) (r : Core.Result) :
        eval (PackageLink.core req) (n+1) vs (.unary op e r) =
          (do evalUnary op (← eval (PackageLink.core req) n vs e)) := by rw [eval]
    rw [eval, found]
    simp [look, opened, step, supplied, bindArguments, bindValue]
  · rwa [checked_invoke]
  · rwa [checked_invoke, execute_invoke _ _ a.executed]

end VastitasOracle.MidIR
