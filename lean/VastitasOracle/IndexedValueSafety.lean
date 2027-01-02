import VastitasOracle.IndexedWorld
import VastitasOracle.IndexedEvaluation

/-! Semantic value/context lemmas used by whole-term evaluation. Every operation
and annotation is from the actual indexed Core and its independent typing rules. -/
namespace VastitasOracle.IndexedValueSafety
open VastitasKernel (UnaryOp BinaryOp PairElem)
open VastitasKernel.Indexed VastitasKernel.Indexed.Core
open VastitasKernel.Indexed.Core.Semantics VastitasKernel.Indexed.Core.Typing
open VastitasOracle.IndexedSemantics VastitasOracle.IndexedWorld

def ResultsHaveTypes (env : Declarations) (world : World) : List Value → List Result → Prop
  | [], [] => True
  | value :: values, result :: results =>
    ValueHasResult env world value result ∧ ResultsHaveTypes env world values results
  | _, _ => False

theorem result_without_reference {env : Declarations} {world : World} {value : Value} {result : Result}
    (valid : result.Valid env) (notObject : ∀ type, result.type ≠ .object type)
    (typed : ValueHasType env world value result.type) : ValueHasResult env world value result := by
  refine ⟨typed, ?_⟩
  cases result with
  | mk type reference =>
    cases type <;> cases reference <;> simp_all [Result.Valid, ValueHasRef]

theorem represented_format {type : DataType} (represented : type.represented = true) :
    ∃ format, type = .pure (.real format) := by
  unfold DataType.represented at represented
  split at represented
  · exact ⟨_, rfl⟩
  · cases represented

theorem fixed_kind {type : DataType} (fixed : type.fixed = true) : ∃ kind, type = .pure (.fixed kind) := by
  cases type with
  | pure type => cases type <;> first | exact ⟨_, rfl⟩ | cases fixed
  | _ => cases fixed

/-- The bits of a reference result always fit their format. -/
theorem realValue_typed (env : Declarations) (world : World) {format : VastitasKernel.BinaryFloat.Format}
    (result : VastitasKernel.BinaryFloat.Local (VastitasKernel.BinaryFloat.Scalar format)) :
    ValueHasType env world (realValue result) (.pure (.real format)) :=
  ⟨rfl, result.value.bits.isLt⟩

theorem real_value {env : Declarations} {world : World} {value : Value} {format : VastitasKernel.BinaryFloat.Format}
    (typed : ValueHasType env world value (.pure (.real format))) : ∃ bits, value = .real format bits := by
  cases value <;> simp only [ValueHasType] at typed
  obtain ⟨rfl, _⟩ := typed
  exact ⟨_, rfl⟩

/-- The default value of a pure type has that type. -/
theorem default_typed (env : Declarations) (world : World) (type : PureType) :
    ValueHasType env world (Value.default type) (.pure type) := by
  induction type with
  | pair element => cases element <;> trivial
  | vec element => cases element; trivial
  | nat | int | bool | unit | option _ | code _ | ioError | string => trivial
  | fixed kind => exact fixed_typed env world kind 0 (by cases kind <;> rfl)
  | real format => exact ⟨rfl, Nat.two_pow_pos _⟩
  | complex format => exact ⟨rfl, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  | result valueType errorType typed _ => exact payload_typed.mp typed

theorem unary_total {env : Declarations} {world : World} {operator : UnaryOp}
    {argument result : DataType} {value : Value}
    (rule : UnaryTyping operator argument result) (typed : ValueHasType env world value argument) :
    ∃ output, evalUnary operator value = some output ∧ ValueHasType env world output result := by
  cases operator
  case neg =>
    obtain ⟨rfl | represented, rfl⟩ := rule
    · cases value <;> simp_all [ValueHasType, evalUnary]
    · obtain ⟨format, rfl⟩ := represented_format represented
      obtain ⟨bits, rfl⟩ := real_value typed
      exact ⟨_, rfl, realValue_typed env world _⟩
  case scalar f k =>
    obtain ⟨rfl, rfl⟩ := rule
    cases k with
    | ofInt =>
      cases value <;> simp only [scalarOperand, ValueHasType] at typed
      exact ⟨_, rfl, realValue_typed env world _⟩
    | floor =>
      obtain ⟨bits,rfl⟩ := real_value typed
      simp [evalUnary, evalScalar, scalarResult, ValueHasType]
    | abs =>
      obtain ⟨bits,rfl⟩ := real_value typed
      let a := VastitasKernel.BinaryFloat.absolute (VastitasKernel.BinaryFloat.fromBits f bits)
      refine ⟨.real f a.bits.toNat, ?_, rfl, a.bits.isLt⟩
      simp [evalUnary, evalScalar, a]
    | component im =>
      cases value <;> simp only [scalarOperand, ValueHasType] at typed
      obtain ⟨rfl, hr, hi⟩ := typed
      cases im <;> simp [evalUnary, evalScalar, scalarResult, ValueHasType, hr, hi]
  case not =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp_all [ValueHasType, evalUnary]
  case literal kind number =>
    obtain ⟨rfl, rfl, inside⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨_, rfl, fixed_typed env world kind number inside⟩
  case widen kind =>
    obtain ⟨rfl, rfl⟩ := rule
    rcases fixed_value typed with ⟨n, rfl, _⟩ | ⟨n, rfl, _⟩ <;> exact ⟨_, rfl, trivial⟩
  case encode kind =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨_, rfl, trivial⟩
  case decode kind =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨_, rfl, trivial⟩
  case absent payload =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨.absent, rfl, trivial⟩
  case present =>
    cases argument <;> cases rule
    have plain : value.plain = true := by cases value <;> first | rfl | cases typed
    exact ⟨.present value, by simp [evalUnary, plain], payload_typed.mp typed⟩
  case isPresent =>
    obtain ⟨holds, rfl⟩ := rule
    cases argument with
    | pure type =>
      cases type with
      | option payload =>
        cases value <;> simp only [ValueHasType] at typed
        · exact ⟨_, rfl, trivial⟩
        · exact ⟨_, rfl, trivial⟩
      | _ => cases holds
    | _ => cases holds
  case payload type =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    · exact ⟨_, rfl, default_typed env world type⟩
    · exact ⟨_, rfl, payload_typed.mpr typed⟩
  case emptyVec element =>
    obtain ⟨rfl, rfl⟩ := rule
    cases element
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨.vector [], rfl, trivial⟩
  case length =>
    obtain ⟨holds, rfl⟩ := rule
    cases argument with
    | pure type =>
      cases type with
      | vec element =>
        cases element
        cases value <;> simp only [ValueHasType] at typed
        exact ⟨_, rfl, trivial⟩
      | _ => cases holds
    | _ => cases holds
  case success error =>
    cases argument <;> cases rule
    have plain : value.plain = true := by cases value <;> first | rfl | cases typed
    exact ⟨.success value, by simp [evalUnary, plain], payload_typed.mp typed⟩
  case failure type =>
    cases argument <;> cases rule
    have plain : value.plain = true := by cases value <;> first | rfl | cases typed
    exact ⟨.failure value, by simp [evalUnary, plain], payload_typed.mp typed⟩
  case isSuccess =>
    obtain ⟨holds, rfl⟩ := rule
    cases argument with
    | pure type =>
      cases type with
      | result valueType errorType =>
        cases value <;> simp only [ValueHasType] at typed
        · exact ⟨_, rfl, trivial⟩
        · exact ⟨_, rfl, trivial⟩
      | _ => cases holds
    | _ => cases holds
  case successValue valueType errorType =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    · exact ⟨_, rfl, payload_typed.mpr typed⟩
    · exact ⟨_, rfl, default_typed env world valueType⟩
  case failureValue valueType errorType =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    · exact ⟨_, rfl, default_typed env world errorType⟩
    · exact ⟨_, rfl, payload_typed.mpr typed⟩
  case fault tag =>
    obtain ⟨rfl, rfl⟩ := rule
    have plain : value.plain = true := by cases tag <;> cases value <;> first | rfl | cases typed
    exact ⟨.fault tag value, by simp [evalUnary, plain], payload_typed.mp typed⟩
  case faultTag =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨_, rfl, trivial⟩
  case faultPart part =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    rename_i tag inner
    refine ⟨_, rfl, ?_⟩
    by_cases same : tag = part.fault
    · subst same
      simp only [beq_self_eq_true, ↓reduceIte]
      cases part <;> exact payload_typed.mpr typed
    · have differ : (tag == part.fault) = false := by simpa using same
      simp only [differ]
      exact default_typed env world part.type
  case text literal =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨_, rfl, trivial⟩
  case byteLength =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨_, rfl, trivial⟩
  case scalarLength =>
    obtain ⟨rfl, rfl⟩ := rule
    cases value <;> simp only [ValueHasType] at typed
    exact ⟨_, rfl, trivial⟩

/-- Every operator of a represented scalar has a value: IEEE arithmetic is total,
and its comparisons decide. -/
theorem real_binary_total (env : Declarations) (world : World) {operator : BinaryOp} {format : VastitasKernel.BinaryFloat.Format}
    {result : DataType} (left right : Nat)
    (rule : BinaryTyping operator (.pure (.real format)) (.pure (.real format)) result) :
    ∃ output, evalBinary operator (.real format left) (.real format right) = some output ∧
      ValueHasType env world output result := by
  simp only [evalBinary, beq_self_eq_true, ite_true]
  cases operator <;> simp only [BinaryTyping, DataType.represented] at rule
  case add | sub | mul => obtain ⟨_, _, rfl⟩ := rule; exact ⟨_, rfl, realValue_typed env world _⟩
  case div =>
    rcases rule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩ <;> first
      | cases h
      | exact ⟨_, rfl, realValue_typed env world _⟩
  case eq | ne | lt | le | gt | ge => obtain ⟨_, _, rfl⟩ := rule; exact ⟨_, rfl, trivial⟩
  case and | or => cases rule.2.1
  case push | item | boundary => cases rule.1
  case complex f =>
    obtain ⟨h, _, rfl⟩ := rule
    cases h
    simp only [evalRealBinary, beq_self_eq_true, ite_true]
    exact ⟨_, rfl, rfl, (VastitasKernel.BinaryFloat.fromBits format left).bits.isLt,
      (VastitasKernel.BinaryFloat.fromBits format right).bits.isLt⟩

-- Each pair of value shapes is one case. The type of the left operand leaves
-- few shapes of its value, and the right operand is read under each of them.
theorem binary_total {env : Declarations} {world : World} {operator : BinaryOp}
    {left right result : DataType} {lhs rhs : Value}
    (rule : BinaryTyping operator left right result)
    (leftTyped : ValueHasType env world lhs left) (rightTyped : ValueHasType env world rhs right) :
    ∃ output, evalBinary operator lhs rhs = some output ∧ ValueHasType env world output result := by
  if represented : left.represented = true then
    obtain ⟨format, rfl⟩ := represented_format represented
    have same : right = .pure (.real format) := by
      cases operator <;> simp only [BinaryTyping] at rule
      case div => rcases rule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> first | exact h | cases h
      case complex => exact rule.2.1.trans rule.1.symm
      case push | item | boundary => cases rule.1
      all_goals exact rule.1.symm
    subst same
    obtain ⟨a, rfl⟩ := real_value leftTyped
    obtain ⟨b, rfl⟩ := real_value rightTyped
    exact real_binary_total env world a b rule
  else
  cases operator
  case complex f =>
    obtain ⟨rfl, _, _⟩ := rule
    exact absurd rfl represented
  case div =>
    have divRefl : (BinaryOp.div == BinaryOp.div) = true := rfl
    rcases rule with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨h,_⟩ <;>
      first | exact absurd h represented | skip
    all_goals
      cases lhs <;> (try simp only [ValueHasType] at leftTyped) <;> cases rhs <;> simp_all [ValueHasType, evalBinary, evalNatBinary, evalIntBinary]
  case push =>
    obtain ⟨items, rfl⟩ := rule
    cases result with
    | pure type =>
      cases type with
      | vec element =>
        cases element
        cases items
        cases lhs <;> simp only [ValueHasType] at leftTyped
        cases rhs <;> simp only [ValueHasType, VastitasKernel.VecElem.type] at rightTyped
        exact ⟨_, rfl, trivial⟩
      | _ => cases items
    | _ => cases items
  case item =>
    obtain ⟨holds, rfl, found⟩ := rule
    cases left with
    | pure type =>
      cases type with
      | vec element =>
        cases element
        cases found
        cases lhs <;> simp only [ValueHasType] at leftTyped
        cases rhs <;> simp only [ValueHasType] at rightTyped
        refine ⟨_, rfl, ?_⟩
        split
        · trivial
        · split <;> trivial
      | _ => cases holds
    | _ => cases holds
  case boundary =>
    obtain ⟨rfl, rfl, rfl⟩ := rule
    cases lhs <;> simp only [ValueHasType] at leftTyped
    cases rhs <;> simp only [ValueHasType] at rightTyped
    exact ⟨_, rfl, trivial⟩
  all_goals obtain ⟨same, rule⟩ := rule; subst right
  all_goals rcases rule with ⟨choice, rfl⟩
  case eq | ne =>
    rcases choice with rfl | rfl | rfl | rfl | finite | h | fixed | rfl
    case inr.inr.inr.inr.inr.inl => exact absurd h represented
    case inr.inr.inr.inr.inr.inr.inl =>
      obtain ⟨kind, rfl⟩ := fixed_kind fixed
      rcases fixed_value leftTyped with ⟨a, rfl, signed, _⟩ | ⟨a, rfl, signed, _⟩ <;>
        rcases fixed_value rightTyped with ⟨b, rfl, other, _⟩ | ⟨b, rfl, other, _⟩ <;>
        first | exact ⟨_, rfl, trivial⟩ | (rw [signed] at other; cases other)
    all_goals try (cases left <;> first | contradiction | skip)
    all_goals cases lhs <;> (try simp only [ValueHasType] at leftTyped) <;> cases rhs <;>
      simp_all [ValueHasType, evalBinary, evalNatBinary, evalIntBinary]
  case lt | le | gt | ge =>
    rcases choice with rfl | rfl | h | fixed
    case inr.inr.inl => exact absurd h represented
    case inr.inr.inr =>
      obtain ⟨kind, rfl⟩ := fixed_kind fixed
      rcases fixed_value leftTyped with ⟨a, rfl, signed, _⟩ | ⟨a, rfl, signed, _⟩ <;>
        rcases fixed_value rightTyped with ⟨b, rfl, other, _⟩ | ⟨b, rfl, other, _⟩ <;>
        first | exact ⟨_, rfl, trivial⟩ | (rw [signed] at other; cases other)
    all_goals cases lhs <;> (try simp only [ValueHasType] at leftTyped) <;> cases rhs <;>
      simp_all [ValueHasType, evalBinary, evalNatBinary, evalIntBinary]
  all_goals first
    | (obtain rfl | rfl | h := choice <;> first | exact absurd h represented | skip)
    | subst left
  all_goals cases lhs <;> (try simp only [ValueHasType] at leftTyped) <;> cases rhs <;>
    simp_all [ValueHasType, evalBinary, evalNatBinary, evalIntBinary]

theorem lookup_value {env : Declarations} {world : World} {values : Values} {ctx : Context}
    {symbol : Nat} {result : Result} (context : ContextHasType env world values ctx)
    (found : lookup ctx symbol = some result) :
    ∃ value, values symbol = some value ∧ ValueHasResult env world value result := by
  unfold Typing.lookup at found
  cases binding : ctx.find? (fun parameter => parameter.symbol == symbol) with
  | none => simp [binding] at found
  | some parameter =>
    have same : parameter.symbol = symbol := eq_of_beq
      (List.find?_some (p := fun parameter : Core.Parameter => parameter.symbol == symbol) binding)
    have resultEq : parameter.result = result := by simpa [binding] using found
    obtain ⟨value, present, typed⟩ := context parameter (List.mem_of_find?_eq_some binding)
    exact ⟨value, same ▸ present, resultEq ▸ typed⟩

theorem lookup_absent {ctx : Context} {symbol : Nat} (absent : lookup ctx symbol = none) :
    ∀ parameter ∈ ctx, parameter.symbol ≠ symbol := by
  unfold Typing.lookup at absent
  have absent' : ctx.find? (fun parameter => parameter.symbol == symbol) = none :=
    Option.map_eq_none_iff.mp absent
  intro parameter member equal
  have failed := List.find?_eq_none.mp absent' parameter member
  simp [equal] at failed

theorem context_bind {env : Declarations} {world : World} {values : Values} {ctx : Context}
    {symbol : Nat} {value : Value} {result : Result}
    (context : ContextHasType env world values ctx) (absent : lookup ctx symbol = none)
    (typed : ValueHasResult env world value result) :
    ContextHasType env world (bindValue values symbol value) (⟨symbol, result⟩ :: ctx) := by
  intro parameter member
  rcases List.mem_cons.mp member with equal | member
  · subst parameter
    exact ⟨value, by simp [bindValue], typed⟩
  · obtain ⟨old, found, valid⟩ := context parameter member
    exact ⟨old, by simpa [bindValue, lookup_absent absent parameter member] using found, valid⟩

theorem local_result_total {env : Declarations} {world : World} {value : Value} {type : ObjectType}
    {result : Result} (rule : LocalResult type result) (typed : ValueHasType env world value (.object type))
    (fresh : WorldFreshFor world (resultSerials result)) :
    ∃ after, ValueHasResult env after value result ∧ WorldExtends world after ∧
      WorldUnchangedOutside world after (resultSerials result) := by
  cases result with
  | mk resultType reference =>
    obtain ⟨rfl, rule⟩ := rule
    cases reference with
    | none => contradiction
    | some ref =>
      cases ref with
      | global _ => contradiction
      | «local» actual brand =>
        subst actual
        cases value <;> simp only [ValueHasType] at typed <;> try contradiction
        case object object =>
          refine ⟨bindLocal world brand object, ⟨typed, ?_⟩, ?_, ?_⟩
          · exact ⟨object, rfl, bindLocal_denotes env.indexed world brand object type typed⟩
          · exact bindLocal_fresh_extends world brand object (fresh brand (by simp [resultSerials, localSerial]))
          · simpa [resultSerials, localSerial] using bind_unchanged world brand object

theorem pair_total {env : Declarations} {world : World} {element : PairElem} {left right : Value}
    (leftTyped : ValueHasType env world left (.pure (match (generalizing := false) element with | .nat => .nat | .int => .int)))
    (rightTyped : ValueHasType env world right (.pure (match (generalizing := false) element with | .nat => .nat | .int => .int))) :
    ∃ output, evalPair element left right = some output ∧ ValueHasType env world output (.pure (.pair element)) := by
  cases element <;> cases left <;> cases right
  all_goals first | exact False.elim leftTyped | exact False.elim rightTyped | simp [ValueHasType, evalPair]

theorem project_total {env : Declarations} {world : World} {element : PairElem} {value : Value}
    (first : Bool) (typed : ValueHasType env world value (.pure (.pair element))) :
    ∃ output, evalProject element first value = some output ∧
      ValueHasType env world output (.pure (match (generalizing := false) element with | .nat => .nat | .int => .int)) := by
  cases element <;> cases value
  all_goals first | exact False.elim typed | simp [ValueHasType, evalProject]

/-- The pure results that the closed registry exchanges. -/
theorem primitiveType_pure {type : PureType} {reference : Option ObjectRef} {output : ValueType}
    (converted : Result.primitiveType? ⟨.pure type, reference⟩ = some output) :
    reference = none ∧ ((type = .nat ∧ output = .natural) ∨ (type = .bool ∧ output = .boolean) ∨
      (type = .int ∧ output = .integer) ∨ (type = .pair .int ∧ output = .integerPair)) := by
  cases type with
  | pair element =>
    cases element <;> cases reference <;> simp [Result.primitiveType?] at converted
    exact ⟨rfl, by simp [converted]⟩
  | _ => cases reference <;> simp [Result.primitiveType?] at converted <;> simp [converted]

theorem result_primitive_iff {env : Declarations} {world : World} {value : Value} {result : Result}
    {output : ValueType} (converted : result.primitiveType? = some output) :
    PrimitiveValueHasType env.indexed world value output ↔ ValueHasResult env world value result := by
  cases result with
  | mk type reference =>
    cases type with
    | pure type =>
      obtain ⟨rfl, cases⟩ := primitiveType_pure converted
      rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases value <;> simp [PrimitiveValueHasType, ValueHasResult, ValueHasType, ValueHasRef]
    | object type =>
      cases reference <;> simp only [Result.primitiveType?] at converted <;> try contradiction
      cases converted
      cases value <;> simp [PrimitiveValueHasType, ValueHasResult, ValueHasType, ValueHasRef]
    | indexed application =>
      cases reference <;> simp only [Result.primitiveType?] at converted <;> try contradiction
      cases converted
      cases value <;> simp [PrimitiveValueHasType, ValueHasResult, ValueHasType, ValueHasRef]
    | finite _ | package _ => simp [Result.primitiveType?] at converted

theorem results_primitive {env : Declarations} {world : World} {values : List Value} {results : List Result}
    {operands : List ValueType} (converted : results.mapM Result.primitiveType? = some operands)
    (typed : ResultsHaveTypes env world values results) :
    PrimitiveValuesHaveTypes env.indexed world values operands := by
  induction results generalizing operands values with
  | nil =>
    cases values <;> simp_all [ResultsHaveTypes, PrimitiveValuesHaveTypes]
  | cons result results ih =>
    cases values with
    | nil => contradiction
    | cons value values =>
      cases head : result.primitiveType? with
      | none => simp [List.mapM_cons, head] at converted
      | some operand =>
        cases tail : results.mapM Result.primitiveType? with
        | none => simp [List.mapM_cons, head, tail] at converted
        | some rest =>
          have equal : operands = operand :: rest := by simpa [List.mapM_cons, head, tail] using converted.symm
          subst operands
          exact ⟨(result_primitive_iff head).mpr typed.1, ih tail typed.2⟩

/-- The world slot a call may bind: the result's, when the binding allocates. -/
def primitiveSlots (binding : PrimitiveBinding) (result : Result) : List Nat :=
  if binding.allocates then resultSerials result else []

theorem primitive_frame {world : World} {binding : PrimitiveBinding} {result : Result}
    {output : ValueType} {value : Value} (converted : result.primitiveType? = some output) :
    WorldUnchangedOutside world (primitiveWorld world binding output value) (primitiveSlots binding result) := by
  cases allocates : binding.allocates
  · rw [primitiveWorld_pure allocates]
    exact unchanged_refl _ _
  · rw [primitiveWorld_allocating allocates]
    have slots : primitiveSlots binding result = resultSerials result := by simp [primitiveSlots, allocates]
    rw [slots]
    cases result with
    | mk type reference =>
      cases type with
      | pure type =>
        obtain ⟨rfl, cases⟩ := primitiveType_pure converted
        rcases cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact unchanged_refl _ _
      | object type =>
        cases reference with
        | none => contradiction
        | some ref =>
          cases converted
          cases ref with
          | global _ => exact unchanged_refl _ _
          | «local» actual brand =>
            cases value <;> try exact unchanged_refl _ _
            case object object => simpa [resultSerials, localSerial] using bind_unchanged world brand object
      | indexed application =>
        cases reference <;> simp only [Result.primitiveType?] at converted <;> try contradiction
        cases converted
        exact unchanged_refl _ _
      | finite _ | package _ => contradiction

theorem unary_not_object {operator : UnaryOp} {argument result : DataType}
    (rule : UnaryTyping operator argument result) : ∀ type, result ≠ .object type := by
  intro type equal
  rw [equal] at rule
  cases operator <;> simp only [UnaryTyping] at rule
  · obtain ⟨h | h, same⟩ := rule <;> rw [← same] at h <;> cases h
  · cases rule.2
  · rename_i f k
    cases k <;> cases rule.2
  · cases rule.2
  · cases argument <;> simp [DataType.option?] at rule
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases rule.2.1
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases argument <;> simp [DataType.success?] at rule
  · cases argument <;> simp [DataType.failure?] at rule
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases rule.2
  · cases rule.2

theorem binary_not_object {operator : BinaryOp} {left right result : DataType}
    (rule : BinaryTyping operator left right result) : ∀ type, result ≠ .object type := by
  rintro type rfl
  cases operator <;> simp only [BinaryTyping] at rule
  case div => rcases rule with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨represented, _, rfl⟩ <;> contradiction
  case add | sub | mul => obtain ⟨_, h | h | h, rfl⟩ := rule <;> cases h
  case push =>
    obtain ⟨items, rfl⟩ := rule
    cases items
  case item =>
    obtain ⟨_, _, found⟩ := rule
    cases left with
    | pure type => cases type <;> cases found
    | _ => cases found
  all_goals cases rule.2.2

theorem descriptor_serial {result : Result} {type : ObjectType} {brand : Nat}
    (converted : result.primitiveType? = some (.object type (.local type brand))) :
    resultSerials result = [brand] ∧ primitiveBrand result = brand := by
  cases result with
  | mk data reference =>
    cases data with
    | pure data =>
      obtain ⟨_, cases⟩ := primitiveType_pure converted
      rcases cases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | object actual =>
      cases reference <;> simp only [Result.primitiveType?] at converted <;> try contradiction
      cases converted
      simp [resultSerials, localSerial, primitiveBrand]
    | indexed _ => cases reference <;> simp [Result.primitiveType?] at converted
    | finite _ | package _ => contradiction

theorem primitive_fresh {env : Declarations} {world : World} {binding : PrimitiveBinding}
    {allowed : List ObjectRef} {operands : List ValueType} {output : ValueType} {result : Result}
    (converted : result.primitiveType? = some output)
    (rule : PrimitiveTyped env.indexed binding allowed (primitiveBrand result) operands output)
    (fresh : WorldFreshFor world (primitiveSlots binding result)) :
    PrimitiveFresh binding world (primitiveBrand result) := by
  intro allocates
  obtain ⟨type, rfl⟩ := Shape.result_of_allocates rule.association allocates
  exact fresh _ (by simp [primitiveSlots, allocates, (descriptor_serial converted).1])

def branchSlots (yes no result : Result) : List Nat :=
  if yes.reference = no.reference then [] else resultSerials result

theorem branch_result {env : Declarations} {world : World} {value : Value}
    {yes no result : Result} (choice : Bool) (rule : BranchTyping yes no result)
    (typed : ValueHasResult env world value (if choice then yes else no))
    (fresh : WorldFreshFor world (branchSlots yes no result)) :
    ∃ after, ValueHasResult env after value result ∧ WorldExtends world after ∧
      WorldUnchangedOutside world after (branchSlots yes no result) := by
  have valueTyped : ValueHasType env world value yes.type := by
    cases choice <;> simpa only [Bool.false_eq_true, ↓reduceIte, rule.1] using typed.1
  have resultTyped : ValueHasType env world value result.type := rule.2.1 ▸ valueTyped
  have association := rule.2.2
  cases type : yes.type with
  | object objectType =>
    rw [type] at association valueTyped
    by_cases same : yes.reference = no.reference
    · have refEq : result.reference = yes.reference := by simpa only [same, ↓reduceIte] using association
      refine ⟨world, ⟨resultTyped, ?_⟩, worldExtends_refl world, unchanged_refl world _⟩
      cases choice <;> simpa only [Bool.false_eq_true, ↓reduceIte, refEq, same] using typed.2
    · have localRule : LocalResult objectType result := by simpa only [same, ↓reduceIte] using association
      simpa only [branchSlots, same, ↓reduceIte] using local_result_total localRule valueTyped
        (show WorldFreshFor world (resultSerials result) from by simpa only [branchSlots, same, ↓reduceIte] using fresh)
  | finite _ | pure _ | indexed _ | package _ =>
    rw [type] at association
    exact ⟨world, ⟨resultTyped, by simp [ValueHasRef, association]⟩,
      worldExtends_refl world, unchanged_refl world _⟩

theorem results_fields {env : Declarations} {world : World} {values : List Value} {results : List Result}
    {applications : List Application} (converted : indexedFields results = some applications)
    (typed : ResultsHaveTypes env world values results) :
    ∃ fields, values = fields.map Value.indexed ∧ FieldsHaveTypes env.indexed world fields applications := by
  induction results generalizing applications values with
  | nil =>
    cases values <;> simp_all [indexedFields, ResultsHaveTypes, FieldsHaveTypes]
  | cons result results ih =>
    cases values with
    | nil => contradiction
    | cons value values =>
      cases result with
      | mk type reference =>
        cases type <;> cases reference <;> simp only [indexedFields, List.mapM_cons] at converted <;> try contradiction
        case indexed.none application =>
          cases rest : indexedFields results with
          | none => simp [indexedFields] at rest; simp [rest] at converted
          | some applications' =>
            have restEq := rest
            unfold indexedFields at restEq
            have equal : applications = application :: applications' := by
              simpa [restEq] using converted.symm
            subst applications
            obtain ⟨fields, equal, fieldsTyped⟩ := ih rest typed.2
            have valueTyped := typed.1.1
            cases value <;> try exact False.elim valueTyped
            case indexed field => exact ⟨field :: fields, by simp [equal], valueTyped, fieldsTyped⟩

theorem bind_fields_context {env : Declarations} {world : World} {values : Values} {ctx : Context}
    {symbols : List Nat} {fields : List IndexedValue} {applications : List Application}
    (context : ContextHasType env world values ctx) (unique : symbols.Nodup)
    (absent : ∀ symbol ∈ symbols, lookup ctx symbol = none)
    (lengths : symbols.length = applications.length) (typed : FieldsHaveTypes env.indexed world fields applications) :
    ∃ opened, bindFields values symbols fields = some opened ∧
      ContextHasType env world opened
        ((symbols.zip applications).map (fun (symbol, app) => ⟨symbol, ⟨.indexed app, none⟩⟩) ++ ctx) := by
  induction symbols generalizing ctx values fields applications with
  | nil =>
    cases applications <;> try contradiction
    cases fields <;> try contradiction
    exact ⟨values, rfl, context⟩
  | cons symbol symbols ih =>
    cases applications with
    | nil => contradiction
    | cons application applications =>
      cases fields with
      | nil => contradiction
      | cons field fields =>
        have headContext := context_bind context (absent symbol (List.mem_cons_self))
          (show ValueHasResult env world (.indexed field) ⟨.indexed application, none⟩ from ⟨typed.1, trivial⟩)
        have tailAbsent : ∀ other ∈ symbols,
            lookup (⟨symbol, ⟨.indexed application, none⟩⟩ :: ctx) other = none := by
          intro other member
          have different : symbol ≠ other := fun equal => (List.nodup_cons.mp unique).1 (equal ▸ member)
          simpa only [Typing.lookup, List.find?_cons, beq_eq_false_iff_ne.mpr different, Bool.false_eq_true,
            ↓reduceIte] using absent other (List.mem_cons_of_mem _ member)
        obtain ⟨opened, bound, openedTyped⟩ := ih headContext (List.nodup_cons.mp unique).2 tailAbsent
          (Nat.succ.inj lengths) typed.2
        refine ⟨opened, bound, ?_⟩
        intro parameter member
        simp only [List.zip_cons_cons, List.map_cons, List.cons_append, List.mem_cons] at member
        apply openedTyped parameter
        rcases member with equal | member
        · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl equal))
        · rcases List.mem_append.mp member with inFields | inContext
          · exact List.mem_append_left _ inFields
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ inContext)

end VastitasOracle.IndexedValueSafety
