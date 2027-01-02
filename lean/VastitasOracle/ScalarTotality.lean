import VastitasOracle.ScalarFuel

/-! The first #350 TotalHom instance: an actual accepted call-free scalar body
plus a Prop totality certificate. Meaning is derived from its least successful
evaluation, never supplied as an independent mathematical function. -/
namespace VastitasOracle.ScalarFuel
open VastitasKernel.Indexed.Core
open Semantics VastitasKernel.Indexed.Core.ScalarFuel

theorem accepted_actual_core (f : AcceptedHom a b) : f.checked.module = f.input := by
  have accepted := f.accepted
  unfold Typing.checkModule at accepted
  split at accepted
  · split at accepted
    · split at accepted
      · exact (congrArg Typing.CheckedModule.module (Except.ok.inj accepted)).symm
      · contradiction
    · contradiction
  · contradiction

theorem encode_typed (type : PureType) (x : El type) (env : Declarations) (world : World) :
    ValueHasType env world (encode type x) (.pure type) := by
  induction type with
  | pair element => cases element <;> trivial
  | vec element => cases element; trivial
  | nat | int | bool | unit | code _ | string => trivial
  | fixed kind => exact fixed_typed env world kind x.val x.property
  | real _ => exact ⟨rfl, x.bits.isLt⟩
  | complex _ => exact ⟨rfl, x.1.bits.isLt, x.2.bits.isLt⟩
  | option payload ih =>
    match x with
    | none => trivial
    | some inner => exact payload_typed.mp (ih inner)
  | result valueType errorType valueIh errorIh =>
    match x with
    | .inl inner => exact payload_typed.mp (valueIh inner)
    | .inr inner => exact payload_typed.mp (errorIh inner)
  | ioError =>
    match x with
    | ⟨tag, part⟩ => exact fault_typed env world tag part

theorem typed_encoded (type : PureType) (value : Value)
    (typed : ValueHasType env world value (.pure type)) :
    ∃ x : El type, value = encode type x := by
  induction type generalizing value with
  | option payload ih =>
      cases value <;> simp only [ValueHasType] at typed
      · exact ⟨none, rfl⟩
      · rename_i inner
        obtain ⟨x, rfl⟩ := ih inner (payload_typed.mpr typed)
        exact ⟨some x, rfl⟩
  | result valueType errorType valueIh errorIh =>
      cases value <;> simp only [ValueHasType] at typed
      · rename_i inner
        obtain ⟨x, rfl⟩ := valueIh inner (payload_typed.mpr typed)
        exact ⟨.inl x, rfl⟩
      · rename_i inner
        obtain ⟨x, rfl⟩ := errorIh inner (payload_typed.mpr typed)
        exact ⟨.inr x, rfl⟩
  | ioError =>
      cases value <;> simp only [ValueHasType] at typed
      rename_i tag part
      cases tag
      case os =>
        have fixed : ValueHasType env world part (.pure (.fixed .i32)) := payload_typed.mpr typed
        rcases fixed_value fixed with ⟨n, rfl, _, inside⟩ | ⟨n, rfl, unsigned, _⟩
        · exact ⟨⟨.os, ⟨n, inside⟩⟩, rfl⟩
        · exact absurd unsigned (by decide)
      case unexpectedEof => cases part <;> first | exact ⟨⟨.unexpectedEof, ()⟩, rfl⟩ | exact False.elim typed
      case invalidInteger => cases part <;> first | exact ⟨⟨.invalidInteger, ()⟩, rfl⟩ | exact False.elim typed
      case outOfRange => cases part <;> first | exact ⟨⟨.outOfRange, ()⟩, rfl⟩ | exact False.elim typed
      case invalidUtf8 =>
        cases part <;> first | exact False.elim typed | (rename_i n; exact ⟨⟨.invalidUtf8, n⟩, rfl⟩)
      case readFault =>
        cases part <;> first | exact False.elim typed | (rename_i n; exact ⟨⟨.readFault, n⟩, rfl⟩)
      case writeFault =>
        cases part <;> first | exact False.elim typed | (rename_i n; exact ⟨⟨.writeFault, n⟩, rfl⟩)
      case kind =>
        cases part <;> first | exact False.elim typed | (rename_i n; exact ⟨⟨.kind, n⟩, rfl⟩)
  | pair element =>
      cases element <;> cases value <;> simp_all [ValueHasType, El, encode]
  | vec element =>
      cases element
      cases value <;> simp only [ValueHasType] at typed
      exact ⟨_, rfl⟩
  | nat | int | bool | unit | code _ | string =>
      cases value <;> simp_all [ValueHasType, El, encode]
  | fixed kind =>
      rcases fixed_value typed with ⟨n, rfl, signed, inside⟩ | ⟨n, rfl, unsigned, inside⟩
      · exact ⟨⟨n, inside⟩, by simp [encode, VastitasKernel.FixedInt.value, signed]⟩
      · exact ⟨⟨n, inside⟩, by simp [encode, VastitasKernel.FixedInt.value, unsigned]⟩
  | real format =>
      cases value <;> simp only [ValueHasType] at typed
      obtain ⟨rfl, bound⟩ := typed
      rename_i format bits
      exact ⟨VastitasKernel.BinaryFloat.fromBits format bits,
        congrArg (Value.real format) (Nat.mod_eq_of_lt bound).symm⟩

  | complex format =>
      cases value <;> simp only [ValueHasType] at typed
      obtain ⟨rfl, r, i⟩ := typed
      rename_i f re im
      refine ⟨(VastitasKernel.BinaryFloat.fromBits f re, VastitasKernel.BinaryFloat.fromBits f im), ?_⟩
      simp [encode, VastitasKernel.BinaryFloat.fromBits, Nat.mod_eq_of_lt r, Nat.mod_eq_of_lt i]

/-- The part of an `IOError` of a constructor decodes to the value that it
was made from. -/
private theorem fault_decoded (tag : VastitasKernel.IOFault) (part : FaultEl tag) :
    decodeFault tag (faultValue tag part) = .success part := by
  cases tag
  case os =>
    obtain ⟨n, inside⟩ := part
    simp [decodeFault, faultValue, VastitasKernel.FixedInt.value, VastitasKernel.FixedInt.signed, inside]
  case unexpectedEof | invalidInteger | outOfRange => cases part; rfl
  all_goals rfl

/-- A value that decodes as the part of an `IOError` of a constructor is the
value of what it decodes to. -/
private theorem fault_encoded (tag : VastitasKernel.IOFault) (part : Value) (y : FaultEl tag)
    (decoded : decodeFault tag part = .success y) : part = faultValue tag y := by
  cases tag <;> cases part <;> simp only [decodeFault, reduceCtorEq] at decoded
  all_goals first
    | rfl
    | (cases EvalOutcome.success.inj decoded; rfl)
    | (split at decoded
       · cases EvalOutcome.success.inj decoded
         simp [faultValue, VastitasKernel.FixedInt.value, VastitasKernel.FixedInt.signed]
       · cases decoded)

@[simp] theorem decode_encode (type : PureType) (x : El type) :
    decode type (encode type x) = .success x := by
  induction type with
  | option payload ih =>
      match x with
      | none => rfl
      | some inner =>
        show (decode payload (encode payload inner)).bind _ = _
        rw [ih inner]
        rfl
  | result valueType errorType valueIh errorIh =>
      match x with
      | .inl inner =>
        show (decode valueType (encode valueType inner)).bind _ = _
        rw [valueIh inner]
        rfl
      | .inr inner =>
        show (decode errorType (encode errorType inner)).bind _ = _
        rw [errorIh inner]
        rfl
  | ioError =>
      match x with
      | ⟨tag, part⟩ =>
        show (decodeFault tag (faultValue tag part)).bind _ = _
        rw [fault_decoded tag part]
        rfl
  | pair element => cases element <;> rfl
  | vec element => cases element; rfl
  | unit => cases x; rfl
  | nat | int | bool | code _ | string => rfl
  | fixed kind =>
      obtain ⟨n, inside⟩ := x
      cases signed : kind.signed
      · have back : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg (fixed_nonnegative signed inside)
        simp [encode, decode, VastitasKernel.FixedInt.value, signed, back, inside]
      · simp [encode, decode, VastitasKernel.FixedInt.value, signed, inside]
  | real format =>
      cases x
      simp [encode, decode, VastitasKernel.BinaryFloat.fromBits, BitVec.isLt]

  | complex format =>
      obtain ⟨⟨r⟩,⟨i⟩⟩ := x
      simp [encode, decode, VastitasKernel.BinaryFloat.fromBits, BitVec.isLt]

theorem decode_success (type : PureType) (value : Value) (x : El type)
    (decoded : decode type value = .success x) : value = encode type x := by
  induction type generalizing value with
  | option payload ih =>
      cases value <;> simp only [decode, reduceCtorEq] at decoded
      · cases EvalOutcome.success.inj decoded
        rfl
      · rename_i inner
        cases found : decode payload inner with
        | success y =>
          rw [found] at decoded
          cases EvalOutcome.success.inj decoded
          rw [ih inner y found]
          rfl
        | outOfFuel => rw [found] at decoded; cases decoded
        | failure problem => rw [found] at decoded; cases decoded
  | result valueType errorType valueIh errorIh =>
      cases value <;> simp only [decode, reduceCtorEq] at decoded
      · rename_i inner
        cases found : decode valueType inner with
        | success y =>
          rw [found] at decoded
          cases EvalOutcome.success.inj decoded
          rw [valueIh inner y found]
          rfl
        | outOfFuel => rw [found] at decoded; cases decoded
        | failure problem => rw [found] at decoded; cases decoded
      · rename_i inner
        cases found : decode errorType inner with
        | success y =>
          rw [found] at decoded
          cases EvalOutcome.success.inj decoded
          rw [errorIh inner y found]
          rfl
        | outOfFuel => rw [found] at decoded; cases decoded
        | failure problem => rw [found] at decoded; cases decoded
  | ioError =>
      cases value <;> simp only [decode, reduceCtorEq] at decoded
      rename_i tag part
      cases found : decodeFault tag part with
      | success y =>
        rw [found] at decoded
        cases EvalOutcome.success.inj decoded
        rw [fault_encoded tag part y found]
        rfl
      | outOfFuel => rw [found] at decoded; cases decoded
      | failure problem => rw [found] at decoded; cases decoded
  | pair element =>
      cases element <;> cases value <;> simp_all [decode, encode]
      all_goals cases (EvalOutcome.success.inj decoded) <;> simp
  | vec element =>
      cases element
      cases value <;> simp only [decode, reduceCtorEq] at decoded
      cases EvalOutcome.success.inj decoded
      rfl
  | nat | int | bool | unit | code _ | string =>
      cases value <;> simp_all [decode, encode]
      all_goals cases (EvalOutcome.success.inj decoded) <;> rfl
  | fixed kind =>
      cases value <;> simp only [decode, reduceCtorEq] at decoded
      all_goals
        split at decoded
        next inside =>
          cases EvalOutcome.success.inj decoded
          simp [encode, VastitasKernel.FixedInt.value, inside.1]
        next => cases decoded
  | real format =>
      cases value <;> simp only [decode, reduceCtorEq] at decoded
      split at decoded
      next accepted =>
        obtain ⟨rfl, bound⟩ := accepted
        cases EvalOutcome.success.inj decoded
        simp [encode, VastitasKernel.BinaryFloat.fromBits, Nat.mod_eq_of_lt bound]
      next => cases decoded

  | complex format =>
      cases value <;> simp only [decode, reduceCtorEq] at decoded
      split at decoded
      next accepted =>
        obtain ⟨rfl, re, im⟩ := accepted
        cases EvalOutcome.success.inj decoded
        simp [encode, VastitasKernel.BinaryFloat.fromBits, Nat.mod_eq_of_lt re, Nat.mod_eq_of_lt im]
      next => cases decoded

theorem evalAccepted_extends (f : AcceptedHom a b) (x : El a)
    (small large : Nat) (enough : small ≤ large) :
    Outcome.Extends (evalAccepted f small x) (evalAccepted f large x) :=
  Outcome.bind_extends (evalFuel_extends small large enough _ _) (fun _ => Outcome.refl _)

/-- An exact bridge in both directions at each fuel, including the decoded
codomain. No alternative body or assumed mathematical denotation occurs. -/
theorem evalAccepted_success_iff (f : AcceptedHom a b) (x : El a) (fuel : Nat) (y : El b) :
    evalAccepted f fuel x = .success y ↔
      Semantics.eval f.checked.module fuel (inputValues a x) f.function.body =
        some (encode b y) := by
  have erased := evalFuel_erases f.checked.module fuel (inputValues a x) f.function.body f.profile
  rw [← erased, Outcome.toOption_eq_some]
  unfold evalAccepted
  cases observed : evalFuel fuel (inputValues a x) f.function.body with
  | outOfFuel | failure _ => simp [EvalOutcome.bind]
  | success value =>
      simp only [EvalOutcome.bind, EvalOutcome.success.injEq]
      constructor
      · exact decode_success b value y
      · intro same; rw [same, decode_encode]

def Totality (f : AcceptedHom a b) : Prop :=
  ∀ x : El a, ∃ fuel, (evalAccepted f fuel x).IsSuccess

/-- Reuses existing checked whole-program typed totality. Thus the certificate
for this finite profile is proved from acceptance, not postulated by the user. -/
theorem accepted_total (f : AcceptedHom a b) : Totality f := by
  intro x
  have context : ContextHasType f.checked.module.declarations (fun _ => none)
      (inputValues a x) f.function.parameters := by
    intro p member
    rw [f.parameters] at member
    have same : p = parameter a := by simpa using member
    subst p
    exact ⟨encode a x, by simp [inputValues, bindValue, parameter],
      encode_typed a x _ _, trivial⟩
  obtain ⟨value, evaluated, typed⟩ :=
    IndexedProgramSafety.checked_functions_total_and_typed f.checked f.function
      (List.mem_of_find?_eq_some f.found) (fun _ => none) (inputValues a x) context
  rw [f.result] at typed
  obtain ⟨y, rfl⟩ := typed_encoded b value typed
  obtain ⟨fuel, observed⟩ := IndexedEvaluation.evaluates_observed evaluated
  exact ⟨fuel, by rw [(evalAccepted_success_iff f x fuel y).mpr observed]; trivial⟩

abbrev TotalHom (a b : PureType) := {f : AcceptedHom a b // Totality f}

def certify (f : AcceptedHom a b) : TotalHom a b := ⟨f, accepted_total f⟩

noncomputable def leastFuel (f : TotalHom a b) (x : El a) : Nat :=
  LeastFuel.least (fun fuel => (evalAccepted f.val fuel x).IsSuccess) (f.property x)

theorem leastFuel_success (f : TotalHom a b) (x : El a) :
    (evalAccepted f.val (leastFuel f x) x).IsSuccess :=
  LeastFuel.least_spec _ (f.property x)

theorem leastFuel_minimal (f : TotalHom a b) (x : El a)
    (successful : (evalAccepted f.val fuel x).IsSuccess) : leastFuel f x ≤ fuel :=
  LeastFuel.least_minimal _ (f.property x) successful

noncomputable def denoteTotal (f : TotalHom a b) (x : El a) : El b :=
  (evalAccepted f.val (leastFuel f x) x).value (leastFuel_success f x)

theorem denoteTotal_at_least (f : TotalHom a b) (x : El a) :
    evalAccepted f.val (leastFuel f x) x = .success (denoteTotal f x) :=
  Outcome.success_value _ (leastFuel_success f x)

/-- Universal sufficient-fuel agreement, with no existential weakening. -/
theorem denoteTotal_agrees (f : TotalHom a b) (x : El a)
    (enough : leastFuel f x ≤ fuel) :
    evalAccepted f.val fuel x = .success (denoteTotal f x) := by
  have stable := evalAccepted_extends f.val x (leastFuel f x) fuel enough
  rw [denoteTotal_at_least] at stable
  exact stable (by intro impossible; cases impossible)

theorem denoteTotal_actual_core (f : TotalHom a b) (x : El a)
    (enough : leastFuel f x ≤ fuel) :
    Semantics.eval f.val.checked.module fuel (inputValues a x) f.val.function.body =
      some (encode b (denoteTotal f x)) :=
  (evalAccepted_success_iff f.val x fuel _).mp (denoteTotal_agrees f x enough)

theorem successful_value_unique (f : TotalHom a b) (x : El a)
    (observed : evalAccepted f.val fuel x = .success y) : y = denoteTotal f x := by
  have minimal := leastFuel_minimal f x (by rw [observed]; trivial)
  exact EvalOutcome.success.inj (observed.symm.trans (denoteTotal_agrees f x minimal))

theorem before_least_outOfFuel (f : TotalHom a b) (x : El a)
    (before : fuel < leastFuel f x) : evalAccepted f.val fuel x = .outOfFuel := by
  cases observed : evalAccepted f.val fuel x with
  | outOfFuel => rfl
  | success y =>
      have := leastFuel_minimal f x (by rw [observed]; trivial)
      omega
  | failure problem =>
      have stable := evalAccepted_extends f.val x fuel (leastFuel f x) (by omega)
      rw [observed] at stable
      have equal := stable (by intro impossible; cases impossible)
      rw [denoteTotal_at_least] at equal
      cases equal

theorem leastFuel_eq_of (f : TotalHom a b) (x : El a)
    (successful : (evalAccepted f.val fuel x).IsSuccess)
    (earlier : ∀ n, n < fuel → evalAccepted f.val n x = .outOfFuel) :
    leastFuel f x = fuel := by
  have upper := leastFuel_minimal f x successful
  by_cases smaller : leastFuel f x < fuel
  · have failed := earlier (leastFuel f x) smaller
    have succeeded := denoteTotal_at_least f x
    rw [failed] at succeeded
    cases succeeded
  · omega

/-- Definitional proof irrelevance, deliberately an `rfl` regression. -/
example (f : AcceptedHom a b) (h₁ h₂ : Totality f) (x : El a) :
    denoteTotal ⟨f, h₁⟩ x = denoteTotal ⟨f, h₂⟩ x := rfl

end VastitasOracle.ScalarFuel
