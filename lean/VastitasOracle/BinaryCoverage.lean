import VastitasKernel.MidIR.Lower
import VastitasOracle.MidIR
import VastitasOracle.IndexedValueSafety

set_option autoImplicit false

namespace VastitasOracle.MidIR
open VastitasKernel VastitasKernel.Indexed VastitasKernel.MidIR
open VastitasKernel.Indexed.Core.Semantics
open VastitasOracle.IndexedValueSafety (represented_format real_value fixed_kind)

/-- Every ordered Nat/Int combination selected by the actual lowering has
the operand and result signature of the checked operation. Its denotation
uses unbounded Core values, including mixed division and saturation. -/
theorem selected_binary_numbers (env : Environment) (op : BinaryOp)
    (a b : VastitasKernel.MidIR.ExactFold.Scalar) (phase : Phase) (code : Opcode phase)
    (selected : binaryCode op a.type b.type = some code) (valid : code.valid env = true)
    (out : Core.DataType) (typed : Core.Typing.BinaryTyping op a.type b.type out)
    (resolver : Resolver) :
    [a.type,b.type].mapM Ty.ofCore = some code.operands ∧ Ty.ofCore out = some code.result ∧
    denote env code [ExactFold.scalarValue a, ExactFold.scalarValue b] resolver =
      evalBinary op (ExactFold.scalarValue a) (ExactFold.scalarValue b) := by
  cases a <;> cases b <;> cases op <;>
    simp [binaryCode, ExactOp.binary, Arithmetic.ofCore, VastitasKernel.MidIR.ExactFold.Scalar.type,
      Ty.ofCore, guard, failure, pure, bind] at selected <;> subst code <;>
    simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?,
      VastitasKernel.MidIR.ExactFold.Scalar.type] at typed <;>
    first | contradiction | subst out; exact ⟨rfl,rfl,rfl⟩


/-- Logical and equality instructions over an actual Boolean signature. -/
private theorem selected_bool (env : Environment) (op : BinaryOp) (p : Phase) (code : Opcode p)
    (a b : Bool) (out : Core.DataType)
    (selected : binaryCode op (.pure .bool) (.pure .bool) = some code)
    (typed : Core.Typing.BinaryTyping op (.pure .bool) (.pure .bool) out) (r : Resolver) :
    code.operands = [.bool,.bool] ∧ Ty.ofCore out = some code.result ∧
    denote env code [.boolean a,.boolean b] r = evalBinary op (.boolean a) (.boolean b) := by
  cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at typed <;> subst out <;>
    simp [binaryCode, Ty.ofCore] at selected <;> subst code <;>
    cases a <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

private theorem selected_unit (env : Environment) (op : BinaryOp) (p : Phase) (code : Opcode p)
    (out : Core.DataType) (selected : binaryCode op (.pure .unit) (.pure .unit) = some code)
    (typed : Core.Typing.BinaryTyping op (.pure .unit) (.pure .unit) out) (r : Resolver) :
    code.operands = [.unit,.unit] ∧ Ty.ofCore out = some code.result ∧
    denote env code [.unit,.unit] r = evalBinary op .unit .unit := by
  cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at typed <;> subst out <;>
    simp [binaryCode, Ty.ofCore] at selected <;> subst code <;> exact ⟨rfl,rfl,rfl⟩

private theorem selected_finite (env : Environment) (op : BinaryOp) (p : Phase) (code : Opcode p)
    (s : FiniteSort) (a b : String) (out : Core.DataType)
    (selected : binaryCode op (.finite s) (.finite s) = some code)
    (typed : Core.Typing.BinaryTyping op (.finite s) (.finite s) out) (r : Resolver) :
    code.operands = [.finite s,.finite s] ∧ Ty.ofCore out = some code.result ∧
    denote env code [.finiteTag s a,.finiteTag s b] r = evalBinary op (.finiteTag s a) (.finiteTag s b) := by
  cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at typed <;> subst out <;>
    simp [binaryCode, Ty.ofCore] at selected <;> subst code <;> refine ⟨rfl,rfl,?_⟩
  all_goals simp [denote, Evaluation.compareValues, Comparison.equality, evalBinary, guard] <;> exact (Bool.not_not _).symm

/-- Two strings compare by their scalars. -/
private theorem selected_text (env : Environment) (op : BinaryOp) (p : Phase) (code : Opcode p)
    (a b : String) (out : Core.DataType)
    (selected : binaryCode op (.pure .string) (.pure .string) = some code)
    (typed : Core.Typing.BinaryTyping op (.pure .string) (.pure .string) out) (r : Resolver) :
    code.operands = [.string,.string] ∧ Ty.ofCore out = some code.result ∧
    denote env code [.text a,.text b] r = evalBinary op (.text a) (.text b) := by
  cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at typed <;> subst out <;>
    simp [binaryCode, Ty.ofCore] at selected <;> subst code <;> refine ⟨rfl,rfl,?_⟩
  all_goals simp [denote, Evaluation.compareValues, Comparison.equality, evalBinary] <;> exact (Bool.not_not _).symm

/-- Two operands of one represented scalar type select its own operation. The
value is the reference result on the bits of both operands. -/
private theorem selected_real (env : Environment) (op : BinaryOp) (p : Phase) (code : Opcode p)
    (f : BinaryFloat.Format) (a b : Nat) (out : Core.DataType)
    (selected : binaryCode op (.pure (.real f)) (.pure (.real f)) = some code)
    (typed : Core.Typing.BinaryTyping op (.pure (.real f)) (.pure (.real f)) out) (r : Resolver) :
    code.operands = [.real f,.real f] ∧ Ty.ofCore out = some code.result ∧
    denote env code [.real f a,.real f b] r = evalBinary op (.real f a) (.real f b) := by
  cases op
  case complex g =>
    obtain ⟨same, _, rfl⟩ := typed
    cases same
    cases Option.some.inj selected
    refine ⟨rfl,rfl,?_⟩
    simp [denote, Evaluation.realResult, evalBinary, evalRealBinary, guard]
  all_goals simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at typed <;> subst out <;>
    simp [binaryCode, Ty.ofCore, Arithmetic.ofCore, guard] at selected <;> subst code <;> refine ⟨rfl,rfl,?_⟩
  all_goals simp [denote, Evaluation.realResult, Evaluation.compareValues, Comparison.reals, evalBinary,
    evalRealBinary, guard]

/-- Two values of one integer type of a fixed width compare as the `Int` or
the `Nat` that they are. -/
private theorem selected_fixed (env : Core.Declarations) (world : World) (op : BinaryOp) (p : Phase)
    (code : Opcode p) (kind : FixedInt) (lhs rhs : Value) (out : Core.DataType)
    (left : ValueHasType env world lhs (.pure (.fixed kind)))
    (right : ValueHasType env world rhs (.pure (.fixed kind)))
    (selected : binaryCode op (.pure (.fixed kind)) (.pure (.fixed kind)) = some code)
    (typed : Core.Typing.BinaryTyping op (.pure (.fixed kind)) (.pure (.fixed kind)) out) (r : Resolver) :
    code.operands = [Ty.ofFixed kind, Ty.ofFixed kind] ∧ Ty.ofCore out = some code.result ∧
    denote env.indexed code [lhs, rhs] r = evalBinary op lhs rhs := by
  cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed,
      Core.DataType.element?] at typed <;> subst out <;>
    rcases fixed_value left with ⟨a, rfl, signed, _⟩ | ⟨a, rfl, signed, _⟩ <;>
    rcases fixed_value right with ⟨b, rfl, other, _⟩ | ⟨b, rfl, other, _⟩ <;>
    cases kind <;> first
      | (cases Option.some.inj selected; exact ⟨rfl, rfl, rfl⟩)
      | cases signed
      | cases other

private theorem input_shapes {op : BinaryOp} {l r out : Core.DataType}
    (typed : Core.Typing.BinaryTyping op l r out) :
    ((l = .pure .nat ∨ l = .pure .int) ∧ (r = .pure .nat ∨ r = .pure .int)) ∨
    (l = .pure .bool ∧ r = .pure .bool) ∨
    (l = .pure .unit ∧ r = .pure .unit) ∨ (∃ s, l = .finite s ∧ r = .finite s) ∨
    (∃ f, l = .pure (.real f) ∧ r = .pure (.real f)) ∨ (l = .pure (.vec .int) ∧ r = .pure .int) ∨
    (∃ kind, l = .pure (.fixed kind) ∧ r = .pure (.fixed kind)) ∨
    (l = .pure .string ∧ r = .pure .string) ∨ (l = .pure .string ∧ r = .pure .int) := by
  cases op <;> simp only [Core.Typing.BinaryTyping] at typed
  case boundary =>
    obtain ⟨rfl, rfl, _⟩ := typed
    simp
  case complex f =>
    obtain ⟨rfl, rfl, _⟩ := typed
    exact .inr (.inr (.inr (.inr (.inl ⟨f,rfl,rfl⟩))))
  case push =>
    obtain ⟨items, _⟩ := typed
    cases l with
    | pure type =>
      cases type with
      | vec element =>
        cases element
        cases items
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      | _ => cases items
    | _ => cases items
  case item =>
    obtain ⟨holds, rfl, _⟩ := typed
    cases l with
    | pure type =>
      cases type with
      | vec element =>
        cases element
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      | _ => cases holds
    | _ => cases holds
  case div =>
    rcases typed with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨h,rfl,_⟩
    case inr.inr.inr.inr => obtain ⟨f, rfl⟩ := represented_format h; simp
    all_goals simp
  all_goals obtain ⟨rfl, h, _⟩ := typed
  case eq | ne =>
    rcases h with h | h | h | h | finite | h | h | h
    case inr.inr.inr.inr.inr.inl => obtain ⟨f, rfl⟩ := represented_format h; simp
    case inr.inr.inr.inr.inr.inr.inl => obtain ⟨kind, rfl⟩ := fixed_kind h; simp
    all_goals first
      | subst l; simp
      | cases l <;> simp_all
  case and | or => exact Or.inr (Or.inl ⟨h,h⟩)
  case lt | le | gt | ge =>
    rcases h with h | h | h | h
    · exact .inl ⟨.inl h, .inl h⟩
    · exact .inl ⟨.inr h, .inr h⟩
    · obtain ⟨f, rfl⟩ := represented_format h; simp
    · obtain ⟨kind, rfl⟩ := fixed_kind h; simp
  all_goals
    rcases h with h | h | h
    · exact .inl ⟨.inl h, .inl h⟩
    · exact .inl ⟨.inr h, .inr h⟩
    · obtain ⟨f, rfl⟩ := represented_format h; simp

private theorem numeric_value (env : Core.Declarations) (world : World) {t : Core.DataType} {v : Value}
    (type : t = .pure .nat ∨ t = .pure .int) (h : ValueHasType env world v t) :
    ∃ a : VastitasKernel.MidIR.ExactFold.Scalar, t = a.type ∧ v = ExactFold.scalarValue a := by
  rcases type with rfl | rfl
  all_goals cases v <;> simp [ValueHasType] at h
  case natural n => exact ⟨.nat n,rfl,rfl⟩
  case integer n => exact ⟨.int n,rfl,rfl⟩

/-- For every admitted binary signature and every pair of well-typed Core
values, the SSA instruction preserves the complete mathematical value. The
nominal operand check is also preserved for finite equality. -/
theorem selected_binary {op : BinaryOp} {l r out : Core.DataType}
    (env : Core.Declarations) (world : World) (lhs rhs : Value) (phase : Phase) (code : Opcode phase)
    (typed : Core.Typing.BinaryTyping op l r out)
    (left : ValueHasType env world lhs l) (right : ValueHasType env world rhs r)
    (selected : binaryCode op l r = some code) (valid : code.valid env.indexed = true)
    (resolver : Resolver) :
    [l,r].mapM Ty.ofCore = some code.operands ∧ Ty.ofCore out = some code.result ∧
      denote env.indexed code [lhs,rhs] resolver = evalBinary op lhs rhs := by
  rcases input_shapes typed with
    ⟨lt,rt⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨s,rfl,rfl⟩ | ⟨f,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨kind,rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩
  · obtain ⟨a,rfl,rfl⟩ := numeric_value env world lt left
    obtain ⟨b,rfl,rfl⟩ := numeric_value env world rt right
    exact selected_binary_numbers _ _ _ _ _ _ selected valid out typed _
  · cases lhs <;> simp [ValueHasType] at left
    cases rhs <;> simp [ValueHasType] at right
    obtain ⟨args, res, obs⟩ := selected_bool _ _ _ _ _ _ _ selected typed resolver
    exact ⟨by rw [args]; rfl,res,obs⟩
  · cases lhs <;> simp [ValueHasType] at left
    cases rhs <;> simp [ValueHasType] at right
    obtain ⟨args, res, obs⟩ := selected_unit _ _ _ _ _ selected typed resolver
    exact ⟨by rw [args]; rfl,res,obs⟩
  · cases lhs <;> simp [ValueHasType] at left
    cases rhs <;> simp [ValueHasType] at right
    obtain ⟨rfl,_⟩ := left
    obtain ⟨rfl,_⟩ := right
    obtain ⟨args, res, obs⟩ := selected_finite _ _ _ _ _ _ _ _ selected typed resolver
    exact ⟨by rw [args]; rfl,res,obs⟩
  · obtain ⟨a,rfl⟩ := real_value left
    obtain ⟨b,rfl⟩ := real_value right
    obtain ⟨args, res, obs⟩ := selected_real _ _ _ _ _ _ _ _ selected typed resolver
    exact ⟨by rw [args]; rfl,res,obs⟩
  · cases lhs <;> simp [ValueHasType] at left
    cases rhs <;> simp [ValueHasType] at right
    cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?,
        Core.DataType.option?, VecElem.type] at typed <;>
      subst out <;> cases Option.some.inj selected <;> exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨args, res, obs⟩ := selected_fixed env world _ _ _ kind lhs rhs _ left right selected typed resolver
    exact ⟨by rw [args]; rfl,res,obs⟩
  · cases lhs <;> simp [ValueHasType] at left
    cases rhs <;> simp [ValueHasType] at right
    obtain ⟨args, res, obs⟩ := selected_text _ _ _ _ _ _ _ selected typed resolver
    exact ⟨by rw [args]; rfl,res,obs⟩
  · cases lhs <;> simp [ValueHasType] at left
    cases rhs <;> simp [ValueHasType] at right
    cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at typed <;>
      subst out <;> cases Option.some.inj selected <;> exact ⟨rfl,rfl,rfl⟩


/-- The opcode metadata and the constructor theorem use these exact alternatives.
An exact literal equality can take the Boolean constant route. -/
def binaryTags : List String :=
  let order : List Comparison := [.eq,.ne,.lt,.le,.gt,.ge]
  let arithmetic : List Arithmetic := [.add,.sub,.mul,.div]
  [(Opcode.boolean (p := .optimization) false).tag, (Opcode.boolAnd (p := .optimization)).tag,
    (Opcode.boolOr (p := .optimization)).tag] ++ order.map Comparison.tag ++
    (arithmetic.map fun op => (Opcode.exactOp (p := .optimization) (.nat op)).tag) ++
    (arithmetic.map fun op => (Opcode.exactOp (p := .optimization) (.int op)).tag) ++
    [(Opcode.exactOp (p := .optimization) .natIntDiv).tag, (Opcode.exactOp (p := .optimization) .intNatDiv).tag] ++
    (arithmetic.map fun op => (Opcode.realOp (p := .optimization) .binary32 (.binary op)).tag) ++
    (arithmetic.map fun op => (Opcode.realOp (p := .optimization) .binary64 (.binary op)).tag) ++
    ([BinaryFloat.Format.binary32,.binary64].map fun f => (Opcode.realOp (p := .optimization) f .complex).tag) ++
    ([VecOp.push,.get].map fun step => (Opcode.vecOp (p := .optimization) .int step).tag) ++
    [(Opcode.textOp (p := .optimization) .boundary).tag]

/-- The exact alternatives for one source operator. Only equality and
inequality of exact literals can become Boolean constants. -/
def binaryOperatorTags : BinaryOp → List String
  | .add => arithmetic .add ++ represented .add
  | .sub => arithmetic .sub ++ represented .sub
  | .mul => arithmetic .mul ++ represented .mul
  | .div => arithmetic .div ++ [exactTag .natIntDiv, exactTag .intNatDiv] ++ represented .div
  | .and => [(Opcode.boolAnd (p := .optimization)).tag]
  | .or => [(Opcode.boolOr (p := .optimization)).tag]
  | .eq => [constant, Comparison.eq.tag]
  | .ne => [constant, Comparison.ne.tag]
  | .lt => [Comparison.lt.tag]
  | .le => [Comparison.le.tag]
  | .gt => [Comparison.gt.tag]
  | .ge => [Comparison.ge.tag]
  | .complex f => [(Opcode.realOp (p := .optimization) f .complex).tag]
  | .push => [(Opcode.vecOp (p := .optimization) .int .push).tag]
  | .item => [(Opcode.vecOp (p := .optimization) .int .get).tag]
  | .boundary => [(Opcode.textOp (p := .optimization) .boundary).tag]
where
  constant := (Opcode.boolean (p := .optimization) false).tag
  exactTag (op : ExactOp) := (Opcode.exactOp (p := .optimization) op).tag
  arithmetic (op : Arithmetic) := [exactTag (.nat op), exactTag (.int op)]
  represented (op : Arithmetic) := [BinaryFloat.Format.binary32, .binary64].map fun f =>
    (Opcode.realOp (p := .optimization) f (.binary op)).tag

/-- Exercise the actual selector at concrete, well-typed scalar signatures.
These ten ordered operand pairs provide a witness for every instruction tag.
The literal equality path has its own witness in the same registry. -/
def witnessedBinaryTags (op : BinaryOp) : List String :=
  let n : Core.DataType := .pure .nat
  let i : Core.DataType := .pure .int
  let b : Core.DataType := .pure .bool
  let f32 : Core.DataType := .pure (.real .binary32)
  let f64 : Core.DataType := .pure (.real .binary64)
  let v : Core.DataType := .pure (.vec .int)
  let s : Core.DataType := .pure .string
  let inputs := [(n,n), (i,i), (n,i), (i,n), (b,b), (f32,f32), (f64,f64), (v,i), (s,s), (s,i)]
  let instruction := fun (args : Core.DataType × Core.DataType) => do
    let code : Opcode .optimization ← binaryCode op args.1 args.2
    guard ([n,i,b,f32,f64,.pure (.complex .binary32),.pure (.complex .binary64),v,.pure (.option .int)].any fun result =>
      decide (Core.Typing.BinaryTyping op args.1 args.2 result) && Ty.ofCore result == some code.result)
    return code.tag
  let folded := VastitasKernel.MidIR.ExactFold.literalComparison op (.natural 0) (.natural 0)
  (folded.map fun value => (Opcode.boolean (p := .optimization) value).tag).toList ++
    (inputs.filterMap instruction).eraseDups

/-- Every listed alternative occurs at a checked signature or a foldable
literal pair. The constructor-wide upper bound alone cannot establish this. -/
theorem binary_operator_tags_witnessed (op : BinaryOp) : binaryOperatorTags op = witnessedBinaryTags op := by
  cases op with
  | complex f => cases f <;> decide
  | _ => decide

private theorem operatorTags_subset (op : BinaryOp) : binaryOperatorTags op ⊆ binaryTags := by
  cases op with
  | complex f => cases f <;> decide
  | _ => decide

private theorem numeric_selection (env : Environment) (op : BinaryOp) (a b : VastitasKernel.MidIR.ExactFold.Scalar)
    (out : Core.DataType) (rule : Core.Typing.BinaryTyping op a.type b.type out) :
    ∃ (c : Opcode .optimization) (d : Opcode .execution),
      binaryCode op a.type b.type = some c ∧ binaryCode op a.type b.type = some d ∧
      c.execute env = some d ∧ c.valid env = true ∧ d.valid env = true ∧ c.tag ∈ binaryOperatorTags op := by
  cases a <;> cases b <;> cases op <;>
    simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?,
      VastitasKernel.MidIR.ExactFold.Scalar.type] at rule <;>
    exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by decide⟩

/-- Every checked binary signature for actual Core operands selects a valid
instruction in both phases. The declared nominal sort is recovered from the
finite operand when equality is over a carrier or Hom set. -/
theorem binary_signature_selected {op : BinaryOp} {l r out : Core.DataType}
    (env : Core.Declarations) (world : World) (lhs rhs : Value)
    (rule : Core.Typing.BinaryTyping op l r out)
    (lt : ValueHasType env world lhs l) (rt : ValueHasType env world rhs r) :
    ∃ (c : Opcode .optimization) (d : Opcode .execution),
      binaryCode op l r = some c ∧ binaryCode op l r = some d ∧ c.execute env.indexed = some d ∧
      c.valid env.indexed = true ∧ d.valid env.indexed = true ∧ c.tag ∈ binaryOperatorTags op := by
  rcases input_shapes rule with
    ⟨a,b⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨s,rfl,rfl⟩ | ⟨f,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨kind,rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩
  · obtain ⟨lhsNum,rfl,_⟩ := numeric_value env world a lt
    obtain ⟨rhsNum,rfl,_⟩ := numeric_value env world b rt
    exact numeric_selection env.indexed op lhsNum rhsNum out rule
  · cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at rule <;>
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by decide⟩
  · cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at rule <;>
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by decide⟩
  · have known : (FiniteSort.tags env.indexed s).isSome = true := by
      cases lhs <;> simp [ValueHasType] at lt
      obtain ⟨rfl, tag⟩ := lt
      cases found : FiniteSort.tags env.indexed _ <;> simp_all
    cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at rule <;>
      exact ⟨_,_,rfl,rfl,rfl,known,known,by simp only [Opcode.tag, Comparison.tag]; decide⟩
  · cases op
    case complex g =>
      obtain ⟨same,_,_⟩ := rule
      cases same
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,List.Mem.head _⟩
    all_goals cases f <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at rule <;>
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by decide⟩
  · cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at rule <;>
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by decide⟩
  · cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at rule <;>
      cases kind <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by decide⟩
  · cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at rule <;>
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by decide⟩
  · cases op <;> simp [Core.Typing.BinaryTyping, Core.DataType.represented, Core.DataType.fixed, Core.DataType.element?] at rule <;>
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,by decide⟩


/-- The actual binary builder covers the exact literal optimization as well
as ordered operand evaluation. In each live instruction the selected operand
and result types, nominal comparison and semantic operation agree in both phases. -/
theorem binary_operator_coverage (m : Core.Module) (op : BinaryOp) (left right : Core.Term)
    (out : Core.Result) (values : Values) (world : World) (r : Resolver) :
    LowersBinary op left right out ∧
    (∀ b, VastitasKernel.MidIR.ExactFold.literalComparison op left right = some b →
      IndexedEvaluation.Evaluates m values (.binary op left right out) (.boolean b) ∧
      (Opcode.boolean (p := .optimization) b).tag ∈ binaryOperatorTags op) ∧
    ∀ lhs rhs, Core.Typing.BinaryTyping op left.result.type right.result.type out.type →
      ValueHasType m.declarations world lhs left.result.type →
      ValueHasType m.declarations world rhs right.result.type →
      ∃ (c : Opcode .optimization) (d : Opcode .execution),
        binaryCode op left.result.type right.result.type = some c ∧
        binaryCode op left.result.type right.result.type = some d ∧
        c.tag ∈ binaryOperatorTags op ∧ c.execute m.declarations.indexed = some d ∧
        c.valid m.declarations.indexed = true ∧ d.valid m.declarations.indexed = true ∧
        [left.result.type,right.result.type].mapM Ty.ofCore = some c.operands ∧
        Ty.ofCore out.type = some c.result ∧
        [left.result.type,right.result.type].mapM Ty.ofCore = some d.operands ∧
        Ty.ofCore out.type = some d.result ∧
        denote m.declarations.indexed c [lhs,rhs] r = evalBinary op lhs rhs ∧
        denote m.declarations.indexed d [lhs,rhs] r = evalBinary op lhs rhs := by
  refine ⟨lowers_binary .., ?_, ?_⟩
  · intro b fold
    refine ⟨ExactFold.literal_comparison_evaluates m values out fold, ?_⟩
    cases op <;> first
    | exact List.Mem.head _
    | change (none : Option Bool) = some b at fold; cases fold
  · intro lhs rhs typed hl hr
    obtain ⟨c,d,hc,hd,executed,vc,vd,tag⟩ := binary_signature_selected m.declarations world lhs rhs typed hl hr
    obtain ⟨ac,rc,oc⟩ := selected_binary m.declarations world lhs rhs _ c typed hl hr hc vc r
    obtain ⟨ad,rd,od⟩ := selected_binary m.declarations world lhs rhs _ d typed hl hr hd vd r
    exact ⟨c,d,hc,hd,tag,executed,vc,vd,ac,rc,ad,rd,oc,od⟩

/-- The constructor-wide registry contains every per-operator alternative. -/
theorem binary_constructor_coverage (m : Core.Module) (op : BinaryOp) (left right : Core.Term)
    (out : Core.Result) (values : Values) (world : World) (r : Resolver) :
    LowersBinary op left right out ∧
    (∀ b, VastitasKernel.MidIR.ExactFold.literalComparison op left right = some b →
      IndexedEvaluation.Evaluates m values (.binary op left right out) (.boolean b) ∧
      (Opcode.boolean (p := .optimization) b).tag ∈ binaryTags) ∧
    ∀ lhs rhs, Core.Typing.BinaryTyping op left.result.type right.result.type out.type →
      ValueHasType m.declarations world lhs left.result.type →
      ValueHasType m.declarations world rhs right.result.type →
      ∃ (c : Opcode .optimization) (d : Opcode .execution),
        binaryCode op left.result.type right.result.type = some c ∧
        binaryCode op left.result.type right.result.type = some d ∧
        c.tag ∈ binaryTags ∧ c.execute m.declarations.indexed = some d ∧
        c.valid m.declarations.indexed = true ∧ d.valid m.declarations.indexed = true ∧
        [left.result.type,right.result.type].mapM Ty.ofCore = some c.operands ∧
        Ty.ofCore out.type = some c.result ∧
        [left.result.type,right.result.type].mapM Ty.ofCore = some d.operands ∧
        Ty.ofCore out.type = some d.result ∧
        denote m.declarations.indexed c [lhs,rhs] r = evalBinary op lhs rhs ∧
        denote m.declarations.indexed d [lhs,rhs] r = evalBinary op lhs rhs := by
  obtain ⟨lowered, fold, instructions⟩ := binary_operator_coverage m op left right out values world r
  refine ⟨lowered, fun b h => ⟨(fold b h).1, operatorTags_subset op (fold b h).2⟩, ?_⟩
  intro lhs rhs typed hl hr
  obtain ⟨c,d,hc,hd,tag,rest⟩ := instructions lhs rhs typed hl hr
  exact ⟨c,d,hc,hd,operatorTags_subset op tag,rest⟩

end VastitasOracle.MidIR
