import cli.Verification.Pieces

/-! The Lean terms of the models that the capture worker prints, one kind of model
for each kind of LLVM publication. Every identifier and every piece of syntax
is fixed here. A model gives only names from a closed list, numerals and
checked identifiers, and anything else is an error. -/
namespace Vastitas.Host.Verification

/-- The certificate that covers a model. -/
inductive Kind where
  | boxed | flow | finite | storage | entry | dispatch | library | forward | lookup | binary
  deriving BEq

/-- The certificate of a kind of LLVM publication. No certificate covers the
other kinds. -/
def Kind.published : String → Option Kind
  | "boxed-exact-program" => some .boxed
  | "boxed-control-flow" => some .flow
  | "finite-program" => some .finite
  | "storage-program" | "storage-gemm-program" => some .storage
  | "entry-status" => some .entry
  | "assembled-bool" => some .dispatch
  | "boxed-exact-library" => some .library
  | "static-call" => some .forward
  | "unary-lookup" => some .lookup
  | "binary-lookup" => some .binary
  | _ => none

/-- The name of the model for the capture worker. -/
def Kind.name : Kind → String
  | .boxed => "program"
  | .flow => "flow"
  | .finite => "finite"
  | .storage => "storage"
  | .entry => "entry"
  | .dispatch => "dispatch"
  | .library => "library"
  | .forward => "forward"
  | .lookup => "lookup"
  | .binary => "binary"

def Kind.named : String → Kind
  | "flow" => .flow
  | "finite" => .finite
  | "storage" => .storage
  | "entry" => .entry
  | "dispatch" => .dispatch
  | "library" => .library
  | "forward" => .forward
  | "lookup" => .lookup
  | "binary" => .binary
  | _ => .boxed

/-- The kind of a captured model. -/
def Kind.of (model : Json) : Kind := (model.get "kind").str?.elim .boxed Kind.named

/-- The Oracle namespace of the certificate. -/
def Kind.namespace : Kind → String
  | .boxed => "BoxedCertificate"
  | .flow => "FlowCertificate"
  | .finite => "FiniteCertificate"
  | .storage => "StorageCertificate"
  | .entry => "EntryCertificate"
  | .dispatch => "DispatchCertificate"
  | .library => "LibraryCertificate"
  | .forward => "ForwardCertificate"
  | .lookup => "LookupCertificate"
  | .binary => "BinaryCertificate"

/-- A table lookup, unary, binary or behind a forwarding call. -/
def Kind.table (k : Kind) : Bool := k == .forward || k == .lookup || k == .binary

/-- A library without `main` has no integer result. -/
def Kind.noMain (k : Kind) : Bool := k == .library || k.table

private def mapped (items : Array Json) (term : Json → Gen String) : Gen String :=
  commas <$> items.mapM term

/-! ## Exact programs -/

private def kindTerm : String → Option String
  | "Int" => some ".int"
  | "Nat" => some ".nat"
  | "Bool" => some ".bool"
  | "Unit" => some ".unit"
  | "Finite" => some ".finite"
  | "Status" => some ".status"
  | "Pair<Int>" => some "(.pair .int)"
  | "Pair<Nat>" => some "(.pair .nat)"
  | "F32<RR>" => some "(.real .binary32)"
  | "F64<RR>" => some "(.real .binary64)"
  | _ => none

/-- The format of a represented scalar and the exponent of two that bounds its bits. -/
private def format : Json → Gen (String × Nat)
  | .str "F32<RR>" => return (".binary32", 32)
  | .str "F64<RR>" => return (".binary64", 64)
  | _ => throw "unknown floating-point format"

private def realOperator : String → Option String
  | "f32_neg" => some ".binary32 .neg"
  | "f32_add" => some ".binary32 (.binary .add)"
  | "f32_sub" => some ".binary32 (.binary .sub)"
  | "f32_mul" => some ".binary32 (.binary .mul)"
  | "f32_div" => some ".binary32 (.binary .div)"
  | "f64_neg" => some ".binary64 .neg"
  | "f64_add" => some ".binary64 (.binary .add)"
  | "f64_sub" => some ".binary64 (.binary .sub)"
  | "f64_mul" => some ".binary64 (.binary .mul)"
  | "f64_div" => some ".binary64 (.binary .div)"
  | _ => none

private def operator : String → Option String
  | "int_add" => some "(.int .add)"
  | "int_sub" => some "(.int .sub)"
  | "int_mul" => some "(.int .mul)"
  | "int_div" => some "(.int .div)"
  | "nat_add" => some "(.nat .add)"
  | "nat_sub" => some "(.nat .sub)"
  | "nat_mul" => some "(.nat .mul)"
  | "nat_div" => some "(.nat .div)"
  | "nat_int_div" => some ".natIntDiv"
  | "int_nat_div" => some ".intNatDiv"
  | "int_neg" => some ".neg"
  | "nat_to_int" => some ".natToInt"
  | "nat_pair" => some "(.pair .nat)"
  | "nat_pair_first" => some "(.project .nat true)"
  | "nat_pair_second" => some "(.project .nat false)"
  | "int_pair" => some "(.pair .int)"
  | "int_pair_first" => some "(.project .int true)"
  | "int_pair_second" => some "(.project .int false)"
  | _ => none

/-- The kind of a value. -/
def valueKind (j : Json) : Gen String := do
  let some term := j.str?.bind kindTerm | throw "unsupported value kind"
  return term

private def naturals (refs : Json) : Gen String := do
  let .arr refs := refs | throw "invalid SSA index"
  mapped refs natural

/-- An instruction of a straight-line function without its constructor, and
whether it is a primitive. -/
private def operation : Json → Gen (Bool × String)
  | .arr #[.str "nat", value] => do
    let literal ← decimal value
    require (!literal.startsWith "-") "negative natural literal"
    return (true, s!"(.nat ({literal}))")
  | .arr #[.str "int", value] => return (true, s!"(.int ({← decimal value}))")
  | .arr #[.str "invoke", callee, refs] =>
    return (false, s!".invoke {← natural callee} [{← naturals refs}]")
  | .arr #[.str "apply", op, refs] => do
    let some op := op.str?.bind operator | throw "unknown boxed operator"
    return (true, s!"(.apply {op} [{← naturals refs}])")
  | _ => throw "unsupported boxed instruction"

/-- An instruction of a straight-line boxed function. -/
def instruction (step : Json) : Gen String := do
  let (primitive,term) ← operation step
  return if primitive then ".primitive " ++ term else term

private def comparison : String → Option String
  | "exact.eq.v1" => some ".eq"
  | "exact.ne.v1" => some ".ne"
  | "exact.lt.v1" => some ".lt"
  | "exact.le.v1" => some ".le"
  | "exact.gt.v1" => some ".gt"
  | "exact.ge.v1" => some ".ge"
  | _ => none

/-- An operation of a control-flow block without its constructor, and whether
it is exact. -/
private def flowOperation (step : Json) : Gen (Bool × String) := do
  let binary := fun name (a b : Json) =>
    return (false, s!".bool{name} {← natural a} {← natural b}")
  match step with
  | .arr #[.str "compare", .str sort, op, a, b] =>
    unless sort == "Nat" || sort == "Int" do throw "unsupported boxed instruction"
    let some op := op.str?.bind comparison | throw "unknown comparison"
    return (true, s!"(.compare {← valueKind (.str sort)} {op} {← natural a} {← natural b})")
  | .arr #[.str "unit"] => return (false, ".unit")
  | .arr #[.str "bool", .bool value] => return (false, s!".boolean {value}")
  | .arr #[.str "not", a] => return (false, s!".boolNot {← natural a}")
  | .arr #[.str "and", a, b] => binary "And" a b
  | .arr #[.str "or", a, b] => binary "Or" a b
  | .arr #[.str "eq", a, b] => binary "Eq" a b
  | .arr #[.str "ne", a, b] => binary "Ne" a b
  | .arr #[.str "finite", n] => return (false, s!".finite {← natural n}")
  | .arr #[.str "status", n] => return (false, s!".status ({← decimal n})")
  | .arr #[.str "finite_eq", a, b] => return (false, s!".finiteEq {← natural a} {← natural b}")
  | .arr #[.str "finite_ne", a, b] => return (false, s!".finiteNe {← natural a} {← natural b}")
  | .arr #[.str "lookup", table, refs] => return (false, s!".lookup {← natural table} [{← naturals refs}]")
  | .arr #[.str "real", kind, bits] => do
    let (format,width) ← format kind
    let literal ← decimal bits
    require (literal.toNat?.any (· < 2 ^ width)) "invalid floating-point literal"
    return (false, s!".real {format} {literal}")
  | .arr #[.str "real_op", op, refs] => do
    let some op := op.str?.bind realOperator | throw "unknown floating-point operator"
    return (false, s!".realOp {op} [{← naturals refs}]")
  | .arr #[.str "real_compare", kind, op, a, b] => do
    let some op := op.str?.bind comparison | throw "unknown comparison"
    return (false, s!".realCompare {(← format kind).1} {op} {← natural a} {← natural b}")
  | _ => operation step

/-- An operation of a control-flow block. -/
def flowOp (step : Json) : Gen String := do
  let (exact,term) ← flowOperation step
  return if exact then ".exact " ++ term else term

private def flowEdge : Json → Gen String
  | .arr #[target, refs] => return s!"⟨{← natural target}, [{← naturals refs}]⟩"
  | _ => throw "invalid control-flow edge"

/-- A control-flow block with its parameters, operations and terminator. -/
def flowBlock (block : Json) : Gen String := do
  let exit ← match ← block.field "exit" with
    | .arr #[.str "ret", r] => pure s!".ret {← natural r}"
    | .arr #[.str "jump", edge] => pure s!".jump {← flowEdge edge}"
    | .arr #[.str "branch", r, yes, no] =>
      pure s!".branch {← natural r} {← flowEdge yes} {← flowEdge no}"
    | _ => throw "unsupported control-flow terminator"
  return s!"⟨[{← mapped (← block.arrField "params") valueKind}], " ++
    s!"[{← mapped (← block.arrField "ops") flowOp}], {exit}⟩"

/-- A function of a control-flow model. -/
def flowFunction (f : Json) : Gen String :=
  return s!"⟨{← valueKind (← f.field "result")}, " ++
    s!"#[{← mapped (← f.arrField "blocks") flowBlock}]⟩"

/-- The parameters and the result that the callers of a function read. -/
def flowSignature (f : Json) : Gen String := do
  let some entry := (← f.arrField "blocks")[0]? | throw "empty control-flow function"
  return s!"⟨[{← mapped (← entry.arrField "params") valueKind}], {← valueKind (← f.field "result")}⟩"

/-- A function of a straight-line model. -/
def boxedFunction (f : Json) : Gen String :=
  return s!"⟨[{← mapped (← f.arrField "params") valueKind}], {← valueKind (← f.field "result")}, " ++
    s!"[{← mapped (← f.arrField "ops") instruction}], {← natural (← f.field "slot")}⟩"

/-- The blocks and labels of the printed values. -/
def outputSites (model : Json) : Gen String := do
  let sites ← match model.get? "outputs" with
    | none => pure #[]
    | some (.arr sites) => pure sites
    | _ => throw "invalid output descriptors"
  let terms ← sites.mapM fun
    | .arr #[block, .null] => return s!"({← natural block}, none)"
    | .arr #[block, .str label] => return s!"({← natural block}, some {stringLiteral label})"
    | .arr #[_, _] => throw "invalid output label"
    | _ => throw "invalid output descriptor"
  return s!"#[{commas terms}]"

/-- The finite tables of a control-flow model. -/
def flowTables (model : Json) : Gen (Array String) := do
  let tables ← match model.get? "tables" with
    | none => pure #[]
    | some (.arr tables) => pure tables
    | _ => throw "invalid finite tables"
  tables.mapM fun
    | .arr #[dims, rows] => return s!"⟨[{← naturals dims}], [{← naturals rows}]⟩"
    | _ => throw "invalid finite table"

/-- The fields of a boxed exact library after its header. -/
def libraryFields (model : Json) : Gen String := do
  let params ← mapped (← model.arrField "params") valueKind
  let result ← valueKind (← model.field "result")
  let steps ← mapped (← model.arrField "steps") fun step => do
    let (exact,term) ← flowOperation step
    require exact "unsupported library step"
    return term
  return s!"[{params}], {result}, [{steps}], {← natural (← model.field "slot")}"

/-! ## Exit statuses, dispatches and tables -/

private def below (bound : Nat) (j : Json) (message : String) : Gen Nat := do
  let some n := j.nat? | throw message
  require (n < bound) message
  return n

/-- An exit status or a phi value as a `UInt8` literal. -/
def statusByte (j : Json) : Gen String :=
  return toString (← below 256 j "invalid exit status")

private def dispatchBody : Json → Gen String
  | .str "argument" => return "DispatchBool.Body.argument"
  | .bool value => return s!"(DispatchBool.Body.constant {value})"
  | _ => throw "invalid dispatch method body"

/-- The fields of a Bool dispatch after its header, with the kernel's proof
that it has at most 4096 sibling methods. -/
def dispatchFields (model : Json) : Gen String := do
  let flag := fun key => do
    let .bool value := model.get key | throw s!"invalid dispatch field {key}"
    return toString value
  let siblings ← model.arrField "siblings"
  let bodies ← mapped siblings dispatchBody
  require (siblings.size ≤ 4096) "a dispatch has at most 4096 sibling methods"
  return s!"{← flag "public"}, {← dispatchBody (← model.field "selected")}, [{bodies}], " ++
    s!"by decide, {← flag "argument"}, {← statusByte (← model.field "yes")}, " ++
    s!"{← statusByte (← model.field "no")}"

private def outputTags (model : Json) : Gen (Array String) := do
  (← model.arrField "outputs").mapM fun tag => return toString (← below 4096 tag "invalid output tag")

/-- The fields of a unary table, with the kernel's proof that it has at most
4096 rows. -/
def tableFields (model : Json) : Gen String := do
  let outputs ← outputTags model
  require (outputs.size ≤ 4096) "a table has at most 4096 rows"
  return s!"header, [{commas outputs}], by decide"

/-- The fields of a binary table, with the kernel's proofs that it is
rectangular and has at most 4096 entries. -/
def binaryFields (model : Json) : Gen String := do
  let side := fun key => do below 4097 (← model.field key) s!"invalid table {key}"
  let height ← side "height"
  let width ← side "width"
  let outputs ← outputTags model
  require (outputs.size == height * width && outputs.size ≤ 4096)
    "a binary table has height times width entries, at most 4096"
  let .bool swapped := model.get "swapped" | throw "invalid table orientation"
  return s!"header, {height}, {width}, [{commas outputs}], by decide, by decide, {swapped}"

/-! ## Finite programs -/

/-- An identifier of the finite LLVM reader: an ASCII letter, and then at most
63 ASCII letters, digits or underscores. -/
private def finiteName (j : Json) : Gen String := do
  let .str text := j | throw "invalid finite LLVM identifier"
  let chars := text.toList
  unless text.utf8ByteSize ≤ 64 && chars.head?.any Char.isAlpha &&
      chars.all (fun c => c.isAlphanum || c == '_') do
    throw "invalid finite LLVM identifier"
  return leanString text

private def finiteWord (j : Json) : Gen Nat := below (2 ^ 32) j "invalid finite LLVM literal"

private def finiteWidth : Json → Gen String
  | .str "bit" => return ".bit"
  | .str "word" => return ".word"
  | _ => throw "unsupported finite LLVM width"

private def finiteOperand : Json → Gen String
  | .arr #[.str "reg", name] => return s!"(.reg {← finiteName name})"
  | .arr #[.str "lit", value] => return s!"(.literal {← finiteWord value})"
  | _ => throw "unsupported finite LLVM operand"

private def finiteList (items : Json) (term : Json → Gen String) : Gen String := do
  let .arr items := items | throw "invalid finite LLVM list"
  mapped items term

private def finiteOperator : String → String → Option String
  | "binary", "and" => some ".band"
  | "binary", "or" => some ".bor"
  | "binary", "add" => some ".add"
  | "binary", "mul" => some ".mul"
  | "compare", "eq" => some ".eq"
  | "compare", "ne" => some ".ne"
  | "compare", "ult" => some ".ult"
  | _, _ => none

/-- An instruction of a finite LLVM block. -/
def finiteInstr : Json → Gen String
  | .arr #[.str "call", dst, width, callee, args] => do
    let args ← finiteList args fun
      | .arr #[width, value] => return s!"⟨{← finiteWidth width}, {← finiteOperand value}⟩"
      | _ => throw "unsupported finite LLVM instruction"
    return s!".call {← finiteName dst} {← finiteWidth width} {← finiteName callee} [{args}]"
  | .arr #[.str "phi", dst, width, incoming] => do
    let pairs ← finiteList incoming fun
      | .arr #[value, label] => return s!"({← finiteOperand value}, {← finiteName label})"
      | _ => throw "unsupported finite LLVM instruction"
    return s!".phi {← finiteName dst} {← finiteWidth width} [{pairs}]"
  | .arr #[.str tag, dst, .str op, width, a, b] => do
    let some op := finiteOperator tag op | throw "unsupported finite LLVM instruction"
    return s!".{tag} {← finiteName dst} {op} {← finiteWidth width} " ++
      s!"{← finiteOperand a} {← finiteOperand b}"
  | _ => throw "unsupported finite LLVM instruction"

/-- The terminator of a finite LLVM block. -/
def finiteExit : Json → Gen String
  | .arr #[.str "ret", width, value] =>
    return s!".ret ⟨{← finiteWidth width}, {← finiteOperand value}⟩"
  | .arr #[.str "jump", label] => return s!".jump {← finiteName label}"
  | .arr #[.str "branch", condition, yes, no] =>
    return s!".branch {← finiteOperand condition} {← finiteName yes} {← finiteName no}"
  | .arr #[.str "switch", value, miss, cases] => do
    let arms ← finiteList cases fun
      | .arr #[key, label] => return s!"({← finiteWord key}, {← finiteName label})"
      | _ => throw "unsupported finite LLVM terminator"
    return s!".switch {← finiteOperand value} {← finiteName miss} [{arms}]"
  | _ => throw "unsupported finite LLVM terminator"

/-- A function of a finite LLVM module. -/
def finiteFunction (f : Json) : Gen String := do
  let .bool internal ← f.field "internal" | throw "invalid finite LLVM linkage"
  let params ← finiteList (← f.field "params") fun
    | .arr #[width, name] => return s!"({← finiteWidth width}, {← finiteName name})"
    | _ => throw "invalid finite LLVM parameter"
  let blocks ← mapped (← f.arrField "blocks") fun block =>
    return s!"⟨{← finiteName (← block.field "label")}, " ++
      s!"[{← mapped (← block.arrField "ops") finiteInstr}], {← finiteExit (← block.field "exit")}⟩"
  return s!"⟨{← finiteName (← f.field "name")}, {internal}, {← finiteWidth (← f.field "result")}, " ++
    s!"[{params}], [{blocks}]⟩"

/-! ## Storage programs -/

/-- The callee of a storage call, named by the end of its ABI name. -/
private def storageCallee : Json → Gen String
  | .str "allocate" => return ".allocate"
  | .str "drop" => return ".drop"
  | .str "fill" => return ".fill"
  | .str "store" => return ".store"
  | .str "expect" => return ".expect"
  | .str "copy" => return ".copy"
  | .str "gemm" => return ".gemm"
  | .str "pack3" => return ".pack3"
  | .str "regroup3" => return ".regroup3"
  | .str "diagonal_scale" => return ".diagonalScale"
  | .str "diagonal_adjoint" => return ".diagonalAdjoint"
  | .str "diagonal_pair" => return ".diagonalPair"
  | _ => throw "unknown storage callee"

private def storageWords (values : Json) : Gen String := do
  let .arr values := values | throw "invalid storage words"
  mapped values fun word => return toString (← below (2 ^ 64) word "invalid storage word")

/-- A step of a storage module: a call, a constant branch or a jump. -/
def storageOp : Json → Gen String
  | .arr #[.str "call", name, arguments, tables] => do
    let .arr tables := tables | throw "invalid storage coefficient tables"
    let tables ← mapped tables fun
      | .arr #[.bool uniform, entries] => return s!"⟨{uniform}, [{← storageWords entries}]⟩"
      | _ => throw "invalid storage coefficient table"
    return s!".call ⟨{← storageCallee name}, [{← storageWords arguments}], [{tables}]⟩"
  | .arr #[.str "branch", .bool condition, target] =>
    return s!".branch {condition} {← natural target}"
  | .arr #[.str "jump", target] => return s!".jump {← natural target}"
  | _ => throw "unsupported storage step"

end Vastitas.Host.Verification
