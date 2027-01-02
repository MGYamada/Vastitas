import cli.Verification.Pieces
import Std.Data.HashSet.Basic

/-! The Lean terms of the models that the capture worker prints, one kind of model
for each kind of LLVM publication. Every identifier and every piece of syntax
is fixed here. A model gives only names from a closed list, numerals and
checked identifiers, and anything else is an error. -/
namespace Vastitas.Host.Verification

/-- The kind of a model: a program, or a library without `main`. -/
inductive Kind where
  | program | library
  deriving BEq

/-- The model of a kind of LLVM publication. No certificate covers the other
kinds. -/
def Kind.published : String → Option Kind
  | "program" => some .program
  | "library" => some .library
  | _ => none

/-- The name of the model for the capture worker. -/
def Kind.name : Kind → String
  | .program => "program"
  | .library => "library"

def Kind.named : String → Kind
  | "library" => .library
  | _ => .program

/-- The kind of a captured model. -/
def Kind.of (model : Json) : Kind := (model.get "kind").str?.elim .program Kind.named

/-- The Oracle namespace of the certificate, which covers both kinds. -/
def certificateNamespace := "FlowCertificate"

private def mapped (items : Array Json) (term : Json → Gen String) : Gen String :=
  commas <$> items.mapM term

/-! ## Programs and libraries -/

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
  | "F32<CC>" => some "(.complex .binary32)"
  | "F64<CC>" => some "(.complex .binary64)"
  | "Option" => some ".option"
  | "Vec" => some ".vec"
  | "Result" => some ".outcome"
  | "IOError" => some ".fault"
  | "String" => some ".text"
  | _ => none

/-- A step on a string. -/
private def textStep : String → Option String
  | "text_bytes" => some ".bytes"
  | "text_scalars" => some ".scalars"
  | "text_boundary" => some ".boundary"
  | "text_eq" => some ".equal"
  | "text_ne" => some ".differ"
  | _ => none

/-- A step on a result. -/
private def resultStep : String → Option String
  | "result_ok" => some ".ok"
  | "result_err" => some ".err"
  | "result_is_ok" => some ".isOk"
  | "result_get_ok" => some ".getOk"
  | "result_get_err" => some ".getErr"
  | _ => none

/-- A step on a vector. -/
private def vecStep : String → Option String
  | "vec_new" => some ".new"
  | "vec_push" => some ".push"
  | "vec_len" => some ".len"
  | "vec_get" => some ".get"
  | _ => none

/-- A step on an option. -/
private def optionStep : String → Option String
  | "option_none" => some ".none"
  | "option_some" => some ".some"
  | "option_is_some" => some ".isSome"
  | "option_get" => some ".get"
  | _ => none

/-- The kind of the payload of an option, and of the value and the error of
a result: an object of the exact runtime. -/
private def payloadKind : String → Option String
  | "Nat" => some ".nat"
  | "Int" => some ".int"
  | "Pair<Nat>" => some "(.pair .nat)"
  | "Pair<Int>" => some "(.pair .int)"
  | "Option" => some ".option"
  | "Vec" => some ".vec"
  | "IOError" => some ".fault"
  | "String" => some ".text"
  | _ => none

/-- The format of a represented scalar and the exponent of two that bounds its bits. -/
private def format : Json → Gen (String × Nat)
  | .str "F32<RR>" => return (".binary32", 32)
  | .str "F64<RR>" => return (".binary64", 64)
  | _ => throw "unknown floating-point format"

private def realOperator : String → Option String
  | "f32_of_int" => some ".binary32 (.scalar .ofInt)"
  | "f32_floor_int" => some ".binary32 (.scalar .floor)"
  | "f32_abs" => some ".binary32 (.scalar .abs)"
  | "f32_real_part" => some ".binary32 (.scalar (.component false))"
  | "f32_imag_part" => some ".binary32 (.scalar (.component true))"
  | "f32_complex" => some ".binary32 .complex"
  | "f64_of_int" => some ".binary64 (.scalar .ofInt)"
  | "f64_floor_int" => some ".binary64 (.scalar .floor)"
  | "f64_abs" => some ".binary64 (.scalar .abs)"
  | "f64_real_part" => some ".binary64 (.scalar (.component false))"
  | "f64_imag_part" => some ".binary64 (.scalar (.component true))"
  | "f64_complex" => some ".binary64 .complex"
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
  | "fault_unexpected_eof" => some "(.fault .unexpectedEof)"
  | "fault_invalid_utf8" => some "(.fault .invalidUtf8)"
  | "fault_invalid_integer" => some "(.fault .invalidInteger)"
  | "fault_out_of_range" => some "(.fault .outOfRange)"
  | "fault_read_fault" => some "(.fault .readFault)"
  | "fault_write_fault" => some "(.fault .writeFault)"
  | "fault_os" => some "(.fault .os)"
  | "fault_kind" => some "(.fault .kind)"
  | "fault_tag" => some ".faultTag"
  | "fault_get_invalid_utf8" => some "(.faultPart .invalidUtf8)"
  | "fault_get_read_fault" => some "(.faultPart .readFault)"
  | "fault_get_write_fault" => some "(.faultPart .writeFault)"
  | "fault_get_os" => some "(.faultPart .os)"
  | "fault_get_kind" => some "(.faultPart .kind)"
  | _ => none

/-- The kind of a value. -/
def valueKind (j : Json) : Gen String := do
  let some term := j.str?.bind kindTerm | throw "unsupported value kind"
  return term

private def naturals (refs : Json) : Gen String := do
  let .arr refs := refs | throw "invalid SSA index"
  mapped refs natural

private def comparison : String → Option String
  | "exact.eq.v1" => some ".eq"
  | "exact.ne.v1" => some ".ne"
  | "exact.lt.v1" => some ".lt"
  | "exact.le.v1" => some ".le"
  | "exact.gt.v1" => some ".gt"
  | "exact.ge.v1" => some ".ge"
  | _ => none

private def cellType : Json → Gen (String × Nat × Nat)
  | .str "f32" => return (".f32", 32, 1)
  | .str "f64" => return (".f64", 64, 1)
  | .str "z32" => return (".complexF32", 32, 2)
  | .str "z64" => return (".complexF64", 64, 2)
  | _ => throw "unknown scalar cell type"

/-- An operation of a control-flow block. -/
def flowOp (step : Json) : Gen String := do
  let binary := fun name (a b : Json) =>
    return s!".bool{name} {← natural a} {← natural b}"
  match step with
  | .arr #[.str "nat", value] => do
    let literal ← decimal value
    require (!literal.startsWith "-") "negative natural literal"
    return s!".exact (.nat ({literal}))"
  | .arr #[.str "int", value] => return s!".exact (.int ({← decimal value}))"
  | .arr #[.str "invoke", callee, refs] =>
    return s!".invoke {← natural callee} [{← naturals refs}]"
  | .arr #[.str "apply", op, refs] => do
    let some op := op.str?.bind operator | throw "unknown operator"
    return s!".exact (.apply {op} [{← naturals refs}])"
  | .arr #[.str "compare", .str sort, op, a, b] =>
    unless sort == "Nat" || sort == "Int" do throw "unsupported instruction"
    let some op := op.str?.bind comparison | throw "unknown comparison"
    return s!".exact (.compare {← valueKind (.str sort)} {op} {← natural a} {← natural b})"
  | .arr #[.str "unit"] => return ".unit"
  | .arr #[.str "transfer", kind, slot, src] => do
    let source ← if src == .null then pure "none" else pure s!"(some {← natural src})"
    return s!".transfer {(← cellType kind).1} {← natural slot} {source}"
  | .arr #[.str "bool", .bool value] => return s!".boolean {value}"
  | .arr #[.str "not", a] => return s!".boolNot {← natural a}"
  | .arr #[.str "and", a, b] => binary "And" a b
  | .arr #[.str "or", a, b] => binary "Or" a b
  | .arr #[.str "eq", a, b] => binary "Eq" a b
  | .arr #[.str "ne", a, b] => binary "Ne" a b
  | .arr #[.str "finite", n] => return s!".finite {← natural n}"
  | .arr #[.str "status", n] => return s!".status ({← decimal n})"
  | .arr #[.str "finite_eq", a, b] => return s!".finiteEq {← natural a} {← natural b}"
  | .arr #[.str "finite_ne", a, b] => return s!".finiteNe {← natural a} {← natural b}"
  | .arr #[.str "lookup", table, refs] => return s!".lookup {← natural table} [{← naturals refs}]"
  | .arr #[.str "real", kind, bits] => do
    let (format,width) ← format kind
    let literal ← decimal bits
    require (literal.toNat?.any (· < 2 ^ width)) "invalid floating-point literal"
    return s!".real {format} {literal}"
  | .arr #[.str "real_op", op, refs] => do
    let some op := op.str?.bind realOperator | throw "unknown floating-point operator"
    return s!".realOp {op} [{← naturals refs}]"
  | .arr #[.str "real_compare", kind, op, a, b] => do
    let some op := op.str?.bind comparison | throw "unknown comparison"
    return s!".realCompare {(← format kind).1} {op} {← natural a} {← natural b}"
  | .arr #[.str "option", payload, step, a] => do
    let some payload := payload.str?.bind payloadKind | throw "unsupported option payload"
    let some step := step.str?.bind optionStep | throw "unknown option step"
    return s!".option {payload} {step} {← natural a}"
  | .arr #[.str "vec", .str "Int", step, refs] => do
    let some step := step.str?.bind vecStep | throw "unknown vector step"
    return s!".vec .int {step} [{← naturals refs}]"
  | .arr #[.str "result", value, error, step, a] => do
    let some value := value.str?.bind payloadKind | throw "unsupported result value"
    let some error := error.str?.bind payloadKind | throw "unsupported result error"
    let some step := step.str?.bind resultStep | throw "unknown result step"
    return s!".outcome {value} {error} {step} {← natural a}"
  | .arr #[.str "string", .str value] => return s!".string {stringLiteral value}"
  | .arr #[.str "text", step, refs] => do
    let some step := step.str?.bind textStep | throw "unknown string step"
    return s!".text {step} [{← naturals refs}]"
  | _ => throw "unsupported instruction"

private def below (bound : Nat) (j : Json) (message : String) : Gen Nat := do
  let some n := j.nat? | throw message
  require (n < bound) message
  return n

/-- Every word is checked before the certificate constructs a UInt32 or
UInt64. Neither an excessive word nor a repeated slot can silently wrap. -/
def flowTransfers (model : Json) : Gen String := do
  match model.get? "transfers" with
  | none | some .null => return "none"
  | some (.arr entries) =>
    require (Kind.of model == .program && entries.size ≤ 4096) "invalid cell transfer log"
    let mut seen : Std.HashSet Nat := {}
    let mut rows := #[]
    for entry in entries do
      let .arr fields := entry | throw "invalid cell transfer row"
      let slot :: kind :: words := fields.toList | throw "incomplete cell transfer"
      let id ← below 100000 slot "invalid cell slot"
      require (!seen.contains id) "repeated cell slot"
      seen := seen.insert id
      let (name, width, count) ← cellType kind
      require (words.length == count) "wrong number of cell components"
      let parts ← words.mapM fun w => toString <$> below (2^width) w "cell component out of range"
      rows := rows.push s!"({id}, {name} {String.intercalate " " parts})"
    return s!"some [{commas rows}]"
  | _ => throw "invalid cell transfer log"

/-- The callee of a storage call, named by the end of its ABI name. -/
private def storageCallee : Json → Gen String
  | .str "allocate" => return ".allocate"
  | .str "drop" => return ".drop"
  | .str "fill" => return ".fill"
  | .str "store" => return ".store"
  | .str "expect" => return ".expect"
  | .str "exchange" => return ".exchange"
  | .str "copy" => return ".copy"
  | .str "gemm" => return ".gemm"
  | .str "pack3" => return ".pack3"
  | .str "regroup3" => return ".regroup3"
  | .str "diagonal_scale" => return ".diagonalScale"
  | .str "diagonal_adjoint" => return ".diagonalAdjoint"
  | .str "diagonal_pair" => return ".diagonalPair"
  | _ => throw "unknown storage callee"

private def storageWord (word : Json) : Gen String := do
  return toString (← below (2 ^ 64) word "invalid storage word")

/-- The words of a storage call. Each is a constant or the slot of an extent of
the run. -/
private def storageWords (values : Json) : Gen String := do
  let .arr values := values | throw "invalid storage words"
  mapped values fun
    | .arr #[.str "extent", slot] => return s!".extent {← natural slot}"
    | word => return s!".constant {← storageWord word}"

/-- The places of the source that the report of an `expect` names. -/
private def sourcePlaces (places : Json) : Gen String := do
  let .arr places := places | throw "invalid source places"
  mapped places fun
    | .arr #[line, column, .arr path] => do
      let path ← mapped path fun
        | .str part => return stringLiteral part
        | _ => throw "invalid function path"
      return s!"⟨{← natural line}, {← natural column}, [{path}]⟩"
    | _ => throw "invalid source place"

/-- A storage call: its words, its coefficient tables by position, and the
places of its source. -/
private def storageCall (name arguments tables places : Json) : Gen String := do
  let .arr tables := tables | throw "invalid storage coefficient tables"
  let tables ← mapped tables fun
    | .arr #[table, .bool uniform] => return s!"({← natural table}, {uniform})"
    | _ => throw "invalid storage coefficient table"
  return s!"⟨{← storageCallee name}, [{← storageWords arguments}], [{tables}], [{← sourcePlaces places}]⟩"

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
    | .arr #[.str "invoke", name, arguments, tables, places, normal, failed] =>
      pure s!".invoke {← storageCall name arguments tables places} {← flowEdge normal} {← flowEdge failed}"
    | .arr #[.str "fail"] => pure ".fail"
    | .arr #[.str "fail", .str "extent"] => pure ".fail (some .extent)"
    | .arr #[.str "fail", .str "guard"] => pure ".fail (some .guard)"
    | _ => throw "unsupported control-flow terminator"
  return s!"⟨[{← mapped (← block.arrField "params") valueKind}], " ++
    s!"[{← mapped (← block.arrField "ops") flowOp}], {exit}⟩"

/-- A function of a control-flow model. An exported function has the name of
its source function. -/
def flowFunction (f : Json) : Gen String := do
  let exported ← match f.get? "exported" with
    | none => pure "none"
    | some (.str name) => pure s!"some {stringLiteral name}"
    | _ => throw "invalid exported name"
  return s!"⟨{← valueKind (← f.field "result")}, " ++
    s!"#[{← mapped (← f.arrField "blocks") flowBlock}], {exported}⟩"

/-- The parameters and the result that the callers of a function read. -/
def flowSignature (f : Json) : Gen String := do
  let some entry := (← f.arrField "blocks")[0]? | throw "empty control-flow function"
  return s!"⟨[{← mapped (← entry.arrField "params") valueKind}], {← valueKind (← f.field "result")}⟩"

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

/-- The coefficient tables of the storage calls of a control-flow model. -/
def flowDiagonals (model : Json) : Gen String := do
  match model.get? "diagonals" with
  | none => return "#[]"
  | some (.arr tables) => return s!"#[{← mapped tables fun
      | .arr words => return s!"[{← mapped words storageWord}]"
      | _ => throw "invalid coefficient table"}]"
  | _ => throw "invalid coefficient tables"

/-- The entry of a control-flow model. A library has none. -/
def flowEntry (model : Json) : Gen String := do
  match ← model.field "entry" with
  | .null => return "none"
  | entry => return s!"(some {← natural entry})"

end Vastitas.Host.Verification
