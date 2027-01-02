import VastitasKernel.LLVM.ExactFlow
import VastitasKernel.LLVM.TableLoad
import VastitasKernel.LLVM.ExitStatus
import VastitasKernel.LLVM.DiagonalConstant

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFlow
open ExactLibrary MidIR

/-- A line in pieces. The kernel compares the pieces of a printed module with
literals and joins no text. -/
abbrev Line := List String

def Line.text (line : Line) : String := String.join line

/-- The pieces of the lines with a separator between them. -/
def separated (separator : String) : List Line → Line
  | [] => []
  | [line] => line
  | line :: rest => line ++ separator :: separated separator rest

def names (kinds : List Kind) : Line := separated ", " (kinds.map fun k => [k.name])

def reg (b s : Nat) : Line := ["%b", toString b, "v", toString s]
def edgeLabel (src dst : Nat) : Line := ["e", toString src, "_", toString dst]
def constantScope (fn block : Nat) : Line := [toString fn, "_", toString block, "_"]
def fnName (id : Nat) : Line := ["@vq_f", toString id]
def runtime (name : String) : Line := ["@vastitas_", name, "_v1"]

def typedArg (kinds : Array Kind) (b r : Nat) : Line :=
  (kinds[r]?.getD .int).abi :: " " :: reg b r

def cmpReg (block slot : Nat) : Line := ["%cmp", toString block, "_", toString slot]

/-- The tag of a value that a call passes to the runtime with its kind. -/
def kindTag : Kind → Nat
  | .int => 0 | .nat => 1 | .bool => 2 | .unit => 3 | .pair .int => 4 | .pair .nat => 5 | .indexed => 6
  -- Real output has its own typed ABI. No variadic call takes these kinds.
  | .real _ => 7 | .finite => 8 | .status => 9 | .complex _ => 10 | .option => 11 | .vec => 12 | .outcome => 13
  | .fault => 14 | .text => 15

def primitiveSymbol (result : Kind) : Line :=
  ["@vastitas_primitive_", (primitiveResults.lookup result).getD "", "_v1"]

/-- The constant array of a finite table. -/
def tableName (id : Nat) : Line := ["@vq_t", toString id]

def realType (f : BinaryFloat.Format) : String := (Kind.real f).abi

/-- Without a NaN every predicate means the comparison of its name. With one,
only `une` holds. -/
def realPredicate : Comparison → String
  | .eq => "oeq" | .ne => "une" | .lt => "olt" | .le => "ole" | .gt => "ogt" | .ge => "oge"

def complexType (f : BinaryFloat.Format) : String := (Kind.complex f).abi

/-- A scalar instruction group has a short tag on the defining instruction.
The reader recovers its input slots, then reprints and compares every byte,
including every temporary register and the runtime signature. -/
def scalarLine (assign rhs : Line) (f : BinaryFloat.Format) (op : RealOp) (slots : String) : Line :=
  assign ++ rhs ++ [" ; scalar.", op.name f, " ", slots]

def scalarRhs (f : BinaryFloat.Format) (b dst : Nat) (r : Line) : ScalarMap → Line
  | .ofInt => ["call ", realType f, " @vastitas_f", toString f.width, "_of_int_v1(ptr "] ++ r ++ [")"]
  | .floor => ["call ptr @vastitas_floor_f", toString f.width, "_v1(", realType f, " "] ++ r ++ [")"]
  | .abs => ["bitcast i", toString f.width, " %intabs", toString b, "_", toString dst, " to ", realType f]
  | .component im => ["extractvalue ", complexType f, " "] ++ r ++ [", ", if im then "1" else "0"]

def scalarTemps (f : BinaryFloat.Format) (b dst : Nat) (r : Line) : ScalarMap → List Line
  | .abs =>
    let place := [toString b, "_", toString dst]
    ["  %integer" :: place ++ [" = bitcast ", realType f, " "] ++ r ++ [" to i", toString f.width],
     "  %intabs" :: place ++ [" = and i", toString f.width, " %integer"] ++ place ++
       [", ", toString (BinaryFloat.signBit f - 1)]]
  | _ => []

def insertReal (f : BinaryFloat.Format) (b dst : Nat) (r : Line) : Line :=
  ["  %insert", toString b, "_", toString dst, " = insertvalue ", complexType f, " poison, ",
   realType f, " "] ++ r ++ [", 0"]

def insertImag (f : BinaryFloat.Format) (b dst : Nat) (r : Line) : Line :=
  ["insertvalue ", complexType f, " %insert", toString b, "_", toString dst, ", ",
   realType f, " "] ++ r ++ [", 1"]

/-- The instructions of an operation carry no fast-math flag. A division tests
its divisor and selects the product when the divisor is a zero. -/
def realLines (f : BinaryFloat.Format) (assign : Line) (b dst : Nat) (reg : Nat → Line) :
    RealOp → List Nat → List Line
  | .scalar k, [a] =>
    scalarTemps f b dst (reg a) k ++ [scalarLine assign (scalarRhs f b dst (reg a) k) f (.scalar k) (toString a)]
  | .complex, [a,c] =>
    [insertReal f b dst (reg a), scalarLine assign (insertImag f b dst (reg c)) f .complex (toString a ++ "," ++ toString c)]
  | .neg, [a] => [assign ++ ["fsub ", realType f, " -0.0, "] ++ reg a]
  | .binary .div, [a,c] =>
    let place := [toString b, "_", toString dst]
    let operands := [realType f, " "] ++ reg a ++ ", " :: reg c
    ["  %zero" :: place ++ [" = fcmp oeq ", realType f, " "] ++ reg c ++ [", 0.0"],
     "  %product" :: place ++ " = fmul " :: operands,
     "  %quotient" :: place ++ " = fdiv " :: operands,
     assign ++ "select i1 %zero" :: place ++ [", ", realType f, " %product"] ++ place ++ [", ", realType f, " %quotient"] ++
       place]
  | .binary op, [a,c] => [assign ++ ["f", op.name, " ", realType f, " "] ++ reg a ++ ", " :: reg c]
  | _, _ => []

/-- The kind of the result of a step on an option. -/
def optionResult (payload : Kind) : OptionOp → Kind
  | .none | .some => .option
  | .isSome => .bool
  | .get => payload

/-- The name of a step on an option in its tag: the step and the kind of the payload. -/
def optionTag (payload : Kind) (step : OptionOp) : String := step.name ++ ":" ++ payload.name

/-- The second argument of the read of a payload: the default value is a pair
for 1, a vector for 2, a string for 3 and the scalar zero for 0, which is
also the option without a value and the `IOError` of the first constructor.
The runtime returns the default value for an option without one. -/
def optionDefault : Kind → OptionOp → String
  | .pair _, .get => ", i32 1"
  | .vec, .get => ", i32 2"
  | .text, .get => ", i32 3"
  | _, .get => ", i32 0"
  | _, _ => ""

/-- The call of a step on an option. The exact runtime borrows the operand. -/
def optionRhs (b : Nat) (payload : Kind) (step : OptionOp) (a : Nat) : Line :=
  ["call ", (optionResult payload step).abi, " @vastitas_", step.name, "_v1(", (optionInput payload step).abi, " "] ++
    reg b a ++ [optionDefault payload step, ")"]

/-- A step on an option. The tag names the step, the kind of the payload and
the operand slot. The reader takes the operation from the tag, then reprints
and compares the line. -/
def optionLine (assign : Line) (b : Nat) (payload : Kind) (step : OptionOp) (a : Nat) : Line :=
  assign ++ optionRhs b payload step a ++ [" ; step.", optionTag payload step, " ", toString a]

/-- The name of a step on a result in its tag: the step and the kinds of the
value and of the error. -/
def resultTag (value error : Kind) (step : ResultOp) : String :=
  step.name ++ ":" ++ value.name ++ ":" ++ error.name

/-- The second argument of the read of a part of a result: the default value
of the kind of the part, as for the read of the payload of an option. The
runtime returns it for a result that holds the other part. -/
def resultDefault (value error : Kind) : ResultOp → String
  | .getOk => optionDefault value .get
  | .getErr => optionDefault error .get
  | _ => ""

/-- The call of a step on a result. The exact runtime borrows the operand. -/
def resultRhs (b : Nat) (value error : Kind) (step : ResultOp) (a : Nat) : Line :=
  ["call ", (resultOutput value error step).abi, " @vastitas_", step.name, "_v1(",
    (resultInput value error step).abi, " "] ++ reg b a ++ [resultDefault value error step, ")"]

/-- A step on a result. The tag names the step, the kinds of the two parts
and the operand slot. The reader takes the operation from the tag, then
reprints and compares the line. -/
def resultLine (assign : Line) (b : Nat) (value error : Kind) (step : ResultOp) (a : Nat) : Line :=
  assign ++ resultRhs b value error step a ++ [" ; step.", resultTag value error step, " ", toString a]

/-- The operands of a call, each with the type of its kind. -/
def typedOperands (b : Nat) (kinds : List Kind) (args : List Nat) : Line :=
  separated ", " ((kinds.zip args).map fun (kind, a) => [kind.abi, " "] ++ reg b a)

/-- The call of a step on a vector. The exact runtime borrows the operands. -/
def vecRhs (b : Nat) (element : VecElem) (step : VecOp) (args : List Nat) : Line :=
  ["call ", (vecResult step).abi, " @vastitas_", step.name element, "_v1("] ++
    typedOperands b (vecInputs element step) args ++ [")"]

/-- A step on a vector. The tag names the step, which names the type of the
items, and the operand slots. The reader takes the operation from the tag,
then reprints and compares the line. -/
def vecLine (assign : Line) (b : Nat) (element : VecElem) (step : VecOp) (args : List Nat) : Line :=
  assign ++ vecRhs b element step args ++ [" ; step.", step.name element, " "] ++
    separated "," (args.map fun a => [toString a])

/-- The private constant of the bytes of a string literal. -/
def textName (fn block slot : Nat) : Line := "@t" :: constantScope fn block ++ [toString slot]

/-- Every byte of the UTF-8 encoding of a string as a backslash and two
hexadecimal digits. No byte of the string stands for itself, so a quote, a
line break and a NUL are digits too. -/
def escapedText (value : String) : String := Id.run do
  let mut data := ByteArray.empty
  for byte in value.toUTF8 do
    data := ((data.push 92).push (Bytes.hexDigit (byte.toNat / 16))).push (Bytes.hexDigit (byte.toNat % 16))
  return String.fromUTF8! data

/-- The constant of a string literal: its bytes without a final NUL. -/
def textGlobal (fn block slot : Nat) (value : String) : Line :=
  textName fn block slot ++
    [" = private constant [", toString value.utf8ByteSize, " x i8] c\"", escapedText value, "\""]

/-- A string literal. The runtime copies the bytes of the constant into a
string object, which the result owns. The call passes the number of the bytes
and the number of the scalars. The tag holds the bytes as the constant does,
each as a backslash and two hexadecimal digits. The reader takes the literal
from the tag, then reprints and compares the line and the constant. -/
def textLine (assign : Line) (fn b dst : Nat) (value : String) : Line :=
  assign ++ ["call ptr @vastitas_text_v1(ptr "] ++ textName fn b dst ++
    [", i64 ", toString value.utf8ByteSize, ", i64 ", toString value.length, ") ; text x", escapedText value]

/-- The call of a step on a string. The exact runtime borrows the operands. -/
def textRhs (b : Nat) (step : TextStep) (args : List Nat) : Line :=
  ["call ", (textResult step).abi, " @vastitas_", step.name, "_v1("] ++
    typedOperands b (textInputs step) args ++ [")"]

/-- A step on a string. The tag names the step and the operand slots. The
reader takes the operation from the tag, then reprints and compares the line. -/
def textStepLine (assign : Line) (b : Nat) (step : TextStep) (args : List Nat) : Line :=
  assign ++ textRhs b step args ++ [" ; step.", step.name, " "] ++
    separated "," (args.map fun a => [toString a])

/-- The name of the runtime function of an exact step. -/
def stepName : Step → Line
  | .compare .nat op .. => ["nat_", Registry.Comparison.short op]
  | .compare .int op .. => ["int_", Registry.Comparison.short op]
  | .apply (.nat op) _ => ["nat_", op.name]
  | .apply (.int op) _ => ["int_", op.name]
  | step => [step.callee]

def stepSymbol (step : Step) : Line := "@vastitas_" :: stepName step ++ ["_v1"]

/-- The private constant of a literal. -/
def constantName (fn block slot : Nat) : Line := "@c" :: constantScope fn block ++ [toString slot]

/-- The call of the runtime for an exact step. -/
def stepLine (step : Step) (fn b dst : Nat) : Line :=
  let args : List Line := match step with
    | .apply _ refs => refs.map fun r => "ptr " :: reg b r
    | .compare _ _ a c => ["ptr " :: reg b a, "ptr " :: reg b c]
    | _ => ["ptr " :: constantName fn b dst]
  "  " :: reg b dst ++ [" = call ", step.abi, " "] ++ stepSymbol step ++ "(" :: separated ", " args ++ [")"]

/-- The octets between the occurrences of `mark`. -/
def pieces (mark : UInt8) : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest => if b == mark then [] :: pieces mark rest else match pieces mark rest with
    | first :: more => (b :: first) :: more
    | [] => [[b]]

/-- A decimal field of a data layout is at least 32. -/
def wideField (field : List UInt8) : Bool :=
  !field.isEmpty && field.all (fun b => 48 ≤ b && b ≤ 57) &&
    32 ≤ field.foldl (fun n b => 10 * n + (b.toNat - 48)) 0

/-- The index of every pointer that a data layout names has at least 32 bits.
The component of a pointer is `p[n]:size:abi[:preferred[:index]]`, and the size
is the default of the index. A pointer without a component has 64 bits. -/
def wideIndex (header : TargetHeader) : Bool :=
  (pieces 45 header.dataLayout.bytes).all fun component =>
    component.head? != some 112 ||
      let fields := pieces 58 component
      ((fields[4]?).orElse fun _ => fields[1]?).any wideField

/-- The lines of a read of a finite table. On a target with a narrow index the
read calls the function of the table. -/
def lookupLines (narrow : Bool) (assign : Line) (b dst : Nat) (reg : Nat → Line) (table : Nat) (dims args : List Nat) : List Line :=
  let place := [toString b, "_", toString dst]
  let register : TableLoad.Reg → Line
    | .ok axis => "%ok" :: place ++ ["_", toString axis]
    | .inside axis => "%in" :: place ++ ["_", toString axis]
    | .base axis => "%base" :: place ++ ["_", toString axis]
    | .index axis => "%index" :: place ++ ["_", toString axis]
    | .row => "%row" :: place
  let operand : TableLoad.Operand → Line
    | .arg axis => reg (args[axis]?.getD 0)
    | .reg r => register r
    | .word n => [toString n]
  let binary (dst : TableLoad.Reg) (name : String) (x y : TableLoad.Operand) : Line :=
    "  " :: register dst ++ [" = ", name, " "] ++ operand x ++ ", " :: operand y
  let instr : TableLoad.Instr → Line
    | .below dst x y => binary dst "icmp ult i32" x y
    | .both dst x y => binary dst "and i1" x y
    | .mul dst x y => binary dst "mul i32" x y
    | .add dst x y => binary dst "add i32" x y
    | .select dst condition x y =>
      "  " :: register dst ++ " = select i1 " :: operand condition ++ ", i32 " :: operand x ++ ", i32 " :: operand y
  let (instrs, row) := TableLoad.address dims
  instrs.map instr ++ if narrow then [assign ++ "call i32 " :: tableName table ++ "(i32 " :: operand row ++ [")"]] else
    ["  %cell" :: place ++ " = getelementptr i32, ptr " :: tableName table ++ ", i32 " :: operand row,
     assign ++ "load i32, ptr %cell" :: place]

/-- Instruction lines inserted in the containing block, before its terminator. -/
def opLines (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable) (kinds : Array Kind) (f b dst : Nat) (op : Op) : List Line :=
  let assign := "  " :: reg b dst ++ [" = "]
  let comparison (predicate : String) (a c : Nat) (note : Line := []) : List Line :=
    ["  " :: cmpReg b dst ++ [" = icmp ", predicate, " i32 "] ++ reg b a ++ ", " :: reg b c ++ note,
     assign ++ "zext i1 " :: cmpReg b dst ++ [" to i32"]]
  match op with
  | .exact step => [stepLine step f b dst]
  | .invoke callee args =>
    [assign ++ ["call ", ((fs[callee]?).map Signature.result |>.getD .int).abi, " "] ++ fnName callee ++
      "(" :: separated ", " (args.map (typedArg kinds b)) ++ [")"]]
  | .unit => [assign ++ ["add i32 0, 0"]]
  | .transfer s slot none =>
    [assign ++ ["load ", (cellKind s).abi, ", ptr %xfer, align 16 ; transfer.read ", cellName s, " ", toString slot]]
  | .transfer s slot (some src) =>
    [["  store ", (cellKind s).abi, " "] ++ reg b src ++ [", ptr %xfer, align 16"],
     assign ++ ["add i32 0, 0 ; transfer.write ", cellName s, " ", toString slot, " ", toString src]]
  | .boolean bit => [assign ++ ["or i32 0, ", if bit then "1" else "0"]]
  | .boolNot a => [assign ++ "xor i32 " :: reg b a ++ [", 1"]]
  | .boolAnd a c => [assign ++ "and i32 " :: reg b a ++ ", " :: reg b c]
  | .boolOr a c => [assign ++ "or i32 " :: reg b a ++ ", " :: reg b c]
  | .boolEq a c => comparison "eq" a c
  | .boolNe a c => comparison "ne" a c
  | .finite ordinal => [assign ++ ["sub i32 ", toString ordinal, ", 0"]]
  | .status value => [assign ++ ["sub i32 ", toString (exitStatus value).toNat, ", 0 ; status ", toString value]]
  | .finiteEq a c => comparison "eq" a c [" ; finite"]
  | .finiteNe a c => comparison "ne" a c [" ; finite"]
  | .lookup table args => lookupLines narrow assign b dst (reg b) table ((tables[table]?).map FiniteTable.dims |>.getD []) args
  | .view a => [assign ++ "bitcast ptr " :: reg b a ++ [" to ptr"],
      "  call void " :: runtime "retain" ++ "(ptr " :: reg b dst ++ [")"]]
  | .real f bits => [assign ++ ["bitcast i", toString f.width, " ", toString bits, " to ", realType f]]
  | .option payload step a => [optionLine assign b payload step a]
  | .vec element step args => [vecLine assign b element step args]
  | .outcome value error step a => [resultLine assign b value error step a]
  | .string value => [textLine assign f b dst value]
  | .text step args => [textStepLine assign b step args]
  | .realOp f op args => realLines f assign b dst (reg b) op args
  | .realCompare f k a c =>
    ["  " :: cmpReg b dst ++ [" = fcmp ", realPredicate k, " ", realType f, " "] ++ reg b a ++ ", " :: reg b c,
     assign ++ "zext i1 " :: cmpReg b dst ++ [" to i32"]]
  | .primitive index inputs result args =>
    [assign ++ ["call ", result.abi, " (ptr, i32, ...) "] ++ primitiveSymbol result ++
      ["(ptr @p", toString index, ", i32 ", toString args.length] ++
      (inputs.zip args).flatMap (fun (k,a) => [", i32 ", toString (kindTag k), ", ", k.abi, " "] ++ reg b a) ++ [")"]]

/-- A called function borrows its entry parameters. Later block parameters each
own the reference passed on the taken edge. Every boxed instruction result owns one. -/
def ownedSlots (block arity : Nat) (kinds : Array Kind) : List Nat :=
  ((kinds.toList.zipIdx.filter fun (k,i) => (block != 0 || arity ≤ i) && k.abi == "ptr").map (·.2)).reverse

/-- The slots whose reference the block holds, as one flag for each slot. One
pass gives all flags, because the kernel reads an array as a list. -/
def heldSlots (block arity : Nat) (kinds : Array Kind) : Array Bool :=
  (kinds.toList.zipIdx.map fun (k,i) => (block != 0 || arity ≤ i) && k.abi == "ptr").toArray

/-- Pass the arguments of an exit in order. The first occurrence of a held slot
takes the reference of the block, and every other boxed occurrence needs one of
its own. Return the slots to retain and the references that the block still
holds. -/
def passSlots (kinds : Array Kind) : Array Bool → List Nat → List Nat × Array Bool
  | held, [] => ([], held)
  | held, a :: rest =>
    if held[a]? == some true then passSlots kinds (held.setIfInBounds a false) rest
    else
      let (retained, left) := passSlots kinds held rest
      (if kinds[a]?.any (·.abi == "ptr") then a :: retained else retained, left)

/-- The slots that an exit retains and those that it then releases, so that the
references of the block become those of the arguments. -/
def exitSlots (block arity : Nat) (kinds : Array Kind) (args : List Nat) : List Nat × List Nat :=
  let (retained, left) := passSlots kinds (heldSlots block arity kinds) args
  (retained, ((left.toList.zipIdx.filter (·.1)).map (·.2)).reverse)

def rc (name : String) (b i : Nat) : Line := "  call void " :: runtime name ++ "(ptr " :: reg b i ++ [")"]

abbrev Incoming := Array (List (Nat × Array Nat))

def predecessors (f : Func) : Incoming := Id.run do
  let mut result := Array.replicate f.blocks.size []
  for (b,i) in f.blocks.toList.zipIdx do
    for e in b.exit.edges do
      result := result.modify e.dest fun xs => (i,e.args.toArray) :: xs
  return result.map List.reverse

/-- Every label byte is escaped, including quotes, embedded NULs and UTF-8.
Use an iterative encoder for labels that span long source comments. -/
def outputGlobal (item : Nat × Option String) : Line := Id.run do
  let (i, some label) := item | return ["; println ", toString item.1]
  let mut data := ByteArray.empty
  for byte in label.toUTF8 do
    data := ((data.push 92).push (Bytes.hexDigit (byte.toNat / 16))).push (Bytes.hexDigit (byte.toNat % 16))
  return ["@show", toString i, " = private constant [", toString label.utf8ByteSize, " x i8] c\"", String.fromUTF8! data, "\""]

def outputCall (i : Nat) (k : Kind) (label : Option String) : Line :=
  let name : Line := match label with
    | some s => ["ptr @show", toString i, ", i64 ", toString s.utf8ByteSize]
    | none => ["ptr null, i64 0"]
  let arg := if k.abi == "ptr" then "ptr " :: reg i 0 ++ [", i32 0"] else "ptr null, i32 " :: reg i 0
  "  call void @vastitas_print" :: match k with
  | .real f =>
    ["_f", toString f.width, "_v1("] ++ name ++ [", ", realType f, " "] ++ reg i 0 ++ [")"]
  | _ => "_v1(" :: name ++ [", i32 ", toString (kindTag k), ", "] ++ arg ++ [")"]

def storageSymbol (callee : StorageEffects.Callee) : Line := ["@vq_storage_", callee.name]

/-- The native size of the integer in slot `slot` of block `i`. -/
def extentReg (i slot : Nat) : Line := ["%extent", toString i, "_", toString slot]

/-- The native sizes that the storage call of block `i` reads. -/
def extentLines (i : Nat) (call : StorageCall) : List Line :=
  call.reads.eraseDups.map fun slot =>
    "  " :: extentReg i slot ++ " = call i64 " :: runtime "extent" ++ "(ptr " :: reg i slot ++ [")"]

/-- A place of the source in the report of a failed `expect`. -/
def placeText (place : StorageEffects.SourcePlace) : Line :=
  [toString place.line, ":", toString place.column, " in "] ++ separated "::" (place.function.map fun part => [part])

/-- The report of the source of an `expect`: its statement, and then the calls
that lead to it. -/
def reportText (places : List StorageEffects.SourcePlace) : Line :=
  separated ", called at " (places.map placeText)

/-- The constant with the report of block `i`. -/
def reportName (i : Nat) : Line := ["@vq_at", toString i]

/-- The report that the storage call of a block prints when it fails. -/
def reportLine (i : Nat) (call : StorageCall) : Option Line :=
  if call.places.isEmpty then none else
    let text := reportText call.places
    some (reportName i ++ [" = private constant [", toString ((text.map String.utf8ByteSize).sum + 1), " x i8] c\""] ++
      text ++ ["\\00\""])

/-- The call of the storage runtime at the end of block `i`. An `expect` also
takes the report of its source. -/
def storageLine (diagonals : Array (List UInt64)) (i : Nat) (call : StorageCall) : Line :=
  let tables := call.diagonals.flatMap fun (table,uniform) =>
    DiagonalConstant.operands table ((diagonals[table]?.getD []).length) uniform
  let argument : StorageEffects.Argument Nat → Line
    | .constant n => [", i64 ", toString n]
    | .extent slot => ", i64 " :: extentReg i slot
  ["  %status", toString i, " = call i32 "] ++ storageSymbol call.target ++ "(ptr %arena" ::
    call.arguments.flatMap argument ++ tables.flatMap (fun s => [", ", s]) ++
    (if call.target == .exchange then [", ptr %xfer"] else []) ++
    (if call.target != .expect then [] else if call.places.isEmpty then [", ptr null"] else ", ptr " :: reportName i) ++
    [")"]

/-- The number of a refusal at the C boundary. -/
def refusalCode : Refusal → Nat
  | .extent => 0 | .guard => 1

/-- The report of a refusal on the standard error. -/
def refusalLine (refusal : Refusal) : Line :=
  ["  call void @vq_storage_refuse(i32 ", toString (refusalCode refusal), ")"]

def blockLines (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable) (diagonals : Array (List UInt64)) (fn i : Nat)
    (result : Kind) (b : Block) (incoming : List (Nat × Array Nat)) (output : Option (Option String)) : List Line := Id.run do
  let kinds := (b.slotKinds fs).getD #[]
  let phis := if i == 0 then [] else b.params.zipIdx.map fun (k,s) =>
    let legs := incoming.map fun (pred,args) =>
      "[ " :: reg pred (args[s]?.getD 0) ++ ", %" :: edgeLabel pred i ++ [" ]"]
    "  " :: reg i s ++ [" = phi ", k.abi, " "] ++ separated ", " legs
  let writes := match output, b.params with
    | some label, k :: _ => [outputCall i k label]
    | _, _ => []
  let ops := (b.ops.zipIdx b.params.length).flatMap fun (op,dst) => opLines narrow fs tables kinds fn i dst op
  let transfer (args : List Nat) :=
    let (retained, released) := exitSlots i b.params.length kinds args
    retained.map (rc "retain" i) ++ released.map (rc "release" i)
  let gotoEdge (e : Edge) : Line := "label %" :: edgeLabel i e.dest
  let control : List Line := match b.exit with
    | .ret r => transfer [r] ++ ["  ret " :: typedArg kinds i r]
    | .jump e => ["  br " :: gotoEdge e]
    | .branch cond yes no =>
      [["  %cond", toString i, " = icmp ne i32 "] ++ reg i cond ++ [", 0"],
       ["  br i1 %cond", toString i, ", "] ++ gotoEdge yes ++ ", " :: gotoEdge no]
    | .invoke call normal failed =>
      extentLines i call ++ [storageLine diagonals i call, ["  %done", toString i, " = icmp eq i32 %status", toString i, ", 0"],
       ["  br i1 %done", toString i, ", "] ++ gotoEdge normal ++ ", " :: gotoEdge failed]
    | .fail refusal => refusal.toList.map refusalLine ++
      [["  ret ", if result.abi == "ptr" then "ptr null" else "i32 1"]]
  let edges := b.exit.edges.flatMap fun e =>
    [edgeLabel i e.dest ++ [":"]] ++ transfer e.args ++ [["  br label %b", toString e.dest]]
  return ["; block (" :: names b.params ++ [")"], ["b", toString i, ":"]] ++ phis ++ writes ++ ops ++ control ++ edges

def functionLines (narrow : Bool) (fs : Array Signature) (tables : Array FiniteTable) (diagonals : Array (List UInt64))
    (fn : Nat) (f : Func)
    (sites : Array (Nat × Option String)) : List Line := Id.run do
  -- Use the dense block indices so lookup reduces in the proof of the printed bytes.
  let mut outputs : Array (Option (Option String)) :=
    if sites.isEmpty then #[] else Array.replicate f.blocks.size none
  for (i,label) in sites do
    outputs := outputs.modify i fun _ => some label
  let globals := f.blocks.toList.zipIdx.flatMap fun (b,i) =>
    (b.ops.zipIdx b.params.length).filterMap fun (op,dst) => do
      if let .string value := op then return textGlobal fn i dst value
      let .exact step := op | none
      let value ← step.literal
      return constantName fn i dst ++ [" = private constant [", toString (value.length + 1), " x i8] c\"", value, "\\00\""]
  let reports := f.blocks.toList.zipIdx.filterMap fun (b,i) => b.exit.call?.bind (reportLine i)
  let incoming := predecessors f
  let body := f.blocks.toList.zipIdx.flatMap fun (b,i) => blockLines narrow fs tables diagonals fn i f.result b
    (incoming[i]?.getD []) (outputs[i]?.join)
  let arena : List Line :=
    if f.exchanges then [["ptr %arena"], ["ptr %xfer"]] else if f.effects then [["ptr %arena"]] else []
  let params := arena ++ (f.params.getD []).zipIdx.map fun (k,j) => k.abi :: " " :: reg 0 j
  let (note, linkage) : List Line × String := match f.exported with
    | some name => ([["; public ", name]], "define ")
    | none => ([], "define internal ")
  return [["; flow -> ", f.result.name]] ++ note ++ globals ++ reports ++
    [[linkage, f.result.abi, " "] ++ fnName fn ++ "(" :: separated ", " params ++ [") {"]] ++
    body ++ [["}"]]

/-- The lines of consecutive functions from the index `start`, given the
signatures of all functions and all tables. -/
def functionsLines (narrow : Bool) (signatures : Array Signature) (tables : Array FiniteTable) (diagonals : Array (List UInt64))
    (entry : Option Nat) (sites : Array (Nat × Option String)) : List Func → Nat → List Line
  | [], _ => []
  | f :: rest, start =>
    functionLines narrow signatures tables diagonals start f (if entry == some start then sites else #[]) ++
      functionsLines narrow signatures tables diagonals entry sites rest (start + 1)

theorem functionsLines_append (narrow : Bool) (signatures : Array Signature) (tables : Array FiniteTable)
    (diagonals : Array (List UInt64)) (entry : Option Nat)
    (sites : Array (Nat × Option String)) (ys : List Func) : ∀ (xs : List Func) (start : Nat),
      functionsLines narrow signatures tables diagonals entry sites (xs ++ ys) start =
        functionsLines narrow signatures tables diagonals entry sites xs start ++
          functionsLines narrow signatures tables diagonals entry sites ys (start + xs.length)
  | [], _ => rfl
  | x :: xs, start => by
    simp only [List.cons_append, functionsLines, functionsLines_append narrow signatures tables diagonals entry sites ys xs,
      List.append_assoc, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- A runtime declaration depends on its operation and scalar sort. Literal
payloads and SSA operands only occur at the call site. -/
def sameDeclaration : Step → Step → Bool
  | .nat _, .nat _ | .int _, .int _ => true
  | .apply op _, .apply op' _ => decide (op = op')
  | .compare k op .., .compare k' op' .. => decide (k = k' ∧ op = op')
  | _, _ => false

def declaration (step : Step) : Line :=
  ["declare ", step.abi, " "] ++ stepSymbol step ++
    "(" :: separated ", " (List.replicate step.argCount ["ptr"]) ++ [")"]

def primitiveLines (c : Code) : List Line :=
  let results := c.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.filterMap fun op => match op with | .primitive _ _ result _ => some result | _ => none
  c.primitives.toList.zipIdx.map (fun (call,i) =>
    let text := call.encode
    ["@p", toString i, " = private constant [", toString (text.length + 1), " x i8] c\"", text, "\\00\""]) ++
  results.eraseDups.map fun result => ["declare ", result.abi, " "] ++ primitiveSymbol result ++ ["(ptr, i32, ...)"]

/-- The size of each axis of a table, and its cells in row-major order. The last
cell is the result of every read outside the domain. On a target with a narrow
index the table is a function of the row. -/
def tableLines (narrow : Bool) (id : Nat) (t : FiniteTable) : List Line :=
  let sizes : Line := "; table" :: t.dims.flatMap fun n => [" ", toString n]
  if narrow then
    let cases := TableLoad.cases t.rows
    [sizes, "define internal i32 " :: tableName id ++ ["(i32 %row) {"], ["  switch i32 %row, label %miss ["]] ++
      cases.map (fun (row, _) => ["    i32 ", toString row, ", label %r", toString row]) ++ [["  ]"]] ++
      cases.flatMap (fun (row, ordinal) => [["r", toString row, ":"], ["  ret i32 ", toString ordinal]]) ++
      [["miss:"], ["  ret i32 ", toString TableLoad.missing], ["}"]]
  else
  let cells := TableLoad.cells t.rows
  [sizes,
   tableName id ++ [" = private unnamed_addr constant [", toString cells.length, " x i32] ["] ++
     separated ", " (cells.map fun n => ["i32 ", toString n]) ++ ["]"]]

/-- The lines of consecutive tables from the index `start`. -/
def tablesLines (narrow : Bool) : List FiniteTable → Nat → List Line
  | [], _ => []
  | t :: rest, start => tableLines narrow start t ++ tablesLines narrow rest (start + 1)

theorem tablesLines_append (narrow : Bool) (ys : List FiniteTable) : ∀ (xs : List FiniteTable) (start : Nat),
    tablesLines narrow (xs ++ ys) start = tablesLines narrow xs start ++ tablesLines narrow ys (start + xs.length)
  | [], _ => rfl
  | x :: xs, start => by
    simp only [List.cons_append, tablesLines, tablesLines_append narrow ys xs, List.append_assoc, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

/-- A module links the Lean runtime when a slot holds a value of it. -/
def Code.boxed (c : Code) : Bool :=
  let signatures := c.signatures
  !c.primitives.isEmpty || c.functions.toList.any fun f => f.result.abi == "ptr" || f.blocks.toList.any fun b =>
    b.params.any (·.abi == "ptr") || b.ops.any fun op => (op.result signatures).any (·.abi == "ptr")

/-- A module that calls primitives also initializes their linked runtime. -/
def initializer (c : Code) : String :=
  if c.primitives.isEmpty then "@vastitas_initialize_v1()" else "@vastitas_initialize_primitives_v1()"

/-- The entry returns the process status itself. -/
def Code.printsStatus (c : Code) (entry : Nat) : Bool := (c.functions[entry]?).any (·.result == .status)

/-- The storage calls of a module. Only its entry has any. -/
def Code.storageCalls (c : Code) : List StorageCall := c.functions.toList.flatMap Func.storageCalls

def storagePrototype (callee : StorageEffects.Callee) : Line :=
  "declare i32 " :: storageSymbol callee ++ "(ptr" :: List.replicate callee.arity ", i64" ++
    List.replicate callee.diagonalCount ", ptr, i64, i64" ++ (if callee == .expect || callee == .exchange then [", ptr"] else []) ++ [")"]

/-- A function of the module takes the arena. -/
def Code.effects (c : Code) : Bool := c.functions.toList.any Func.effects

/-- A function of the module can refuse an extent or a guard. -/
def Code.refuses (c : Code) : Bool :=
  c.functions.toList.any fun f => f.blocks.toList.any fun b => b.exit matches .fail (some _)

/-- The coefficient tables, and the declarations of the storage runtime. -/
def Code.storageLines (c : Code) : List Line :=
  let calls := c.storageCalls
  if !c.effects then [] else
    c.diagonals.toList.zipIdx.map (fun (words,i) => [DiagonalConstant.line i words]) ++
      [["declare ptr @vq_storage_new(i64)"], ["declare void @vstorage_delete(ptr)"]] ++
      (if calls.any (!·.reads.isEmpty) then ["declare i64 " :: runtime "extent" ++ ["(ptr)"]] else []) ++
      (if c.refuses then [["declare void @vq_storage_refuse(i32)"]] else []) ++
      (StorageEffects.Callee.all.filter fun callee => calls.any (·.target == callee)).map storagePrototype

/-- Each stream method observes the first parameter of its continuation. -/
def Code.outputsReal (c : Code) (format : BinaryFloat.Format) : Bool := Id.run do
  let some entry := c.entry.bind (c.functions[·]?) | return false
  return c.outputs.toList.any fun (i,_) => (entry.blocks[i]?).any fun b => b.params.head? == some (.real format)

/-- Named aggregates keep an operand type a single token, even in a
comma-separated call. A call result also appears in its callee signature. -/
def Code.usesComplex (c : Code) : Bool :=
  c.functions.toList.any fun f => (f.result matches .complex _) || f.blocks.toList.any fun b =>
    b.params.any (· matches .complex _) || b.ops.any (· matches .realOp _ .complex _ | .transfer .complexF32 .. | .transfer .complexF64 ..)

def complexLines : List Line :=
  [["%z32 = type { float, float }"], ["%z64 = type { double, double }"]]

def Code.converts (c : Code) : Bool :=
  c.functions.toList.any fun f => f.blocks.toList.any fun b =>
    b.ops.any (· matches .realOp _ (.scalar .ofInt) _ | .realOp _ (.scalar .floor) _)

def conversionLines : List Line :=
  [["declare float @vastitas_f32_of_int_v1(ptr)"], ["declare double @vastitas_f64_of_int_v1(ptr)"],
   ["declare ptr @vastitas_floor_f32_v1(float)"], ["declare ptr @vastitas_floor_f64_v1(double)"]]

def Code.usesOptions (c : Code) : Bool :=
  c.functions.toList.any fun f => f.blocks.toList.any fun b => b.ops.any (· matches .option ..)

def optionLines : List Line :=
  [["declare ptr @vastitas_option_none_v1(i32)"], ["declare ptr @vastitas_option_some_v1(ptr)"],
   ["declare i32 @vastitas_option_is_some_v1(ptr)"], ["declare ptr @vastitas_option_get_v1(ptr, i32)"]]

def Code.usesVecs (c : Code) : Bool :=
  c.functions.toList.any fun f => f.blocks.toList.any fun b => b.ops.any (· matches .vec ..)

def vecLines : List Line :=
  [["declare ptr @vastitas_vec_new_v1(i32)"], ["declare ptr @vastitas_vec_push_v1(ptr, ptr)"],
   ["declare ptr @vastitas_vec_len_v1(ptr)"], ["declare ptr @vastitas_vec_get_v1(ptr, ptr)"]]

def Code.usesResults (c : Code) : Bool :=
  c.functions.toList.any fun f => f.blocks.toList.any fun b => b.ops.any (· matches .outcome ..)

def resultLines : List Line :=
  [["declare ptr @vastitas_result_ok_v1(ptr)"], ["declare ptr @vastitas_result_err_v1(ptr)"],
   ["declare i32 @vastitas_result_is_ok_v1(ptr)"], ["declare ptr @vastitas_result_get_ok_v1(ptr, i32)"],
   ["declare ptr @vastitas_result_get_err_v1(ptr, i32)"]]

def Code.usesTexts (c : Code) : Bool :=
  c.functions.toList.any fun f => f.blocks.toList.any fun b => b.ops.any (· matches .string _ | .text ..)

def textLines : List Line :=
  [["declare ptr @vastitas_text_v1(ptr, i64, i64)"], ["declare ptr @vastitas_text_bytes_v1(ptr)"],
   ["declare ptr @vastitas_text_scalars_v1(ptr)"], ["declare i32 @vastitas_text_boundary_v1(ptr, ptr)"],
   ["declare i32 @vastitas_text_eq_v1(ptr, ptr)"], ["declare i32 @vastitas_text_ne_v1(ptr, ptr)"]]

/-- The lines before the tables and the functions. -/
def Code.preludeLines (c : Code) : List Line :=
  let ops := c.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.filterMap fun op => match op with | .exact s => some s | _ => none
  let outputs : List Line := if c.outputs.isEmpty then [] else
    ["declare void @vastitas_print_v1(ptr, i64, i32, ptr, i32)"] ::
    ["declare i32 @vastitas_output_finish_v1(i32)"] :: c.outputs.toList.map outputGlobal
  -- The caller of a library initializes the runtime before its first call.
  let start : List Line := if c.entry.isSome && (c.boxed || !c.outputs.isEmpty) then [["declare void ", initializer c]] else []
  let status : List Line := if c.entry.all c.printsStatus then [] else [["declare i32 @vastitas_exit_status_v1(ptr)"]]
  let counts : List Line := if c.boxed then
    [["declare void @vastitas_retain_v1(ptr)"], ["declare void @vastitas_release_v1(ptr)"]] else []
  let single := if c.outputsReal .binary32 then [["declare void @vastitas_print_f32_v1(ptr, i64, float)"]] else []
  let double := if c.outputsReal .binary64 then [["declare void @vastitas_print_f64_v1(ptr, i64, double)"]] else []
  let conversions := (if c.converts then conversionLines else []) ++ (if c.usesOptions then optionLines else []) ++
    (if c.usesVecs then vecLines else []) ++ (if c.usesResults then resultLines else []) ++
    (if c.usesTexts then textLines else [])
  outputs ++ start ++ status ++ counts ++ single ++ double ++ conversions ++
    (ops.eraseDupsBy sameDeclaration).map declaration ++ (if c.usesComplex then complexLines else []) ++
    primitiveLines c ++
    c.storageLines

/-- The process entry of a program. An entry with storage calls runs in one
arena. Every path that acquired the arena releases it once. A failed call, a
refusal and an arena that is not available end the process with status 1. -/
def Code.mainLines (c : Code) : List Line := (c.entry.map fun entry =>
  let start : List Line := if c.boxed || !c.outputs.isEmpty then [["  call void ", initializer c]] else []
  let effects := (c.functions[entry]?).any Func.effects
  let exchanges := (c.functions[entry]?).any Func.exchanges
  let status := c.printsStatus entry
  let call (arguments : String) : Line :=
    (if status then "  %status = call i32 " else "  %result = call ptr ") :: fnName entry ++ [arguments]
  -- A finite-only entry may already produce a machine status. Both it
  -- and a boxed Int must discharge the same pending stream operations.
  let code : List Line := if status then [] else
    [["  %status = call i32 @vastitas_exit_status_v1(ptr %result)"]]
  let exit : List Line := code ++ (if c.outputs.isEmpty then [["  ret i32 %status"]] else
    [["  %final = call i32 @vastitas_output_finish_v1(i32 %status)"], ["  ret i32 %final"]])
  let body : List Line := if effects then
    [["  %arena = call ptr @vq_storage_new(i64 ", toString Storage.byteLimit, ")"],
     ["  %created = icmp ne ptr %arena, null"], ["  br i1 %created, label %run, label %failed"], ["run:"]] ++
      (if exchanges then [["  %xfer = alloca [16 x i8], align 16"], call "(ptr %arena, ptr %xfer)"]
       else [call "(ptr %arena)"]) ++ [["  call void @vstorage_delete(ptr %arena)"]] ++
      (if status then [] else
        [["  %done = icmp ne ptr %result, null"], ["  br i1 %done, label %exit, label %failed"], ["exit:"]]) ++
      exit ++ [["failed:"], ["  ret i32 1"]]
    else call "()" :: exit
  [["define i32 @main() {"], ["entry:"]] ++ start ++ body ++ [["}"]]).getD []

/-- The module reads tables on a target with a narrow index. -/
def Code.narrow (c : Code) : Bool := !c.tables.isEmpty && !wideIndex c.header

def Code.bodyLines (c : Code) : List Line :=
  c.preludeLines ++ tablesLines c.narrow c.tables.toList 0 ++
    functionsLines c.narrow c.signatures c.tables c.diagonals c.entry c.outputs c.functions.toList 0 ++ c.mainLines

/-- The bytes of a module with the given header and lines. -/
def assemble (header : List UInt8) (lines : List Line) : List UInt8 :=
  header ++ ("\n" ++ String.intercalate "\n" (lines.map Line.text) ++ "\n").toUTF8.data.toList

def Code.print (c : Code) : List UInt8 := assemble c.header.print c.bodyLines

end VastitasKernel.LLVM.ExactFlow
