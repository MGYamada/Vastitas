import VastitasKernel.LLVM.ExactFlowPrint

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFlow
open ExactLibrary MidIR

abbrev PhiInputs := Std.HashMap (Nat × Nat) (Array Nat)
abbrev Constants := Std.HashMap Nat (Std.HashMap Nat String)
abbrev Reports := Std.HashMap Nat (List StorageEffects.SourcePlace)

def readSlot (i : Nat) (s : String) := indexOf s (s!"%b{i}v")

def registerTypes := ["ptr", "i32", "float", "double", "%z32", "%z64"]

def readArg (i : Nat) (s : String) : Option Nat := do
  let [ty,arg] := s.splitOn " " | none
  guard (registerTypes.contains ty)
  readSlot i arg

def readPhi (i : Nat) (inputs : PhiInputs) (rhs : String) : Option PhiInputs := do
  let ty ← registerTypes.find? fun ty => rhs.startsWith (ty ++ " [ ")
  let fields ← strip rhs (ty ++ " [ ") " ]"
  let mut inputs := inputs
  for part in fields.splitOn " ], [ " do
    let [value,label] := part.splitOn ", %e" | none
    let [origin,target] := label.splitOn "_" | none
    let pred ← indexOf origin ""
    guard ((← indexOf target "") == i)
    let arg ← readSlot pred value
    inputs := inputs.insert (pred,i) ((inputs.getD (pred,i) #[]).push arg)
  return inputs

/-- Read the kind tag and the slot of each operand of a primitive call. -/
def readOperands (i : Nat) : List String → Option (List (Kind × Nat))
  | [] => some []
  | tag :: value :: rest => do
    let tag ← indexOf tag "i32 "
    let kind ← [Kind.nat, .int, .indexed].find? (kindTag · == tag)
    return (kind, ← readArg i value) :: (← readOperands i rest)
  | _ => none

def readPrimitive (i : Nat) (call : String) : Option Op := do
  let [name,args] := call.splitOn "_v1(ptr @p" | none
  let (result,_) ← primitiveResults.find? (·.2 == name)
  let index :: _ :: operands := (← strip args "" ")").splitOn ", " | none
  let operands ← readOperands i operands
  return .primitive (← indexOf index "") (operands.map (·.1)) result (operands.map (·.2))

def readFormat : String → Option BinaryFloat.Format
  | "float" => some .binary32 | "double" => some .binary64 | _ => none

/-- An operation with its type and two operands, without any flag between them. -/
def readReals (i : Nat) (s : String) : Option (String × BinaryFloat.Format × Nat × Nat) := do
  let [name,ty,a,b] := (s.replace ", " " ").splitOn " " | none
  return (name, ← readFormat ty, ← readSlot i a, ← readSlot i b)

def readReal (i : Nat) (rhs : String) : Option Op := do
  if rhs.startsWith "bitcast " then
    let [_,_,bits,_,ty] := rhs.splitOn " " | none
    guard (bits.length ≤ 20)
    return .real (← readFormat ty) (← bits.toNat?)
  if let [head,a] := rhs.splitOn " -0.0, " then
    return .realOp (← readFormat (← strip head "fsub " "")) .neg [← readSlot i a]
  let (name,f,a,b) ← readReals i rhs
  let op ← [Arithmetic.add,.sub,.mul].find? ("f" ++ ·.name == name)
  return .realOp f (.binary op) [a,b]

/-- The string whose bytes stand after `x`, each as a backslash and two
hexadecimal digits. -/
def readText (escaped : String) : Option String := do
  let data := (← strip escaped "x" "").toUTF8
  guard (data.size % 3 == 0)
  let mut bytes := ByteArray.empty
  for i in [:data.size / 3] do
    guard (data[3*i]? == some 92)
    bytes := bytes.push (← Bytes.parseByte (← data[3*i+1]?) (← data[3*i+2]?))
  String.fromUTF8? bytes

/-- Every step on a string, in the order of their names. -/
def textSteps : List TextStep := [.bytes, .scalars, .boundary, .equal, .differ]

def readAnnotation (tag : String) : Option Op := do
  match tag.splitOn " " with
  | [name, slots] =>
    if name == "status" then return .status (← slots.toInt?)
    match Registry.realOps.find? fun (f,op) => "scalar." ++ op.name f == name with
    | some (f, op) => return .realOp f op (← (slots.splitOn ",").mapM (indexOf · ""))
    | none =>
      -- A step on a vector names the step, which names the type of the items.
      if let some (element, step) := Registry.vecOps.find? fun (e, op) => "step." ++ op.name e == name then
        return .vec element step (← (slots.splitOn ",").mapM (indexOf · ""))
      -- A step on an option names the step and the kind of the payload. A
      -- step on a result names the step and the kinds of its two parts.
      match name.splitOn ":" with
      | [step, kind] =>
        return .option (← readKind kind) (← Registry.optionOps.find? ("step." ++ ·.name == step)) (← indexOf slots "")
      | [step, value, error] =>
        return .outcome (← readKind value) (← readKind error)
          (← Registry.resultOps.find? ("step." ++ ·.name == step)) (← indexOf slots "")
      | _ =>
        -- A string literal and a step on a string have a name without a colon.
        if name == "text" then return .string (← readText slots)
        return .text (← textSteps.find? fun step => "step." ++ step.name == name)
          (← (slots.splitOn ",").mapM (indexOf · ""))
  | ["transfer.read", kind, slot] =>
    return .transfer (← cellNames.lookup kind) (← indexOf slot "") none
  | ["transfer.write", kind, slot, src] =>
    return .transfer (← cellNames.lookup kind) (← indexOf slot "") (some (← indexOf src ""))
  | _ => none

def readOp (consts : Std.HashMap Nat String) (fn i dst : Nat) (line rhs : String) : Option Op := do
  if rhs == "add i32 0, 0" then return .unit
  if let [_,tag] := rhs.splitOn " ; " then return ← readAnnotation tag
  if rhs.startsWith "sub i32 " then return .finite (← indexOf (← strip rhs "sub i32 " ", 0") "")
  if rhs.startsWith "bitcast ptr " then return .view (← readSlot i (← strip rhs "bitcast ptr " " to ptr"))
  if rhs.startsWith "or i32 0, " then
    match ← strip rhs "or i32 0, " "" with
    | "0" => return .boolean false | "1" => return .boolean true | _ => none
  if rhs.startsWith "xor i32 " then
    return .boolNot (← readSlot i (← strip rhs "xor i32 " ", 1"))
  if rhs.startsWith "and i32 " || rhs.startsWith "or i32 " then
    let [a,b] := (← strip rhs (if rhs.startsWith "and " then "and i32 " else "or i32 ") "").splitOn ", " | none
    let a ← readSlot i a
    let b ← readSlot i b
    return if rhs.startsWith "and " then .boolAnd a b else .boolOr a b
  if let [_,call] := rhs.splitOn " (ptr, i32, ...) @vastitas_primitive_" then
    return ← readPrimitive i call
  if let [ty,tail] := rhs.splitOn " @vq_f" then
    guard (registerTypes.any ("call " ++ · == ty))
    let [id,args] := tail.splitOn "(" | none
    return .invoke (← indexOf id "") (← (fields (← strip args "" ")")).mapM (readArg i))
  if ["bitcast ", "fadd ", "fsub ", "fmul "].any (rhs.startsWith ·) then
    return ← readReal i rhs
  return .exact (← readCall consts dst (line.replace (s!"%b{i}v") "%v") (constantScope fn i).text)

/-- A line or a column has at most ten digits, like every number below 2^32. -/
def readPosition (s : String) : Option Nat := do
  guard (s.length ≤ 10)
  s.toNat?

/-- Read the report of an `expect`. -/
def readReport (line : String) : Option (List StorageEffects.SourcePlace) := do
  let [_,quoted] := line.splitOn " x i8] c\"" | none
  ((← strip quoted "" "\\00\"").splitOn ", called at ").mapM fun place => do
    let [position,name] := place.splitOn " in " | none
    let [line,column] := position.splitOn ":" | none
    return ⟨← readPosition line, ← readPosition column, name.splitOn "::"⟩

/-- Read the call of the storage runtime of block `i`. -/
def readStorageCall (i : Nat) (reports : Reports) (line : String) : Option StorageCall := do
  let [_,call] := line.splitOn " = call i32 @vq_storage_" | none
  let [name,args] := call.splitOn "(ptr %arena" | none
  let callee ← StorageEffects.Callee.all.find? (·.name == name)
  let "" :: tokens := (← strip args "" ")").splitOn ", " | none
  let reported := callee == .expect
  let extra := reported || callee == .exchange
  guard (tokens.length == callee.arity + 3 * callee.diagonalCount + extra.toNat)
  if callee == .exchange then guard (tokens.getLast? == some "ptr %xfer")
  let arguments ← (tokens.take callee.arity).mapM fun arg => do
    let word ← strip arg "i64 " ""
    if word.startsWith "%extent" then return .extent (← indexOf word s!"%extent{i}_")
    guard (word.utf8ByteSize ≤ 20)
    return .constant (← word.toNat?)
  let mut rest := tokens.drop callee.arity
  let mut diagonals := []
  for _ in [:callee.diagonalCount] do
    let pointer :: _ :: uniform :: tail := rest | none
    diagonals := (← DiagonalConstant.readOperand pointer uniform) :: diagonals
    rest := tail
  return ⟨callee, arguments, diagonals.reverse, if reported then reports.getD i [] else []⟩

def readBlock (c : Constants) (reports : Reports) (fn i : Nat) (s : String) (inputs : PhiInputs) :
    Option (Block × PhiInputs) := do
  let signature :: label :: lines := s.splitOn "\n" | none
  let params ← (fields (← strip signature "" ")")).mapM readKind
  guard (label == s!"b{i}:")
  let mut ops := #[]
  let mut comparison : Option Op := none
  let mut quotient : Option Op := none
  -- The arguments of a table read come in the order of their bounds.
  let mut read : Array Nat := #[]
  let mut table : Option Nat := none
  let mut cond := none
  let mut call : Option StorageCall := none
  let mut refusal : Option Refusal := none
  let mut inputs := inputs
  let dest := fun str => indexOf str (s!"label %e{i}_")
  for line in lines do
    if let some op := comparison then
      let dst := params.length + ops.size
      guard (line == s!"  {(reg i dst).text} = zext i1 {(cmpReg i dst).text} to i32")
      ops := ops.push op
      comparison := none
    else if line.startsWith "  %cmp" then
      let dst := params.length + ops.size
      guard (dst < 4096)
      if let some expr := strip line (s!"  {(cmpReg i dst).text} = fcmp ") "" then
        let (predicate,f,a,b) ← readReals i expr
        let kind ← Registry.comparisons.find? (realPredicate · == predicate)
        comparison := some (.realCompare f kind a b)
        continue
      let expr ← strip line (s!"  {(cmpReg i dst).text} = icmp ") ""
      let (expr,ordinals) := if expr.endsWith " ; finite" then ((expr.dropEnd 9).toString,true) else (expr,false)
      let [predicate,args] := expr.splitOn " i32 " | none
      let [left,right] := args.splitOn ", " | none
      let a ← readSlot i left
      let b ← readSlot i right
      match predicate with
      | "eq" => comparison := some (if ordinals then .finiteEq a b else .boolEq a b)
      | "ne" => comparison := some (if ordinals then .finiteNe a b else .boolNe a b)
      | _ => return ← none
    else if line.startsWith "  %ok" then
      let [_,bound] := line.splitOn " = icmp ult i32 " | none
      let [arg,_] := bound.splitOn ", " | none
      read := read.push (← readSlot i arg)
    else if line.startsWith "  %cell" then
      let [_,cell] := line.splitOn " = getelementptr i32, ptr @vq_t" | none
      let [id,_] := cell.splitOn ", i32 " | none
      table := some (← indexOf id "")
    else if ["  %in", "  %base", "  %row"].any (line.startsWith ·) then
      -- Canonical reprinting checks table reads and %insert / %int… scalar temporaries.
      continue
    else if line.startsWith "  %zero" || line.startsWith "  %product" then
      -- The canonical text of the division decides these two lines.
      continue
    else if line.startsWith "  %quotient" then
      let [_,rhs] := line.splitOn " = " | none
      let ("fdiv",f,a,b) ← readReals i rhs | none
      quotient := some (.realOp f (.binary .div) [a,b])
    else if line.startsWith (s!"  %b{i}v") then
      let [lhs,rhs] := line.splitOn " = " | none
      let slot ← readSlot i (← strip lhs "  " "")
      if rhs.startsWith "phi " then
        guard (i != 0 && slot < params.length)
        inputs ← readPhi i inputs (← strip rhs "phi " "")
      else
        guard (slot == params.length + ops.size && slot < 4096)
        if rhs.startsWith "select " then
          ops := ops.push (← quotient)
          quotient := none
        else if rhs.startsWith "load i32" then
          ops := ops.push (.lookup (← table) read.toList)
          table := none
          read := #[]
        else if rhs.startsWith "call i32 @vq_t" then
          let id :: _ := (← strip rhs "call i32 @vq_t" "").splitOn "(" | none
          ops := ops.push (.lookup (← indexOf id "") read.toList)
          read := #[]
        else ops := ops.push (← readOp (c.getD i {}) fn i slot line rhs)
    else if line.startsWith "  %cond" then
      cond := some (← readSlot i (← strip line (s!"  %cond{i} = icmp ne i32 ") ", 0"))
    else if line.startsWith "  %status" then
      call := some (← readStorageCall i reports line)
    else if line.startsWith "  %done" || line.startsWith "  %extent" then
      -- The canonical text of the call decides these lines.
      continue
    else if line.startsWith "  call void @vq_storage_refuse(" then
      refusal := some (← [Refusal.extent, .guard].find? fun r => (refusalLine r).text == line)
    else if line.startsWith "  br i1 %done" then
      let [yes,no] := (← strip line (s!"  br i1 %done{i}, ") "").splitOn ", " | none
      return (⟨params,ops.toList,.invoke (← call) ⟨← dest yes,[]⟩ ⟨← dest no,[]⟩⟩, inputs)
    else if line == "  ret ptr null" || line == "  ret i32 1" then
      return (⟨params,ops.toList,.fail refusal⟩, inputs)
    else if line.startsWith "  br label " then
      return (⟨params,ops.toList,.jump ⟨← dest (← strip line "  br " ""),[]⟩⟩, inputs)
    else if line.startsWith "  br i1 " then
      let [yes,no] := (← strip line (s!"  br i1 %cond{i}, ") "").splitOn ", " | none
      return (⟨params,ops.toList,.branch (← cond) ⟨← dest yes,[]⟩ ⟨← dest no,[]⟩⟩, inputs)
    else if line.startsWith "  ret " then
      return (⟨params,ops.toList,.ret (← readArg i (← strip line "  ret " ""))⟩, inputs)
  none

/-- Read one function from its kind to its last line. -/
def readFunction (s : String) (fn : Nat) : Option Func := do
  let heading :: sections := s.splitOn "; block (" | none
  guard (0 < sections.length && sections.length ≤ maxBlocks)
  let ret :: lines := heading.splitOn "\n" | none
  let result ← readKind ret
  let exported := (lines.head?.filter (·.startsWith "; public ")).map fun line => (line.drop 9).toString
  let mut constants : Constants := {}
  let mut reports : Reports := {}
  for line in lines do
    if line.startsWith "@vq_at" then
      let name :: _ := line.splitOn " = " | none
      reports := reports.insert (← indexOf name "@vq_at") (← readReport line)
    if line.startsWith "@c" then
      let block :: _ := (← strip line (s!"@c{fn}_") "").splitOn "_" | none
      let i ← indexOf block ""
      let (slot,value) ← readGlobal line (constantScope fn i).text
      constants := constants.insert i ((constants.getD i {}).insert slot value)
  let mut blocks := #[]
  let mut wires := {}
  for part in sections do
    let (b,more) ← readBlock constants reports fn blocks.size part wires
    blocks := blocks.push b
    wires := more
  let connected := blocks.mapIdx fun i b =>
    let attach (e : Edge) := { e with args := (wires.getD (i,e.dest) #[]).toList }
    { b with exit := match b.exit with
      | .ret r => .ret r | .jump e => .jump (attach e) | .branch r y n => .branch r (attach y) (attach n)
      | .invoke call y n => .invoke call (attach y) (attach n) | .fail refusal => .fail refusal }
  return ⟨result,connected,exported⟩

/-- Read the output descriptors in order. The final canonical byte check
also verifies each use, including placement, ABI, length and stream. -/
def readOutputs (prelude : String) : Option (Array (Nat × Option String)) := do
  let mut outputs := #[]
  for line in prelude.splitOn "\n" do
    if line.startsWith "; println " then
      outputs := outputs.push (← indexOf line "; println ", none)
    else if line.startsWith "@show" then
      let [name, rhs] := line.splitOn " = private constant [" | none
      let [_, quoted] := rhs.splitOn " x i8] c\"" | none
      let data := (← strip quoted "" "\"").toUTF8
      guard (data.size % 3 == 0)
      let mut bytes := ByteArray.empty
      for i in [:data.size / 3] do
        guard (data[3*i]? == some 92)
        bytes := bytes.push (← Bytes.parseByte (← data[3*i+1]?) (← data[3*i+2]?))
      outputs := outputs.push (← indexOf name "@show", some (← String.fromUTF8? bytes))
    guard (outputs.size ≤ 4096)
  return outputs

/-- Read the table of the runtime calls in its order. -/
def readPrimitives (prelude : String) : Option (Array Indexed.Core.Semantics.PrimitiveCall) := do
  let mut calls := #[]
  for line in prelude.splitOn "\n" do
    if line.startsWith "@p" then
      let [_,quoted] := line.splitOn " x i8] c\"" | none
      guard (calls.size < 4096)
      calls := calls.push (← Indexed.Core.Semantics.PrimitiveCall.decode (← strip quoted "" "\\00\""))
  return calls

/-- Read the sizes and the rows of the finite tables. The canonical text decides
the last cell of each array, and the cases and the last block of each function. -/
def readTables (prelude : String) : Option (Array FiniteTable) := do
  let mut tables := #[]
  let mut dims : Option (List Nat) := none
  let mut returned : Option (Array Nat) := none
  for line in prelude.splitOn "\n" do
    if line.startsWith "; table" then
      dims := some (← ((← strip line "; table" "").splitOn " ").tail.mapM (indexOf · ""))
    else if line.startsWith "@vq_t" then
      let [_,cells] := line.splitOn " x i32] [" | none
      guard (tables.size < 4096)
      let rows := ((← strip cells "" "]").splitOn ", ").dropLast
      tables := tables.push ⟨← dims, ← rows.mapM (indexOf · "i32 ")⟩
      dims := none
    else if line.startsWith "define internal i32 @vq_t" then
      guard (tables.size < 4096)
      returned := some #[]
    else if let some rows := returned then
      if line == "miss:" then
        tables := tables.push ⟨← dims, rows.toList⟩
        dims := none
        returned := none
      else if line.startsWith "  ret i32 " then
        returned := some (rows.push (← indexOf line "  ret i32 "))
  return tables

/-- Read the coefficient tables of the storage calls. -/
def readDiagonals (prelude : String) : Option (Array (List UInt64)) := do
  let mut tables := #[]
  for line in prelude.splitOn "\n" do
    if line.startsWith "@vq_diag" then
      tables := tables.push (← DiagonalConstant.readLine tables.size line)
  return tables

/-- The texts between the occurrences of `mark`, from left to right. `skip`
counts the octets of the current occurrence that are still ahead. -/
def cut (mark : List UInt8) : List UInt8 → (skip : Nat := 0) → (piece : List UInt8 := []) →
    (pieces : List (List UInt8) := []) → List (List UInt8)
  | [], _, piece, pieces => (piece.reverse :: pieces).reverse
  | _ :: rest, skip + 1, piece, pieces => cut mark rest skip piece pieces
  | b :: rest, 0, piece, pieces =>
    if mark.isPrefixOf (b :: rest) then cut mark rest (mark.length - 1) [] (piece.reverse :: pieces)
    else cut mark rest 0 (b :: piece) pieces

/-- Read a module without checking that its text is canonical. -/
def readModule (bytes : List UInt8) : Option Code := do
  guard (bytes.length ≤ ExactLibrary.maxBytes)
  let (header,rest) ← TargetHeader.readPrefix (bytes.take TargetHeader.maxBytes)
  let body :: main := cut "define i32 @main() {".toUTF8.data.toList (rest ++ bytes.drop TargetHeader.maxBytes) | none
  let prelude :: sections := cut "; flow -> ".toUTF8.data.toList body | none
  guard (sections.length ≤ 4096)
  let text (part : List UInt8) := String.fromUTF8? ⟨part.toArray⟩
  let prelude ← text prelude
  let funcs ← sections.zipIdx.mapM fun (s,i) => do readFunction (← text s) i
  let entry ← match main with
    | [] => some none
    | [main] => do
      let [_,tail] := (← text main).splitOn " @vq_f" | none
      let entry :: _ := tail.splitOn "(" | none
      some (some (← indexOf entry ""))
    | _ => none
  return ⟨header,funcs.toArray,entry,← readOutputs prelude,← readPrimitives prelude,← readTables prelude,
    ← readDiagonals prelude⟩

def parse (bytes : List UInt8) : Option Code :=
  match readModule bytes with
  | some c => if c.valid = true ∧ bytes = c.print then some c else none
  | none => none

theorem parse_sound {bytes : List UInt8} {c : Code} (h : parse bytes = some c) :
    c.valid = true ∧ bytes = c.print := by
  unfold parse at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next ok => cases h; exact ok

end VastitasKernel.LLVM.ExactFlow
