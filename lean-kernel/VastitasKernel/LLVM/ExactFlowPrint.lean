import VastitasKernel.LLVM.ExactFlow

set_option autoImplicit false

namespace VastitasKernel.LLVM.ExactFlow
open ExactLibrary MidIR

def reg (b s : Nat) := s!"%b{b}v{s}"
def edgeLabel (src dst : Nat) := s!"e{src}_{dst}"
def constantScope (fn block : Nat) := s!"{fn}_{block}_"
def fnName (id : Nat) := s!"@vq_f{id}"

private def typedArg (kinds : Array Kind) (b r : Nat) :=
  (kinds[r]?.getD .int).abi ++ " " ++ reg b r

def cmpReg (block slot : Nat) := s!"%cmp{block}_{slot}"

/-- The tag of a value that a call passes to the runtime with its kind. -/
def kindTag : Kind → Nat
  | .int => 0 | .nat => 1 | .bool => 2 | .unit => 3 | .pair .int => 4 | .pair .nat => 5 | .indexed => 6
  -- No runtime call takes a represented scalar.
  | .real _ => 7

def primitiveSymbol (result : Kind) : String :=
  symbol ("primitive_" ++ (primitiveResults.lookup result).getD "")

def realType (f : BinaryFloat.Format) : String := (Kind.real f).abi

/-- Without a NaN every predicate means the comparison of its name. With one,
only `une` holds. -/
def realPredicate : Comparison → String
  | .eq => "oeq" | .ne => "une" | .lt => "olt" | .le => "ole" | .gt => "ogt" | .ge => "oge"

/-- The instructions of an operation carry no fast-math flag. A division tests
its divisor and selects the product when the divisor is a zero. -/
def realLines (f : BinaryFloat.Format) (assign : String) (b dst : Nat) (reg : Nat → String) :
    RealOp → List Nat → List String
  | .neg, [a] => [assign ++ "fsub " ++ realType f ++ " -0.0, " ++ reg a]
  | .binary .div, [a,c] =>
    let place := s!"{b}_{dst}"
    let operands := realType f ++ " " ++ reg a ++ ", " ++ reg c
    ["  %zero" ++ place ++ " = fcmp oeq " ++ realType f ++ " " ++ reg c ++ ", 0.0",
     "  %product" ++ place ++ " = fmul " ++ operands,
     "  %quotient" ++ place ++ " = fdiv " ++ operands,
     assign ++ "select i1 %zero" ++ place ++ ", " ++ realType f ++ " %product" ++ place ++ ", " ++
       realType f ++ " %quotient" ++ place]
  | .binary op, [a,c] => [assign ++ "f" ++ op.name ++ " " ++ realType f ++ " " ++ reg a ++ ", " ++ reg c]
  | _, _ => []

/-- Instruction lines inserted in the containing block, before its terminator. -/
def opLines (fs : Array Func) (kinds : Array Kind) (f b dst : Nat) (op : Op) : List String :=
  let assign := "  " ++ reg b dst ++ " = "
  let comparison (predicate : String) (a c : Nat) :=
    ["  " ++ cmpReg b dst ++ " = icmp " ++ predicate ++ " i32 " ++ reg b a ++ ", " ++ reg b c,
     assign ++ "zext i1 " ++ cmpReg b dst ++ " to i32"]
  match op with
  | .exact step => [callWith step dst (constantScope f b) (reg b)]
  | .invoke callee args =>
    [assign ++ "call " ++ ((fs[callee]?).map Func.result |>.getD .int).abi ++ " " ++ fnName callee ++
      "(" ++ String.intercalate ", " (args.map (typedArg kinds b)) ++ ")"]
  | .unit => [assign ++ "add i32 0, 0"]
  | .boolean bit => [assign ++ "or i32 0, " ++ (if bit then "1" else "0")]
  | .boolNot a => [assign ++ "xor i32 " ++ reg b a ++ ", 1"]
  | .boolAnd a c => [assign ++ "and i32 " ++ reg b a ++ ", " ++ reg b c]
  | .boolOr a c => [assign ++ "or i32 " ++ reg b a ++ ", " ++ reg b c]
  | .boolEq a c => comparison "eq" a c
  | .boolNe a c => comparison "ne" a c
  | .real f bits => [assign ++ s!"bitcast i{f.width} {bits} to " ++ realType f]
  | .realOp f op args => realLines f assign b dst (reg b) op args
  | .realCompare f k a c =>
    ["  " ++ cmpReg b dst ++ " = fcmp " ++ realPredicate k ++ " " ++ realType f ++ " " ++ reg b a ++ ", " ++ reg b c,
     assign ++ "zext i1 " ++ cmpReg b dst ++ " to i32"]
  | .primitive index inputs result args =>
    [assign ++ "call " ++ result.abi ++ " (ptr, i32, ...) " ++ primitiveSymbol result ++ s!"(ptr @p{index}, i32 {args.length}" ++
      String.join ((inputs.zip args).map fun (k,a) => s!", i32 {kindTag k}, {k.abi} {reg b a}") ++ ")"]

/-- A called function borrows its entry parameters. Later block parameters each
own the reference passed on the taken edge. Every boxed instruction result owns one. -/
def ownedSlots (block arity : Nat) (kinds : Array Kind) : List Nat :=
  (List.range kinds.size).reverse.filter fun i =>
    (block != 0 || arity ≤ i) && kinds[i]?.any (·.abi == "ptr")

def retainedSlots (args : List Nat) (kinds : Array Kind) :=
  args.filter fun i => kinds[i]?.any (·.abi == "ptr")

private def rc (name : String) (b i : Nat) := "  call void " ++ symbol name ++ "(ptr " ++ reg b i ++ ")"

private abbrev Incoming := Array (List (Nat × Array Nat))

private def predecessors (f : Func) : Incoming := Id.run do
  let mut result := Array.replicate f.blocks.size []
  for (b,i) in f.blocks.toList.zipIdx do
    for e in b.exit.edges do
      result := result.modify e.dest fun xs => (i,e.args.toArray) :: xs
  return result.map List.reverse

/-- Every label byte is escaped, including quotes, embedded NULs and UTF-8.
Use an iterative encoder for labels that span long source comments. -/
private def outputGlobal (item : Nat × Option String) : String := Id.run do
  let (i, some label) := item | return s!"; println {item.1}"
  let mut data := ByteArray.empty
  for byte in label.toUTF8 do
    data := ((data.push 92).push (Bytes.hexDigit (byte.toNat / 16))).push (Bytes.hexDigit (byte.toNat % 16))
  return s!"@show{i} = private constant [{label.utf8ByteSize} x i8] c\"{String.fromUTF8! data}\""

private def outputCall (i : Nat) (k : Kind) (label : Option String) : String :=
  let name := match label with
    | some s => s!"ptr @show{i}, i64 {s.utf8ByteSize}"
    | none => "ptr null, i64 0"
  let arg := if k.abi == "ptr" then s!"ptr {reg i 0}, i32 0" else s!"ptr null, i32 {reg i 0}"
  s!"  call void @vastitas_print_v1({name}, i32 {kindTag k}, {arg})"

private def blockLines (fs : Array Func) (fn i : Nat) (b : Block)
    (incoming : List (Nat × Array Nat)) (output : Option (Option String)) : List String := Id.run do
  let kinds := (b.slotKinds fs).getD #[]
  let phis := if i == 0 then [] else b.params.zipIdx.map fun (k,s) =>
    let legs := incoming.map fun (pred,args) =>
      "[ " ++ reg pred (args[s]?.getD 0) ++ ", %" ++ edgeLabel pred i ++ " ]"
    "  " ++ reg i s ++ " = phi " ++ k.abi ++ " " ++ String.intercalate ", " legs
  let writes := match output, b.params with
    | some label, k :: _ => [outputCall i k label]
    | _, _ => []
  let ops := (b.ops.zipIdx b.params.length).flatMap fun (op,dst) => opLines fs kinds fn i dst op
  let drops := (ownedSlots i b.params.length kinds).map (rc "release" i)
  let transfer (args : List Nat) := (retainedSlots args kinds).map (rc "retain" i) ++ drops
  let gotoEdge (e : Edge) := "label %" ++ edgeLabel i e.dest
  let control := match b.exit with
    | .ret r => transfer [r] ++ ["  ret " ++ typedArg kinds i r]
    | .jump e => ["  br " ++ gotoEdge e]
    | .branch cond yes no =>
      [s!"  %cond{i} = icmp ne i32 {reg i cond}, 0",
       s!"  br i1 %cond{i}, {gotoEdge yes}, {gotoEdge no}"]
  let edges := b.exit.edges.flatMap fun e =>
    [edgeLabel i e.dest ++ ":"] ++ transfer e.args ++ [s!"  br label %b{e.dest}"]
  return ["; block (" ++ String.intercalate ", " (b.params.map Kind.name) ++ ")", s!"b{i}:"] ++
    phis ++ writes ++ ops ++ control ++ edges

private def functionLines (fs : Array Func) (fn : Nat) (f : Func)
    (sites : Array (Nat × Option String)) : List String := Id.run do
  -- Use the dense block indices so lookup reduces in the proof of the printed bytes.
  let mut outputs : Array (Option (Option String)) :=
    if sites.isEmpty then #[] else Array.replicate f.blocks.size none
  for (i,label) in sites do
    outputs := outputs.modify i fun _ => some label
  let globals := f.blocks.toList.zipIdx.flatMap fun (b,i) =>
    (b.ops.zipIdx b.params.length).filterMap fun (op,dst) => do
      let .exact step := op | none
      return global (← step.literal) dst (constantScope fn i)
  let incoming := predecessors f
  let body := f.blocks.toList.zipIdx.flatMap fun (b,i) => blockLines fs fn i b (incoming[i]?.getD []) (outputs[i]?.join)
  let params := (f.params.getD []).zipIdx.map fun (k,j) => k.abi ++ " " ++ reg 0 j
  return ["; flow -> " ++ f.result.name] ++ globals ++
    ["define internal " ++ f.result.abi ++ " " ++ fnName fn ++ "(" ++ String.intercalate ", " params ++ ") {"] ++
    body ++ ["}"]

/-- A runtime declaration depends on its operation and scalar sort. Literal
payloads and SSA operands only occur at the call site. -/
private def sameDeclaration : Step → Step → Bool
  | .nat _, .nat _ | .int _, .int _ => true
  | .apply op _, .apply op' _ => decide (op = op')
  | .compare k op .., .compare k' op' .. => decide (k = k' ∧ op = op')
  | _, _ => false

private def primitiveLines (c : Code) : List String :=
  let results := c.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.filterMap fun op => match op with | .primitive _ _ result _ => some result | _ => none
  c.primitives.toList.zipIdx.map (fun (call,i) =>
    let text := call.encode
    s!"@p{i} = private constant [{text.length+1} x i8] c\"{text}\\00\"") ++
  results.eraseDups.map fun result => "declare " ++ result.abi ++ " " ++ primitiveSymbol result ++ "(ptr, i32, ...)"

/-- A module that calls primitives also initializes their linked runtime. -/
private def initializer (c : Code) : String :=
  if c.primitives.isEmpty then "@vastitas_initialize_v1()" else "@vastitas_initialize_primitives_v1()"

def Code.bodyLines (c : Code) : List String :=
  let ops := c.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.filterMap fun op => match op with | .exact s => some s | _ => none
  let declarations := if c.outputs.isEmpty then [] else
    ["declare void @vastitas_print_v1(ptr, i64, i32, ptr, i32)"] ++ c.outputs.toList.map outputGlobal
  declarations ++ ["declare void " ++ initializer c, "declare i32 @vastitas_exit_status_v1(ptr)",
   "declare void @vastitas_retain_v1(ptr)", "declare void @vastitas_release_v1(ptr)"] ++
  (ops.eraseDupsBy sameDeclaration).map Step.declaration ++ primitiveLines c ++
  (c.functions.toList.zipIdx.flatMap fun (f,i) => functionLines c.functions i f (if i == c.entry then c.outputs else #[])) ++
  ["define i32 @main() {", "entry:", "  call void " ++ initializer c,
   "  %result = call ptr " ++ fnName c.entry ++ "()", "  %status = call i32 @vastitas_exit_status_v1(ptr %result)",
   "  ret i32 %status", "}"]

def Code.print (c : Code) : List UInt8 :=
  c.header.print ++ ("\n" ++ String.intercalate "\n" c.bodyLines ++ "\n").toUTF8.data.toList

end VastitasKernel.LLVM.ExactFlow
