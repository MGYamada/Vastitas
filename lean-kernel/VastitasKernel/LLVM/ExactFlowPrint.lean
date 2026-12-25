import VastitasKernel.LLVM.ExactFlow
import VastitasKernel.LLVM.LookupFunction
import VastitasKernel.LLVM.ExitStatus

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

private def names (kinds : List Kind) : Line := separated ", " (kinds.map fun k => [k.name])

def reg (b s : Nat) : Line := ["%b", toString b, "v", toString s]
def edgeLabel (src dst : Nat) : Line := ["e", toString src, "_", toString dst]
def constantScope (fn block : Nat) : Line := [toString fn, "_", toString block, "_"]
def fnName (id : Nat) : Line := ["@vq_f", toString id]
def runtime (name : String) : Line := ["@vastitas_", name, "_v1"]

private def typedArg (kinds : Array Kind) (b r : Nat) : Line :=
  (kinds[r]?.getD .int).abi :: " " :: reg b r

def cmpReg (block slot : Nat) : Line := ["%cmp", toString block, "_", toString slot]

/-- The tag of a value that a call passes to the runtime with its kind. -/
def kindTag : Kind → Nat
  | .int => 0 | .nat => 1 | .bool => 2 | .unit => 3 | .pair .int => 4 | .pair .nat => 5 | .indexed => 6
  -- No runtime call takes a represented scalar, an ordinal or a status.
  | .real _ => 7 | .finite => 8 | .status => 9

def primitiveSymbol (result : Kind) : Line :=
  ["@vastitas_primitive_", (primitiveResults.lookup result).getD "", "_v1"]

/-- The internal function of a finite table. -/
def tableName (id : Nat) : Line := ["@vq_t", toString id]

def realType (f : BinaryFloat.Format) : String := (Kind.real f).abi

/-- Without a NaN every predicate means the comparison of its name. With one,
only `une` holds. -/
def realPredicate : Comparison → String
  | .eq => "oeq" | .ne => "une" | .lt => "olt" | .le => "ole" | .gt => "ogt" | .ge => "oge"

/-- The instructions of an operation carry no fast-math flag. A division tests
its divisor and selects the product when the divisor is a zero. -/
def realLines (f : BinaryFloat.Format) (assign : Line) (b dst : Nat) (reg : Nat → Line) :
    RealOp → List Nat → List Line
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

/-- Instruction lines inserted in the containing block, before its terminator. -/
def opLines (fs : Array Signature) (kinds : Array Kind) (f b dst : Nat) (op : Op) : List Line :=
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
  | .lookup table args =>
    [assign ++ "call i32 " :: tableName table ++ "(" :: separated ", " (args.map fun a => "i32 " :: reg b a) ++ [")"]]
  | .view a => [assign ++ "bitcast ptr " :: reg b a ++ [" to ptr"],
      "  call void " :: runtime "retain" ++ "(ptr " :: reg b dst ++ [")"]]
  | .real f bits => [assign ++ ["bitcast i", toString f.width, " ", toString bits, " to ", realType f]]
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

private def rc (name : String) (b i : Nat) : Line := "  call void " :: runtime name ++ "(ptr " :: reg b i ++ [")"]

private abbrev Incoming := Array (List (Nat × Array Nat))

private def predecessors (f : Func) : Incoming := Id.run do
  let mut result := Array.replicate f.blocks.size []
  for (b,i) in f.blocks.toList.zipIdx do
    for e in b.exit.edges do
      result := result.modify e.dest fun xs => (i,e.args.toArray) :: xs
  return result.map List.reverse

/-- Every label byte is escaped, including quotes, embedded NULs and UTF-8.
Use an iterative encoder for labels that span long source comments. -/
private def outputGlobal (item : Nat × Option String) : Line := Id.run do
  let (i, some label) := item | return ["; println ", toString item.1]
  let mut data := ByteArray.empty
  for byte in label.toUTF8 do
    data := ((data.push 92).push (Bytes.hexDigit (byte.toNat / 16))).push (Bytes.hexDigit (byte.toNat % 16))
  return ["@show", toString i, " = private constant [", toString label.utf8ByteSize, " x i8] c\"", String.fromUTF8! data, "\""]

private def outputCall (i : Nat) (k : Kind) (label : Option String) : Line :=
  let name : Line := match label with
    | some s => ["ptr @show", toString i, ", i64 ", toString s.utf8ByteSize]
    | none => ["ptr null, i64 0"]
  let arg := if k.abi == "ptr" then "ptr " :: reg i 0 ++ [", i32 0"] else "ptr null, i32 " :: reg i 0
  "  call void @vastitas_print_v1(" :: name ++ [", i32 ", toString (kindTag k), ", "] ++ arg ++ [")"]

private def blockLines (fs : Array Signature) (fn i : Nat) (b : Block)
    (incoming : List (Nat × Array Nat)) (output : Option (Option String)) : List Line := Id.run do
  let kinds := (b.slotKinds fs).getD #[]
  let phis := if i == 0 then [] else b.params.zipIdx.map fun (k,s) =>
    let legs := incoming.map fun (pred,args) =>
      "[ " :: reg pred (args[s]?.getD 0) ++ ", %" :: edgeLabel pred i ++ [" ]"]
    "  " :: reg i s ++ [" = phi ", k.abi, " "] ++ separated ", " legs
  let writes := match output, b.params with
    | some label, k :: _ => [outputCall i k label]
    | _, _ => []
  let ops := (b.ops.zipIdx b.params.length).flatMap fun (op,dst) => opLines fs kinds fn i dst op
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
  let edges := b.exit.edges.flatMap fun e =>
    [edgeLabel i e.dest ++ [":"]] ++ transfer e.args ++ [["  br label %b", toString e.dest]]
  return ["; block (" :: names b.params ++ [")"], ["b", toString i, ":"]] ++ phis ++ writes ++ ops ++ control ++ edges

private def functionLines (fs : Array Signature) (fn : Nat) (f : Func)
    (sites : Array (Nat × Option String)) : List Line := Id.run do
  -- Use the dense block indices so lookup reduces in the proof of the printed bytes.
  let mut outputs : Array (Option (Option String)) :=
    if sites.isEmpty then #[] else Array.replicate f.blocks.size none
  for (i,label) in sites do
    outputs := outputs.modify i fun _ => some label
  let globals := f.blocks.toList.zipIdx.flatMap fun (b,i) =>
    (b.ops.zipIdx b.params.length).filterMap fun (op,dst) => do
      let .exact step := op | none
      let value ← step.literal
      return constantName fn i dst ++ [" = private constant [", toString (value.length + 1), " x i8] c\"", value, "\\00\""]
  let incoming := predecessors f
  let body := f.blocks.toList.zipIdx.flatMap fun (b,i) => blockLines fs fn i b (incoming[i]?.getD []) (outputs[i]?.join)
  let params := (f.params.getD []).zipIdx.map fun (k,j) => k.abi :: " " :: reg 0 j
  return [["; flow -> ", f.result.name]] ++ globals ++
    [["define internal ", f.result.abi, " "] ++ fnName fn ++ "(" :: separated ", " params ++ [") {"]] ++
    body ++ [["}"]]

/-- The lines of consecutive functions from the index `start`, given the
signatures of all functions. -/
def functionsLines (signatures : Array Signature) (entry : Nat) (sites : Array (Nat × Option String)) :
    List Func → Nat → List Line
  | [], _ => []
  | f :: rest, start => functionLines signatures start f (if start == entry then sites else #[]) ++
    functionsLines signatures entry sites rest (start + 1)

theorem functionsLines_append (signatures : Array Signature) (entry : Nat) (sites : Array (Nat × Option String))
    (ys : List Func) : ∀ (xs : List Func) (start : Nat), functionsLines signatures entry sites (xs ++ ys) start =
      functionsLines signatures entry sites xs start ++ functionsLines signatures entry sites ys (start + xs.length)
  | [], _ => rfl
  | x :: xs, start => by
    simp only [List.cons_append, functionsLines, functionsLines_append signatures entry sites ys xs, List.append_assoc,
      List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- A runtime declaration depends on its operation and scalar sort. Literal
payloads and SSA operands only occur at the call site. -/
private def sameDeclaration : Step → Step → Bool
  | .nat _, .nat _ | .int _, .int _ => true
  | .apply op _, .apply op' _ => decide (op = op')
  | .compare k op .., .compare k' op' .. => decide (k = k' ∧ op = op')
  | _, _ => false

private def declaration (step : Step) : Line :=
  ["declare ", step.abi, " "] ++ stepSymbol step ++
    "(" :: separated ", " (List.replicate step.argCount ["ptr"]) ++ [")"]

private def primitiveLines (c : Code) : List Line :=
  let results := c.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.filterMap fun op => match op with | .primitive _ _ result _ => some result | _ => none
  c.primitives.toList.zipIdx.map (fun (call,i) =>
    let text := call.encode
    ["@p", toString i, " = private constant [", toString (text.length + 1), " x i8] c\"", text, "\\00\""]) ++
  results.eraseDups.map fun result => ["declare ", result.abi, " "] ++ primitiveSymbol result ++ ["(ptr, i32, ...)"]

private def tableOperand : LookupFunction.Operand → Line
  | .reg name => ["%", name]
  | .literal n => [toString n.toNat]

private def tableWidth : LookupFunction.Width → String
  | .bit => "i1" | .word => "i32"

private def tableInstr : LookupFunction.Instr → Line
  | .binary dst op width a b =>
    let name := match op with | .band => "and" | .add => "add" | .mul => "mul"
    ["  %", dst, " = ", name, " ", tableWidth width, " "] ++ tableOperand a ++ ", " :: tableOperand b
  | .below dst width a b =>
    ["  %", dst, " = icmp ult ", tableWidth width, " "] ++ tableOperand a ++ ", " :: tableOperand b

private def tableExit : LookupFunction.Exit → Line
  | .ret arg => ["  ret ", tableWidth arg.ty, " "] ++ tableOperand arg.value
  | .branch cond yes no => "  br i1 " :: tableOperand cond ++ [", label %", yes, ", label %", no]
  | .switch value miss cases =>
    let arms := cases.map fun (n,label) => ["i32 ", toString n.toNat, ", label %", label]
    "  switch i32 " :: tableOperand value ++ [", label %", miss, " [ "] ++ separated " " arms ++ [" ]"]

/-- The data of a table, then its checked `switch`. The bounds of every input
hold before the address is computed. -/
def tableLines (id : Nat) (t : FiniteTable) : List Line :=
  let numbers (values : List Nat) : Line := separated " " (values.map fun n => [toString n])
  match LookupFunction.table t.dims t.rows with
  | none => []
  | some f =>
    let params := f.params.map fun (width,name) => [tableWidth width, " %", name]
    ["; table " :: numbers t.dims ++ " : " :: numbers t.rows,
     "define internal i32 " :: tableName id ++ "(" :: separated ", " params ++ [") {"]] ++
    f.blocks.flatMap (fun b => [b.label, ":"] :: b.ops.map tableInstr ++ [tableExit b.exit]) ++ [["}"]]

/-- The lines of consecutive tables from the index `start`. -/
def tablesLines : List FiniteTable → Nat → List Line
  | [], _ => []
  | t :: rest, start => tableLines start t ++ tablesLines rest (start + 1)

theorem tablesLines_append (ys : List FiniteTable) : ∀ (xs : List FiniteTable) (start : Nat),
    tablesLines (xs ++ ys) start = tablesLines xs start ++ tablesLines ys (start + xs.length)
  | [], _ => rfl
  | x :: xs, start => by
    simp only [List.cons_append, tablesLines, tablesLines_append ys xs, List.append_assoc, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

/-- A module links the Lean runtime when a slot holds a value of it. -/
def Code.boxed (c : Code) : Bool :=
  !c.primitives.isEmpty || c.functions.toList.any fun f => f.result.abi == "ptr" || f.blocks.toList.any fun b =>
    b.params.any (·.abi == "ptr") || b.ops.any fun op => (op.result c.signatures).any (·.abi == "ptr")

/-- A module that calls primitives also initializes their linked runtime. -/
private def initializer (c : Code) : String :=
  if c.primitives.isEmpty then "@vastitas_initialize_v1()" else "@vastitas_initialize_primitives_v1()"

private def Code.printsStatus (c : Code) : Bool := (c.functions[c.entry]?).any (·.result == .status)

/-- The lines before the tables and the functions. -/
def Code.preludeLines (c : Code) : List Line :=
  let ops := c.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.ops.filterMap fun op => match op with | .exact s => some s | _ => none
  let outputs : List Line := if c.outputs.isEmpty then [] else
    ["declare void @vastitas_print_v1(ptr, i64, i32, ptr, i32)"] :: c.outputs.toList.map outputGlobal
  let start : List Line := if c.boxed || !c.outputs.isEmpty then [["declare void ", initializer c]] else []
  let status : List Line := if c.printsStatus then [] else [["declare i32 @vastitas_exit_status_v1(ptr)"]]
  let counts : List Line := if c.boxed then
    [["declare void @vastitas_retain_v1(ptr)"], ["declare void @vastitas_release_v1(ptr)"]] else []
  outputs ++ start ++ status ++ counts ++ (ops.eraseDupsBy sameDeclaration).map declaration ++ primitiveLines c

/-- The process entry. -/
def Code.mainLines (c : Code) : List Line :=
  let start : List Line := if c.boxed || !c.outputs.isEmpty then [["  call void ", initializer c]] else []
  let exit : List Line := if c.printsStatus then ["  %status = call i32 " :: fnName c.entry ++ ["()"]] else
    ["  %result = call ptr " :: fnName c.entry ++ ["()"],
     ["  %status = call i32 @vastitas_exit_status_v1(ptr %result)"]]
  [["define i32 @main() {"], ["entry:"]] ++ start ++ exit ++ [["  ret i32 %status"], ["}"]]

def Code.bodyLines (c : Code) : List Line :=
  c.preludeLines ++ tablesLines c.tables.toList 0 ++
    functionsLines c.signatures c.entry c.outputs c.functions.toList 0 ++ c.mainLines

/-- The bytes of a module with the given header and lines. -/
def assemble (header : List UInt8) (lines : List Line) : List UInt8 :=
  header ++ ("\n" ++ String.intercalate "\n" (lines.map Line.text) ++ "\n").toUTF8.data.toList

def Code.print (c : Code) : List UInt8 := assemble c.header.print c.bodyLines

end VastitasKernel.LLVM.ExactFlow
