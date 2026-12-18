import VastitasKernel.LLVM.ExactLibrary
import VastitasKernel.LLVM.ExitFunction
import VastitasKernel.MidIR.PackageObservation
import VastitasKernel.MidIR.StraightLine

set_option autoImplicit false

/-! A hosted module of boxed integer functions. Direct call symbols index the
already checked module and the callee borrows every argument, including aliases. -/
namespace VastitasKernel.LLVM.ExactProgram
open MidIR ExactLibrary

inductive Instruction where
  | primitive (step : Step)
  | invoke (target : Nat) (refs : List Nat)
  deriving DecidableEq

structure Function where
  params : List Kind
  output : Kind
  ops : List Instruction
  result : Nat
  deriving DecidableEq

structure Code where
  header : TargetHeader
  functions : Array Function
  entry : Nat
  deriving DecidableEq

private def fnName (i : Nat) := s!"@vq_f{i}"
private def scope (i : Nat) := s!"{i}_"

private def declaration : Instruction → Option String
  | .primitive s => some s.declaration
  | .invoke .. => none

/-- The ownership convention of calls. A function borrows its parameters, so
it retains a parameter that it returns, and every result is owned by its caller. -/
def Function.retains (f : Function) : List Nat :=
  if f.result < f.params.length then [f.result] else []

/-- Every owned temporary other than the result, including each call result,
released once in reverse order. A parameter is never released. -/
def Function.releases (f : Function) : List Nat :=
  (List.range' f.params.length f.ops.length).reverse.filter (· != f.result)

private def body (f : Function) (id : Nat) : List String := Id.run do
  let ops := f.ops.zipIdx f.params.length
  let constants := ops.filterMap fun (op,i) => match op with
    | .primitive s => s.literal.map fun v => global v i (scope id)
    | _ => none
  let signature := "; boxed (" ++ String.intercalate ", " (f.params.map Kind.name) ++ ") -> " ++ f.output.name
  let params := String.intercalate ", " ((List.range f.params.length).map arg)
  let calls := ops.map fun (op,i) => match op with
    | .primitive s => call s i (scope id)
    | .invoke callee refs => "  " ++ slot i ++ " = call ptr " ++ fnName callee ++
      "(" ++ String.intercalate ", " (refs.map arg) ++ ")"
  return [signature] ++ constants ++ [s!"define internal ptr {fnName id}({params}) " ++ "{","entry:"] ++
    calls ++ f.retains.map (rcCall "retain") ++ f.releases.map (rcCall "release") ++
    ["  ret " ++ arg f.result,"}"]

/-- The runtime declarations and the distinct primitive declarations. -/
def Code.preludeLines (c : Code) : List String :=
  let calls := (c.functions.toList.flatMap fun f => f.ops.filterMap declaration).eraseDups
  let declarations := ["declare void @vastitas_initialize_v1()", "declare i32 @vastitas_exit_status_v1(ptr)",
    "declare void @vastitas_retain_v1(ptr)", "declare void @vastitas_release_v1(ptr)"]
  declarations ++ calls

/-- The lines of the functions `fs`, numbered from `start`. -/
def functionsLines (fs : List Function) (start : Nat) : List String :=
  (fs.zipIdx start).flatMap fun (f,i) => body f i

def Code.mainLines (c : Code) : List String :=
  ["define i32 @main() {","entry:","  call void @vastitas_initialize_v1()",
    "  %result = call ptr " ++ fnName c.entry ++ "()", "  %status = call i32 @vastitas_exit_status_v1(ptr %result)",
    "  ret i32 %status","}"]

def Code.bodyLines (c : Code) : List String :=
  c.preludeLines ++ functionsLines c.functions.toList 0 ++ c.mainLines

/-- The lines of consecutive functions split at any function, so that a
certificate checks them in separate declarations (#1061). -/
theorem functionsLines_append (xs ys : List Function) (start : Nat) :
    functionsLines (xs ++ ys) start = functionsLines xs start ++ functionsLines ys (start + xs.length) := by
  simp [functionsLines, List.zipIdx_append, List.flatMap_append]

def Code.print (c : Code) : List UInt8 :=
  c.header.print ++ ("\n" ++ String.intercalate "\n" c.bodyLines ++ "\n").toUTF8.data.toList

private def typed (c : Code) (i : Nat) (f : Function) : Bool := Id.run do
  unless f.params.length + f.ops.length ≤ 4096 && !f.params.contains .bool && f.output != .bool do return false
  let mut slots := (f.params.map Kind.type).toArray
  for op in f.ops do
    match op with
    | .primitive (.nat _) => slots := slots.push .nat
    | .primitive (.int _) => slots := slots.push .int
    | .primitive (.compare ..) => return false
    | .primitive (.apply op refs) =>
      unless refs.mapM (slots[·]?) == some op.operands do return false
      slots := slots.push op.result
    | .invoke target refs =>
      let some callee := c.functions[target]? | return false
      unless target < i && refs.mapM (slots[·]?) == some (callee.params.map Kind.type) do return false
      slots := slots.push callee.output.type
  return slots[f.result]? == some f.output.type

def Code.valid (c : Code) : Bool := Id.run do
  let some main := c.functions[c.entry]? | return false
  unless main.params.isEmpty && main.output == .int && c.functions.size ≤ 4096 do return false
  return c.functions.toList.zipIdx.all fun (f,i) => typed c i f

private def readBody (chunk : String) (id : Nat) : Option Function := do
  let signature :: lines := chunk.splitOn "\n" | none
  let [args,ret] := signature.splitOn ") -> " | none
  let params ← (fields args).mapM Kind.read
  let output ← Kind.read ret
  let mut constants : Std.HashMap Nat String := {}
  let mut ops := #[]
  let mut result := none
  for line in lines do
    if line.startsWith "@c" then
      let (i,v) ← readGlobal line (scope id)
      constants := constants.insert i v
    else if line.startsWith "  %v" then
      let i := params.length + ops.size
      guard (i < 4096)
      match line.splitOn " = call ptr @vq_f" with
      | [dst,tail] =>
        guard (dst == "  " ++ slot i)
        let [callee,args] := tail.splitOn "(" | none
        let refs ← (fields (← strip args "" ")")).mapM (indexOf · "ptr %v")
        ops := ops.push (.invoke (← indexOf callee "") refs)
      | _ => ops := ops.push (.primitive (← readCall constants i line (scope id)))
    else if line.startsWith "  ret ptr %v" then
      result := some (← indexOf line "  ret ptr %v")
  return ⟨params,output,ops.toList,← result⟩

private def decode (bytes : List UInt8) : Option Code := do
  guard (bytes.length ≤ ExactLibrary.maxBytes)
  let (header,tail) ← TargetHeader.readPrefix (bytes.take TargetHeader.maxBytes)
  let text ← String.fromUTF8? ⟨(tail ++ bytes.drop TargetHeader.maxBytes).toArray⟩
  let [functions,main] := text.splitOn "define i32 @main() {" | none
  let _ :: sections := functions.splitOn "; boxed (" | none
  guard (sections.length ≤ 4096)
  let functions ← sections.zipIdx.mapM fun (s,i) => readBody s i
  let [_,tail] := main.splitOn "  %result = call ptr @vq_f" | none
  let [id,_] := tail.splitOn "()\n" | none
  return ⟨header,functions.toArray,← indexOf id ""⟩

def parse (bytes : List UInt8) : Option Code :=
  match decode bytes with
  | some c => if c.valid = true ∧ bytes = c.print then some c else none
  | none => none

theorem parse_sound {bytes : List UInt8} {c : Code} (h : parse bytes = some c) :
    c.valid = true ∧ bytes = c.print := by
  unfold parse at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next ok => cases h; exact ok

def translateFn (f : MidIR.Function .execution) : Option Function := do
  let params ← f.params.toList.mapM Kind.ofTy
  let output ← Kind.ofTy f.result
  let [b] := f.blocks.toList | none
  guard (b.params == f.params && f.params.size + b.ops.size ≤ 4096)
  let .ret ⟨0⟩ ⟨0,result⟩ := b.term | none
  let ops ← b.ops.toList.mapM fun op => do
    guard (op.args.all (·.block == 0))
    let refs := op.args.map (·.slot)
    match op.code, refs with
    | .natural n, [] => pure (Instruction.primitive (.nat n))
    | .integer n, [] => pure (.primitive (.int n))
    | .exactOp op, args => pure (.primitive (.apply op args))
    | .call t, args => pure (.invoke t.symbol args)
    | _, _ => none
  return ⟨params,output,ops,result⟩

/-- The link check of the translation (#752). The entry takes no arguments,
each function sits at its Core symbol, and each call names the callee at the
call's symbol by the callee's whole call target, with one argument for each
parameter. The model calls a callee by its index alone, so the Oracle
composes the function translations across calls through this check. -/
def linkedCalls (m : MidIR.Module .execution) : Bool :=
  m.entry.all (fun id => m.functions[id]?.any (·.params.isEmpty)) &&
  m.functions.toList.zipIdx.all fun (f, i) => f.coreId == i && f.blocks.toList.all fun b =>
    b.ops.toList.all fun op => match op.code with
      | .call t => op.args.length == t.params.length && decide (m.functions[t.symbol]?.map (·.target) = some t)
      | _ => true

def translate (m : MidIR.Module .execution) (header : TargetHeader) : Option Code := do
  let entry ← m.entry
  guard (m.functions.size ≤ 4096 && validSymbols m && linkedCalls m)
  let fs ← m.functions.mapM translateFn
  let c := Code.mk header fs entry
  guard c.valid
  return c

open Indexed.Core.Semantics in
def evalFn (functions : Array Function) : Nat → Nat → List Value → StateT Nat Option Value
  | 0, _, _ => failure
  | depth+1, i, args => do
    let f ← liftM (functions[i]?)
    let remaining ← get
    let cost := 1 + f.params.length + f.ops.length
    guard (cost ≤ remaining)
    set (remaining - cost)
    let mut values := args.toArray
    for op in f.ops do
      let v ← match op with
        | .primitive (.nat n) => pure (.natural n)
        | .primitive (.int n) => pure (.integer n)
        | .primitive (.compare ..) => failure
        | .primitive (.apply op refs) => liftM (do Evaluation.exactValue op (← refs.mapM (values[·]?)))
        | .invoke idx refs => evalFn functions depth idx (← liftM (refs.mapM (values[·]?)))
      -- Every operand has already passed this bound before multiplication.
      let bounded : Bool := match v with
        | .natural n => n.log2 < 4096 | .integer n => n.natAbs.log2 < 4096
        | .pairNat a b => a.log2 < 4096 && b.log2 < 4096
        | .pairInt a b => a.natAbs.log2 < 4096 && b.natAbs.log2 < 4096
        | _ => false
      guard bounded
      values := values.push v
    liftM (values[f.result]?)

def Code.entryValue (c : Code) : Option Int := do
  let .integer n ← (evalFn c.functions c.functions.size c.entry []).run' 32768 | none
  return n

/-- The target of the optimization function of a Core symbol: `locals`
maps the original symbol of each local function to its index. -/
def resolver (locals : Std.HashMap Nat Nat) (originals : Array Nat) (opt : Module .optimization) (id : Nat) :
    Option CallTarget := do
  let i ← locals[id]?
  guard (originals[i]? == some id)
  return (← opt.functions[i]?).target

/-- Core-to-Opt validation of a linked program across calls (#752). Each
optimization function passes the straight-line validator against its original
Core function, where a Core call matches the call of the target of its
callee's optimization function. -/
def coreValidated (m : Indexed.Core.Module) (originals : Array Nat) (opt : Module .optimization) : Bool :=
  let fs := m.functions.toArray
  let resolve := resolver (Std.HashMap.ofList originals.toList.zipIdx) originals opt
  opt.functions.toList.zipIdx.all fun (g, i) => match originals[i]?.bind (fs[·]?) with
    | some f => StraightLine.validateWith resolve f g (StraightLine.witnessWith resolve f g)
    | none => false

open ResourceSource in
structure Artifact {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main)
    (header : TargetHeader) extends ExitFunction.CheckedSites req where
  linked : PackageLink.Artifact req
  validated : coreValidated (PackageLink.core req) linked.originals linked.opt = true
  model : Code
  lowered : translate linked.exe header = some model
  target : model.header = header
  fuel : Nat
  cost : FiniteCost.entryWith true (PackageLink.core req) = some fuel
  value : Int
  modeled : model.entryValue = some value
  core : FiniteCost.coreEntry (PackageLink.core req) fuel = some (.integer value)
  opt : PackageLink.runEntry linked.opt fuel = some (.integer value)
  exe : PackageLink.runEntry linked.exe fuel = some (.integer value)

open ResourceSource UnaryFunction in
def compile {json : Lean.Json} {main : Bool} (req : Wire.CheckedInput json main) (header : TargetHeader) :
    Option (Artifact req header) := do
  let linked ← PackageLink.compile req
  let ⟨validated⟩ ← confirm (coreValidated (PackageLink.core req) linked.originals linked.opt = true)
  let ⟨model,lowered⟩ ← getChecked (translate linked.exe header)
  let ⟨target⟩ ← confirm (model.header = header)
  let ⟨fuel,cost⟩ ← getChecked (FiniteCost.entryWith true (PackageLink.core req))
  let ⟨value,modeled⟩ ← getChecked model.entryValue
  let ⟨core⟩ ← confirm (FiniteCost.coreEntry (PackageLink.core req) fuel = some (.integer value))
  let ⟨opt⟩ ← confirm (PackageLink.runEntry linked.opt fuel = some (.integer value))
  let ⟨exe⟩ ← confirm (PackageLink.runEntry linked.exe fuel = some (.integer value))
  return {
    toCheckedSites := ← ExitFunction.checkSites req, linked, validated, model, lowered, target, fuel, cost,
    value, modeled, core, opt, exe}

end VastitasKernel.LLVM.ExactProgram
