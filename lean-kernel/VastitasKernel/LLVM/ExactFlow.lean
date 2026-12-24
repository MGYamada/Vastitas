import VastitasKernel.LLVM.ExactLibrary
import VastitasKernel.MidIR.Check
import VastitasKernel.MidIR.Registry
import VastitasKernel.IndexedPrimitiveCalls

set_option autoImplicit false

/-! Boxed integer control flow with local SSA slots. Non-entry block arguments
are simultaneous phi results. A predecessor supplies both written block arguments
and any dominating values the successor still needs. A call of an indexed
primitive (#1018) names an entry of the module's table of runtime calls. -/
namespace VastitasKernel.LLVM.ExactFlow
open MidIR ExactLibrary
open Indexed.Core.Semantics (PrimitiveCall)

inductive Op where
  | exact (step : Step)
  | invoke (callee : Nat) (args : List Nat)
  | unit
  | boolean (b : Bool)
  | boolNot (a : Nat)
  | boolAnd (a b : Nat)
  | boolOr (a b : Nat)
  | boolEq (a b : Nat)
  | boolNe (a b : Nat)
  | primitive (index : Nat) (inputs : List Kind) (result : Kind) (args : List Nat)
  /-- The rounded bits of a literal. -/
  | real (format : BinaryFloat.Format) (bits : Nat)
  | realOp (format : BinaryFloat.Format) (op : RealOp) (args : List Nat)
  | realCompare (format : BinaryFloat.Format) (op : Comparison) (a b : Nat)
  deriving DecidableEq

structure Edge where
  dest : Nat
  args : List Nat
  deriving DecidableEq

inductive Exit where
  | ret (slot : Nat)
  | jump (edge : Edge)
  | branch (cond : Nat) (yes no : Edge)
  deriving DecidableEq

def Exit.edges : Exit → List Edge
  | .ret _ => [] | .jump e => [e] | .branch _ y n => [y,n]

structure Block where
  params : List Kind
  ops : List Op
  exit : Exit
  deriving DecidableEq

structure Func where
  result : Kind
  blocks : Array Block
  deriving DecidableEq

def Func.params (f : Func) := (f.blocks[0]?).map Block.params

/-- The target of a jump that does not go forward. -/
def Block.back? (b : Block) (i : Nat) : Option Nat :=
  match b.exit with
  | .jump edge => if edge.dest ≤ i then some edge.dest else none
  | _ => none

def Func.looping (f : Func) : Bool :=
  f.blocks.toList.zipIdx.any fun (b,i) => (b.back? i).isSome

structure Code where
  header : TargetHeader
  functions : Array Func
  entry : Nat
  /-- The first phi of each listed entry block is borrowed by its output call.
  A string is a stderr label. No label selects stdout. -/
  outputs : Array (Nat × Option String)
  /-- The calls of the linked runtime that `Op.primitive` names. -/
  primitives : Array PrimitiveCall := #[]
  deriving DecidableEq

/-- A function of the module jumps back to an earlier block. -/
def Code.looping (c : Code) : Bool := c.functions.any Func.looping

def Op.result (fs : Array Func) : Op → Option Kind
  | .unit => some .unit
  | .exact (.nat _) => some .nat | .exact (.int _) => some .int
  | .exact (.apply op _) => Kind.ofTy op.result
  | .invoke idx _ => (fs[idx]?).map Func.result
  | .primitive _ _ result _ => some result
  | .real f _ | .realOp f _ _ => some (.real f)
  | _ => some .bool

private def Op.inputs (fs : Array Func) (o : Op) : Option (List Nat × List Kind) := do
  match o with
  | .exact (.nat _) | .exact (.int _) | .boolean _ | .unit | .real .. => return ([],[])
  | .realOp f op args => return (args, List.replicate op.arity (.real f))
  | .realCompare f _ a b => return ([a,b],[.real f,.real f])
  | .exact (.apply op args) => return (args, ← op.operands.mapM Kind.ofTy)
  | .exact (.compare sort _ a b) =>
    let k ← Kind.ofTy (pairScalar sort)
    return ([a,b],[k,k])
  | .invoke i args => return (args, ← (← fs[i]?).params)
  | .boolNot a => return ([a],[.bool])
  | .boolAnd a b | .boolOr a b | .boolEq a b | .boolNe a b => return ([a,b],[.bool,.bool])
  | .primitive _ inputs _ args => return (args,inputs)

/-- The result kinds of a primitive, with the name of the runtime function. -/
def primitiveResults : List (Kind × String) :=
  [(.bool, "bool"), (.nat, "nat"), (.pair .int, "pair"), (.indexed, "indexed")]

/-- A runtime call passes numbers and indexed values. A literal has the width
of its format. -/
private def Op.validPrimitive (count : Nat) : Op → Bool
  | .real f bits => bits < 2 ^ f.width
  | .primitive index inputs result _ =>
    index < count && inputs.all (· ∈ [.nat, .int, .indexed]) && (primitiveResults.lookup result).isSome
  | _ => true

def Block.slotKinds (b : Block) (fs : Array Func) : Option (Array Kind) := do
  return (b.params ++ (← b.ops.mapM (·.result fs))).toArray

def maxSlots := 4096
def maxLabelBytes := 4194304

/-- Every block reads its own parameters only, so a jump back to a block after
the entry keeps each slot defined. Each such block has one latch. -/
private def validFn (fs : Array Func) (primitives idx : Nat) (f : Func) : Bool := Id.run do
  unless 0 < f.blocks.size && f.blocks.size ≤ maxSlots do return false
  let mut reached := #[true] ++ Array.replicate (f.blocks.size - 1) false
  let mut headers : List Nat := []
  let mut work := 0
  for (b,i) in f.blocks.toList.zipIdx do
    unless reached[i]? == some true && b.params.length + b.ops.length ≤ maxSlots do return false
    let mut slots := b.params.toArray
    for op in b.ops do
      let some (args,ps) := op.inputs fs | return false
      unless args.mapM (slots[·]?) == some ps && op.validPrimitive primitives do return false
      if let .invoke target _ := op then unless target < idx do return false
      let some k := op.result fs | return false
      slots := slots.push k
    -- Unit and erased function values share an i32 representation. Calls
    -- still name their checked static target. Only source observations
    -- distinguish displayable Unit from a function value.
    match b.exit with
    | .ret r => unless slots[r]? == some f.result do return false
    | .branch cond yes no =>
      unless slots[cond]? == some .bool && yes.dest != no.dest do return false
    | .jump _ => pure ()
    work := work + slots.size
    for e in b.exit.edges do
      let some target := f.blocks[e.dest]? | return false
      unless e.args.mapM (slots[·]?) == some target.params do return false
      if e.dest ≤ i then
        unless b.back? i == some e.dest && 0 < e.dest && !headers.contains e.dest do return false
        headers := e.dest :: headers
      reached := reached.set! e.dest true
      work := work + e.args.length
    unless work ≤ Limits.elaborationWork do return false
  return true

def Code.valid (c : Code) : Bool := Id.run do
  let some start := c.functions[c.entry]? | return false
  unless c.functions.size ≤ maxSlots && start.params == some [] && start.result == .int do return false
  let mut prior := 0
  let mut bytes := 0
  for (i,label) in c.outputs do
    let some b := start.blocks[i]? | return false
    bytes := bytes + (label.getD "").utf8ByteSize
    unless prior < i && !b.params.isEmpty && !(b.params.head? matches some .indexed | some (.real _)) &&
        bytes ≤ maxLabelBytes do
      return false
    prior := i
  -- The program reads its calls back from the module at run time.
  unless c.primitives.size ≤ maxSlots && c.primitives.all fun call => PrimitiveCall.decode call.encode == some call do
    return false
  return c.functions.toList.zipIdx.all fun (f,i) => validFn c.functions c.primitives.size i f

/-- One backward pass over the blocks. `later` holds what each loop header
needs, for the edge from its latch. -/
private def capturePass (f : MidIR.Function .execution) (later : Array (List Ref)) (work : Nat) :
    Option (Array (List Ref) × Nat) := do
  let mut result := later
  let mut work := work
  for i in (List.range f.blocks.size).reverse do
    let b ← f.blocks[i]?
    let (reads,edges) := match b.term with
      | .ret _ r => ([r],[]) | .jump e => ([],[e]) | .branch r y n => ([r],[y,n])
      | .invoke _ y n => ([],[y,n]) | .fail _ => ([],[])
    let mut refs := b.ops.toList.flatMap (·.args) ++ reads
    for e in edges do
      refs := refs ++ e.args ++ (← result[e.dest]?)
    work := work + refs.length
    guard (work ≤ Limits.elaborationWork)
    let mut seen : Std.HashSet Ref := {}
    let mut needed := #[]
    for r in refs do
      if r.block != i && !seen.contains r then
        seen := seen.insert r
        needed := needed.push r
    result := result.set! i needed.toList
  return (result, work)

/-- References read by a block or needed unchanged on one of its outgoing
edges. A pass carries the needs of each header one loop further inwards, so a
function whose loops nest to depth `n` settles after `n + 1` passes. -/
private def captures (f : MidIR.Function .execution) : Option (Array (List Ref)) := do
  guard (f.blocks.size ≤ maxSlots)
  let (first, spent) ← capturePass f (Array.replicate f.blocks.size []) 0
  unless f.looping do return first
  let mut result := first
  let mut work := spent
  for _ in [:f.blocks.size] do
    let (next, spent) ← capturePass f result work
    if next == result then return result
    result := next
    work := spent
  none

def flowKind : MidIR.Ty → Option Kind
  | .unit => some .unit
  | .indexed _ => some .indexed
  | .real f => some (.real f)
  | t => Kind.ofTy t

/-- The positions of the declared primitives in the table of a module. -/
abbrev Table := Std.HashMap Indexed.DeclId Nat

def translateOp (code : Opcode .execution) (refs : List Nat) (table : Table := {}) : Option Op := do
  match code, refs with
  | .unit, [] => return .unit
  | .natural n, [] => return .exact (.nat n)
  | .integer n, [] => return .exact (.int n)
  | .exactOp op, args => return .exact (.apply op args)
  | .compare op .nat, [a,b] => return .exact (.compare .nat op a b)
  | .compare op .int, [a,b] => return .exact (.compare .int op a b)
  | .compare .eq .bool, [a,b] => return .boolEq a b
  | .compare .ne .bool, [a,b] => return .boolNe a b
  | .real f bits, [] => return .real f bits
  | .realOp f op, args => return .realOp f op args
  | .compare op (.real f), [a,b] => return .realCompare f op a b
  | .boolean b, [] => return .boolean b
  | .boolNot, [a] => return .boolNot a
  | .boolAnd, [a,b] => return .boolAnd a b
  | .boolOr, [a,b] => return .boolOr a b
  | .call target, args => return .invoke target.symbol args
  | .primitive declaration operands result, args =>
    return .primitive (← table[declaration]?) (← operands.mapM flowKind) (← flowKind result) args
  | _, _ => none

def readKind : String → Option Kind
  | "Unit" => some .unit
  | "Indexed" => some .indexed
  | "F32<RR>" => some (.real .binary32) | "F64<RR>" => some (.real .binary64)
  | t => Kind.read t

/-- Translate one SSA block with the dominating values required by its successors. -/
def translateBlock (f : MidIR.Function .execution) (extra : Array (List Ref))
    (b : MidIR.Block .execution) (i : Nat) (table : Table := {}) : Option Block := do
  let kind (r : Ref) := do
    let b ← f.blocks[r.block]?
    let t ← if r.slot < b.params.size then b.params[r.slot]?
            else (b.ops[r.slot - b.params.size]?).map (·.code.result)
    flowKind t
  let live ← extra[i]?
  let positions := Std.HashMap.ofList (live.zipIdx b.params.size)
  let localSlot (r : Ref) : Option Nat :=
    if r.block == i then some (if r.slot < b.params.size then r.slot else r.slot + live.length)
    else positions[r]?
  let edge (e : MidIR.Edge) := do
    return Edge.mk e.dest (← (e.args ++ (← extra[e.dest]?)).mapM localSlot)
  let params := (← b.params.toList.mapM flowKind) ++ (← live.mapM kind)
  let ops ← b.ops.toList.mapM fun op => do translateOp op.code (← op.args.mapM localSlot) table
  let term : Option Exit := match b.term with
    | .ret _ r => Exit.ret <$> localSlot r
    | .jump e => Exit.jump <$> edge e
    | .branch r y n => do return .branch (← localSlot r) (← edge y) (← edge n)
    | .invoke .. | .fail _ => none
  return ⟨params, ops, ← term⟩

def translateFn (env : Indexed.Environment) (f : MidIR.Function .execution) (table : Table := {}) :
    Option Func := do
  guard (validFunction env f && pureTerminators f)
  let extra ← captures f
  guard (extra[0]? == some [])
  let blocks ← f.blocks.zipIdx.mapM fun (b,i) => translateBlock f extra b i table
  return ⟨← flowKind f.result, blocks⟩

/-- The declared primitives that the functions of a module apply. -/
def usedPrimitives (m : MidIR.Module .execution) : List Indexed.Core.NamedPrimitive :=
  let used : Std.HashSet Indexed.DeclId := m.functions.foldl (init := {}) fun used f =>
    f.blocks.foldl (init := used) fun used b => b.ops.foldl (init := used) fun used op =>
      match op.code with
      | .primitive declaration .. => used.insert declaration
      | _ => used
  m.primitives.filter fun named => used.contains named.id

/-- As in the evaluation of Core, the first declaration of an identifier counts. -/
def primitiveTable (used : List Indexed.Core.NamedPrimitive) : Table :=
  used.zipIdx.foldl (fun table (named, i) => table.insertIfNew named.id i) {}

def translate (m : MidIR.Module .execution) (header : TargetHeader)
    (outputs : Array (Nat × Option String) := #[]) : Option Code := do
  guard (m.functions.size ≤ maxSlots && validSymbols m)
  let used := usedPrimitives m
  let calls ← used.mapM (·.binding.erasedCall?)
  let c := Code.mk header (← m.functions.mapM (translateFn m.env · (primitiveTable used))) (← m.entry) outputs
    calls.toArray
  guard c.valid
  return c

/-- Diagnose the same shape bounds when translation fails before a model
can be run. The incoming slots include the computed live captures. -/
def sizeFailure? (m : MidIR.Module .execution) (outputs : Array (Nat × Option String)) :
    Option String := Id.run do
  if m.functions.size > maxSlots then return some s!"at most {maxSlots} functions"
  if outputs.foldl (fun n row => n + (row.2.getD "").utf8ByteSize) 0 > maxLabelBytes then
    return some s!"at most {maxLabelBytes} bytes of output labels"
  for f in m.functions do
    if f.blocks.size > maxSlots then return some s!"at most {maxSlots} blocks per function"
    unless validFunction m.env f && pureTerminators f do return none
    let some extra := captures f | return some s!"at most {Limits.elaborationWork} capture work units per function"
    let mut work := 0
    for (b,i) in f.blocks.toList.zipIdx do
      let count := b.params.size + (extra[i]?.getD []).length + b.ops.size
      if count > maxSlots then return some s!"at most {maxSlots} SSA slots per block"
      work := work + count
      let edgeWork (e : MidIR.Edge) := e.args.length + (extra[e.dest]?.getD []).length
      work := work + match b.term with
        | .jump e => edgeWork e
        | .branch _ a b => edgeWork a + edgeWork b
        | _ => 0
      if work > Limits.elaborationWork then return some s!"at most {Limits.elaborationWork} slot and edge work units per function"
  return none

end VastitasKernel.LLVM.ExactFlow
