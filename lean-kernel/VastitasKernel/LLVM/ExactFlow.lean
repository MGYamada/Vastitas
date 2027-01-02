import VastitasKernel.LLVM.ExactLibrary
import VastitasKernel.StorageNativeText
import VastitasKernel.MidIR.Check
import VastitasKernel.MidIR.Registry
import VastitasKernel.IndexedPrimitiveCalls
import VastitasKernel.FiniteLookupLayout
import VastitasKernel.OrderedDistinct

set_option autoImplicit false

/-! Boxed integer control flow with local SSA slots. Non-entry block arguments
are simultaneous phi results. A predecessor supplies both written block arguments
and any dominating values the successor still needs. A call of an indexed
primitive (#1018) names an entry of the module's table of runtime calls, and a
finite lookup names one of its finite tables. A finite value is its ordinal. An
object and a package are values of the runtime of the primitives.

The entry of a resource program can end a block with a call of the storage
runtime. The call takes the arena of the process and gives a status. The normal
edge needs a zero status, and the other edge leads to the first-error exit. An
extent of the run is an integer slot, which the call takes as a signed native
size. The tests before the call leave the function through an exit with the
reason of the refusal. -/
namespace VastitasKernel.LLVM.ExactFlow
open MidIR ExactLibrary StorageEffects
open Indexed (FiniteLookup)
open Indexed.Core.Semantics (PrimitiveCall)

/-- The size of each input of a finite lookup, and the output ordinal of each
tuple of input ordinals. The last input varies fastest. -/
structure FiniteTable where
  dims : List Nat
  rows : List Nat
  deriving DecidableEq

/-- The limits of a table. An index and every ordinal of its rows fit in an `i32`. -/
def FiniteTable.valid (t : FiniteTable) : Bool :=
  t.rows.length == t.dims.prod && t.rows.length ≤ 4096 && t.dims.all (· ≤ 4096) && t.rows.all (· < 4096) &&
    t.dims.length ≤ Indexed.FiniteTables.maxInputs

/-- One step on a string: a step of MidIR or one of the two equalities. -/
inductive TextStep where
  | bytes
  | scalars
  | boundary
  | equal
  | differ
  deriving DecidableEq, Repr

def TextStep.name : TextStep → String
  | .bytes => "text_bytes" | .scalars => "text_scalars" | .boundary => "text_boundary"
  | .equal => "text_eq" | .differ => "text_ne"

def TextStep.ofOp : TextOp → TextStep
  | .bytes => .bytes | .scalars => .scalars | .boundary => .boundary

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
  | transfer (scalar : Storage.Scalar) (slot : Nat) (source : Option Nat)
  | realCompare (format : BinaryFloat.Format) (op : Comparison) (a b : Nat)
  /-- An ordinal, equality of ordinals and a row of a finite table. -/
  | finite (ordinal : Nat)
  | finiteEq (a b : Nat)
  | finiteNe (a b : Nat)
  | lookup (table : Nat) (args : List Nat)
  /-- The same object under another type. -/
  | view (a : Nat)
  /-- An integer literal that only the process status observes. -/
  | status (value : Int)
  /-- A step on an option whose payload has this kind. Each step reads one slot. -/
  | option (payload : Kind) (step : OptionOp) (operand : Nat)
  /-- A step on a vector whose items have this type. -/
  | vec (element : VecElem) (step : VecOp) (operands : List Nat)
  /-- A step on a result whose value and error have these kinds. Each step reads one slot. -/
  | outcome (value error : Kind) (step : ResultOp) (operand : Nat)
  /-- A string literal. -/
  | string (value : String)
  /-- A step on a string. -/
  | text (step : TextStep) (operands : List Nat)
  deriving DecidableEq

structure Edge where
  dest : Nat
  args : List Nat
  deriving DecidableEq

/-- A call of the storage runtime. An extent of the run is the slot of an
integer. Each coefficient table is an index into the tables of the module, with
the flag of a uniform table. The places are the source of an `expect`. -/
structure StorageCall where
  target : Callee
  arguments : List (Argument Nat)
  diagonals : List (Nat × Bool) := []
  places : List SourcePlace := []
  deriving DecidableEq

/-- The place of the physical call with its coefficient tables. -/
def StorageCall.site (tables : Array (List UInt64)) (call : StorageCall) : Option (Site Nat) := do
  return ⟨call.target, call.arguments, ← call.diagonals.mapM fun (i,uniform) => (tables[i]?).map (⟨uniform,·⟩),
    call.places⟩

/-- The slots that a call reads. -/
def StorageCall.reads (call : StorageCall) : List Nat := call.arguments.filterMap (·.value?)

inductive Exit where
  | ret (slot : Nat)
  | jump (edge : Edge)
  | branch (cond : Nat) (yes no : Edge)
  | invoke (call : StorageCall) (normal failed : Edge)
  /-- The first-error exit of the entry, after a failed call or a refusal. -/
  | fail (refusal : Option Refusal := none)
  deriving DecidableEq

def Exit.edges : Exit → List Edge
  | .ret _ | .fail _ => [] | .jump e => [e] | .branch _ y n | .invoke _ y n => [y,n]

def Exit.call? : Exit → Option StorageCall
  | .invoke call .. => some call
  | _ => none

structure Block where
  params : List Kind
  ops : List Op
  exit : Exit
  deriving DecidableEq

structure Func where
  result : Kind
  blocks : Array Block
  /-- The source name of a function that a library exports. -/
  exported : Option String := none
  deriving DecidableEq

def Func.params (f : Func) := (f.blocks[0]?).map Block.params

/-- The storage calls of a function in the order of its blocks. -/
def Func.storageCalls (f : Func) : List StorageCall := f.blocks.toList.filterMap (·.exit.call?)

def Func.exchanges (f : Func) : Bool :=
  f.blocks.toList.any fun b => b.exit.call?.any (·.target == .exchange)

/-- A function with a storage call or a first-error exit takes the arena. -/
def Func.effects (f : Func) : Bool :=
  f.blocks.toList.any fun b => b.exit matches .invoke .. | .fail _

/-- What a caller reads of a function. -/
structure Signature where
  params : List Kind
  result : Kind
  deriving DecidableEq

def Func.signature (f : Func) : Signature := ⟨f.params.getD [], f.result⟩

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
  /-- The function that the process calls. A library has none. -/
  entry : Option Nat
  /-- The first phi of each listed entry block is borrowed by its output call.
  A string is a stderr label. No label selects stdout. -/
  outputs : Array (Nat × Option String)
  /-- The calls of the linked runtime that `Op.primitive` names. -/
  primitives : Array PrimitiveCall := #[]
  /-- The tables that `Op.lookup` names. -/
  tables : Array FiniteTable := #[]
  /-- The words of the coefficient tables that the storage calls name. -/
  diagonals : Array (List UInt64) := #[]
  deriving DecidableEq

/-- A function of the module jumps back to an earlier block. -/
def Code.looping (c : Code) : Bool := c.functions.any Func.looping

def cellKind : Storage.Scalar → Kind
  | .f32 => .real .binary32 | .f64 => .real .binary64
  | .complexF32 => .complex .binary32 | .complexF64 => .complex .binary64

def cellNames : List (String × Storage.Scalar) :=
  [("f32",.f32), ("f64",.f64), ("z32",.complexF32), ("z64",.complexF64)]

def cellName : Storage.Scalar → String
  | .f32 => "f32" | .f64 => "f64" | .complexF32 => "z32" | .complexF64 => "z64"

/-- The kind of the operand of a step on an option. `None` reads `()`. -/
def optionInput (payload : Kind) : OptionOp → Kind
  | .none => .unit
  | .some => payload
  | .isSome | .get => .option

/-- The kind of the operand of a step on a result. -/
def resultInput (value error : Kind) : ResultOp → Kind
  | .ok => value
  | .err => error
  | .isOk | .getOk | .getErr => .outcome

/-- The kind of the result of a step on a result. -/
def resultOutput (value error : Kind) : ResultOp → Kind
  | .ok | .err => .outcome
  | .isOk => .bool
  | .getOk => value
  | .getErr => error

/-- The kinds of the operands of a step on a vector. The vector without an
item reads `()`. An index is an `Int`. -/
def vecInputs (element : VecElem) : VecOp → List Kind
  | .new => [.unit]
  | .push => [.vec, Kind.ofElement element]
  | .len => [.vec]
  | .get => [.vec, .int]

/-- The kind of the result of a step on a vector. -/
def vecResult : VecOp → Kind
  | .new | .push => .vec
  | .len => .nat
  | .get => .option

/-- The kinds of the operands of a step on a string. A byte offset is an `Int`. -/
def textInputs : TextStep → List Kind
  | .bytes | .scalars => [.text]
  | .boundary => [.text, .int]
  | .equal | .differ => [.text, .text]

/-- The kind of the result of a step on a string. -/
def textResult : TextStep → Kind
  | .bytes | .scalars => .nat
  | .boundary | .equal | .differ => .bool

def Op.result (fs : Array Signature) : Op → Option Kind
  | .transfer s _ src => some (if src.isSome then .unit else cellKind s)
  | .unit => some .unit
  | .exact (.nat _) => some .nat | .exact (.int _) => some .int
  | .exact (.apply op _) => Kind.ofTy op.result
  | .invoke idx _ => (fs[idx]?).map Signature.result
  | .primitive _ _ result _ => some result
  | .realOp _ (.scalar .floor) _ => some .int
  | .realOp f .complex _ => some (.complex f)
  | .real f _ | .realOp f _ _ => some (.real f)
  | .finite _ | .lookup .. => some .finite
  | .view _ => some .indexed
  | .status _ => some .status
  | .option _ .none _ | .option _ .some _ => some .option
  | .option payload .get _ => some payload
  | .vec _ step _ => some (vecResult step)
  | .outcome value error step _ => some (resultOutput value error step)
  | .string _ => some .text
  | .text step _ => some (textResult step)
  | _ => some .bool

def realInputs (f : BinaryFloat.Format) : RealOp → List Kind
  | .scalar .ofInt => [.int]
  | .scalar (.component _) => [.complex f]
  | op => List.replicate op.arity (.real f)

theorem realInputs_length (f : BinaryFloat.Format) (op : RealOp) : (realInputs f op).length = op.arity := by
  cases op with
  | scalar k => cases k <;> rfl
  | _ => rfl

def Op.inputs (fs : Array Signature) (o : Op) : Option (List Nat × List Kind) := do
  match o with
  | .exact (.nat _) | .exact (.int _) | .boolean _ | .unit | .real .. | .finite _ | .status _ | .string _ =>
    return ([],[])
  | .realOp f op args => return (args, realInputs f op)
  | .transfer s _ src => return (src.toList, src.toList.map fun _ => cellKind s)
  | .realCompare f _ a b => return ([a,b],[.real f,.real f])
  | .exact (.apply op args) => return (args, ← op.operands.mapM Kind.ofTy)
  | .exact (.compare sort _ a b) =>
    let k ← Kind.ofTy (pairScalar sort)
    return ([a,b],[k,k])
  | .invoke i args => return (args, (← fs[i]?).params)
  | .boolNot a => return ([a],[.bool])
  | .boolAnd a b | .boolOr a b | .boolEq a b | .boolNe a b => return ([a,b],[.bool,.bool])
  | .primitive _ inputs _ args => return (args,inputs)
  | .finiteEq a b | .finiteNe a b => return ([a,b],[.finite,.finite])
  | .lookup _ args => return (args, args.map fun _ => .finite)
  | .view a => return ([a],[.indexed])
  | .option payload step a => return ([a], [optionInput payload step])
  | .vec element step args => return (args, vecInputs element step)
  | .outcome value error step a => return ([a], [resultInput value error step])
  | .text step args => return (args, textInputs step)

/-- The result kinds of a primitive, with the name of the runtime function. -/
def primitiveResults : List (Kind × String) :=
  [(.bool, "bool"), (.nat, "nat"), (.pair .int, "pair"), (.indexed, "indexed")]

/-- A runtime call passes numbers and indexed values. A literal has the width
of its format, and a carrier has at most 4096 tags. A lookup has one operand per input
of its table. -/
def Op.validPrimitive (count : Nat) (tables : Array FiniteTable) : Op → Bool
  | .transfer _ slot _ => slot < 100000
  | .real f bits => bits < 2 ^ f.width
  | .finite ordinal => ordinal < 4096
  | .lookup table args => tables[table]?.any (·.dims.length == args.length)
  | .primitive index inputs result _ =>
    index < count && inputs.all (· ∈ [.nat, .int, .indexed]) && (primitiveResults.lookup result).isSome
  | .option payload _ _ => payload.boxed
  | .outcome value error _ _ => value.boxed && error.boxed
  | _ => true

def Block.slotKinds (b : Block) (fs : Array Signature) : Option (Array Kind) := do
  return (b.params ++ (← b.ops.mapM (·.result fs))).toArray

def maxSlots := 4096
def maxLabelBytes := 4194304

/-- The blocks of one function. The storage checker bounds the schedule of a
resource entry to 4096 statements. A call ends one block, and a branch needs
three. An action on storage with run-time extents needs five: two tests, their
exits and its call. -/
def maxBlocks := 5 * maxSlots + 2

/-- Every block reads its own parameters only, so a jump back to a block after
the entry keeps each slot defined. Each such block has one latch. -/
def validFn (fs : Array Signature) (f : Func) : Bool := Id.run do
  unless 0 < f.blocks.size && f.blocks.size ≤ maxBlocks do return false
  let mut reached := #[true] ++ Array.replicate (f.blocks.size - 1) false
  let mut headers : List Nat := []
  let mut work := 0
  for (b,i) in f.blocks.toList.zipIdx do
    unless reached[i]? == some true && b.params.length + b.ops.length ≤ maxSlots do return false
    let some slots := b.slotKinds fs | return false
    for (op,dst) in b.ops.zipIdx b.params.length do
      let some (args,ps) := op.inputs fs | return false
      unless args.all (· < dst) && args.mapM (slots[·]?) == some ps do return false
    -- Unit and erased function values share an i32 representation. Calls
    -- still name their checked static target. Only source observations
    -- distinguish displayable Unit from a function value.
    match b.exit with
    | .ret r => unless slots[r]? == some f.result do return false
    | .branch cond yes no =>
      unless slots[cond]? == some .bool && yes.dest != no.dest do return false
    | .invoke call normal failed =>
      unless normal.dest != failed.dest && call.reads.all (slots[·]? == some .int) do return false
    | .jump _ | .fail _ => pure ()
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

/-- The functions that a function calls. -/
def Func.callees (f : Func) : List Nat :=
  f.blocks.toList.flatMap fun b => b.ops.filterMap fun | .invoke target _ => some target | _ => none

/-- No function reaches itself through calls. The pass takes a function once
all its callees are taken, and looks at each call twice. -/
def acyclic (calls : Array (List Nat)) : Bool := Id.run do
  let mut callers : Array (List Nat) := Array.replicate calls.size []
  let mut ready : List Nat := []
  for (targets,i) in calls.toList.zipIdx do
    if targets.isEmpty then ready := i :: ready
    for target in targets do
      unless target < calls.size do return false
      callers := callers.modify target (i :: ·)
  let mut waiting := calls.map List.length
  let mut taken := 0
  for _ in calls.toList do
    let i :: rest := ready | return false
    ready := rest
    taken := taken + 1
    for caller in callers[i]?.getD [] do
      let left := (waiting[caller]?.getD 0) - 1
      waiting := waiting.set! caller left
      if left == 0 then ready := caller :: ready
  return taken == calls.size

/-- Most modules put each callee before its callers. A generated reverse
function comes after the function that calls it. -/
def Code.callsEnd (c : Code) : Bool :=
  let calls := c.functions.toList.map Func.callees
  calls.zipIdx.all (fun (targets,i) => targets.all (· < i)) || acyclic calls.toArray

/-- The rows of all tables of a module. -/
def maxRows := 16384

-- A certificate evaluates these checks in the kernel, where a traversal of a
-- list costs less than one of an array.
def Code.signatures (c : Code) : Array Signature := (c.functions.toList.map Func.signature).toArray

/-- An edge leads to the first-error exit of a storage call without an operation
before it. -/
def Func.stops (f : Func) (e : Edge) : Bool := e.args.isEmpty && f.blocks[e.dest]? == some ⟨[], [], .fail none⟩

/-- Each operation and each storage call names an entry of the constant data
that it reads, and the arguments of a call have the ranges of its C function. A
failed call stops the function. -/
def Func.validData (count : Nat) (tables : Array FiniteTable) (diagonals : Array (List UInt64)) (f : Func) : Bool :=
  f.blocks.toList.all fun b => b.ops.all (·.validPrimitive count tables) &&
    match b.exit with
    | .invoke call _ failed => (call.site diagonals).any (·.valid) && f.stops failed
    | _ => true

/-- The checks of consecutive functions, given the signatures of all. -/
def validFunctions (signatures : Array Signature) (count : Nat) (tables : Array FiniteTable)
    (diagonals : Array (List UInt64)) (fs : List Func) : Bool :=
  fs.all fun f => f.validData count tables diagonals && validFn signatures f

/-- Each table of a module has the bounds of its function. The module bounds
the rows of all its tables. -/
def Code.validTables (c : Code) : Bool :=
  c.tables.size ≤ maxSlots && c.tables.toList.all (·.valid) &&
    c.tables.toList.foldl (fun total t => total + t.rows.length) 0 ≤ maxRows

/-- The name of an exported function is one line of a comment. -/
def validName (name : String) : Bool := name.toList.all fun c => 32 ≤ c.val

/-- The entry takes no argument, returns the process status and observes
bindings of its own blocks. -/
def Code.validEntry (c : Code) (entry : Nat) : Bool := Id.run do
  let some start := c.functions[entry]? | return false
  unless start.params == some [] && [.int, .status].contains start.result do return false
  let mut prior := 0
  let mut bytes := 0
  for (i,label) in c.outputs do
    let some b := start.blocks[i]? | return false
    bytes := bytes + (label.getD "").utf8ByteSize
    unless prior < i && !b.params.isEmpty &&
        !(b.params.head? matches some .indexed | some .finite | some .status | some (.complex _) | some .option |
          some .vec | some .outcome | some .fault | some .text) &&
        bytes ≤ maxLabelBytes do
      return false
    prior := i
  return true

def Block.usesTransfer (b : Block) : Bool :=
  b.ops.any (· matches .transfer ..) || b.exit.call?.any (·.target == .exchange)

/-- The temporary has one consumer per producer. A write is the last
operation before its call. A read can be entered only through the
successful edge of the preceding call, never from its failure edge.
Neither a branch nor another call can intervene. -/
def Func.exchangesMatch (f : Func) : Bool :=
  if !f.blocks.toList.any Block.usesTransfer then true else Id.run do
    let mut incoming := Array.replicate f.blocks.size 0
    for b in f.blocks do
      for e in b.exit.edges do incoming := incoming.modify e.dest (· + 1)
    let mut pending : Option Nat := none
    -- The proof worker must also reduce this check in the Lean kernel.
    let mut slots : List Nat := []
    for (b,i) in f.blocks.toList.zipIdx do
      let mut ops := b.ops
      if let some tag := pending then
        let .transfer s slot none :: rest := ops | return false
        unless incoming[i]? == some 1 && Storage.NativeText.scalar s == tag do return false
        slots := slot :: slots
        pending := none
        ops := rest
      if let .invoke call success _ := b.exit then
        if call.target == .exchange then
          let .constant mode :: .constant tag :: _ := call.arguments.reverse | return false
          if mode == 2 then
            unless success.dest == i+1 do return false
            pending := some tag
          else
            let .transfer s slot (some _) :: rest := ops.reverse | return false
            unless Storage.NativeText.scalar s == tag do return false
            slots := slot :: slots
            ops := rest
      if ops.any (· matches .transfer ..) then return false
    return pending.isNone && Ordered.distinct compare slots

/-- Only the entry has storage calls, and no function calls such an entry. The
bytes of the printed words stay within the bound of a module. -/
def Code.validStorage (c : Code) : Bool :=
  24 * (c.diagonals.toList.foldl (fun total words => total + words.length) 0) ≤ ExactLibrary.maxBytes &&
    c.functions.toList.zipIdx.all fun (f,i) => f.exchangesMatch && (!f.effects ||
      c.entry == some i && c.functions.toList.all fun caller => !caller.callees.contains i)

/-- The checks of a module without the bodies of its functions. A program has
an entry and exports no function. A library has no entry and no output. The
runtime reads the calls of the primitives back from the module. -/
def Code.validFrame (c : Code) : Bool :=
  c.validTables && c.validStorage && c.functions.size ≤ maxSlots &&
  (match c.entry with
    | some entry => c.validEntry entry && c.functions.toList.all (·.exported.isNone)
    | none => c.outputs.isEmpty && c.functions.toList.all (·.exported.all validName)) &&
  c.primitives.size ≤ maxSlots &&
  (c.primitives.toList.all fun call => PrimitiveCall.decode call.encode == some call) && c.callsEnd

def Code.valid (c : Code) : Bool :=
  c.validFrame && validFunctions c.signatures c.primitives.size c.tables c.diagonals c.functions.toList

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
      | .invoke site y n => (site.reads,[y,n]) | .fail .. => ([],[])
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
  guard (f.blocks.size ≤ maxBlocks)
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
  | .indexed _ | .object .. | .package _ => some .indexed
  | .finite _ => some .finite
  | .real f => some (.real f)
  | .complex f => some (.complex f)
  | .option payload => do
    -- The payload is an object of the exact runtime.
    guard (← flowKind payload).boxed
    return .option
  | .vec _ => some .vec
  | .result value error => do
    -- The value and the error are objects of the exact runtime.
    guard (← flowKind value).boxed
    guard (← flowKind error).boxed
    return .outcome
  | t => Kind.ofTy t

/-- The runtime call that builds or opens a package. -/
def packageCall? : Opcode .execution → Option PrimitiveCall
  | .pack .. => some .pack
  | .packageWitness .. => some .packageWitness
  | .packageField _ _ _ index _ => some (.packageField index)
  | _ => none

/-- The positions of the constant data of a module: the declared primitives and
the calls for packages in the table of runtime calls, and the finite lookups in
the list of finite tables. -/
structure Table where
  declared : Std.HashMap Indexed.DeclId Nat := {}
  packages : List (PrimitiveCall × Nat) := []
  lookups : List (FiniteLookup × Nat) := []
  /-- The coefficient tables of the storage calls, with their positions. -/
  diagonals : Array (List UInt64) := #[]
  diagonalIds : Std.HashMap (List UInt64) Nat := {}
  /-- Only the process status observes the integers of the function. -/
  status : Bool := false

/-- The kind of a type in a function that uses `table`. -/
def Table.kind (table : Table) (ty : MidIR.Ty) : Option Kind :=
  if table.status && ty == .int then some .status else flowKind ty

def translateOp (code : Opcode .execution) (refs : List Nat) (table : Table := {}) : Option Op := do
  match code, refs with
  | .unit, [] => return .unit
  | .natural n, [] => return .exact (.nat n)
  | .integer n, [] => return if table.status then .status n else .exact (.int n)
  | .exactOp op, args => return .exact (.apply op args)
  | .compare op .nat, [a,b] => return .exact (.compare .nat op a b)
  | .compare op .int, [a,b] => return .exact (.compare .int op a b)
  | .compare .eq .bool, [a,b] => return .boolEq a b
  | .compare .ne .bool, [a,b] => return .boolNe a b
  | .compare .eq .string, [a,b] => return .text .equal [a,b]
  | .compare .ne .string, [a,b] => return .text .differ [a,b]
  | .text value, [] => return .string value
  | .textOp step, args => do
    guard (args.length == (textInputs (.ofOp step)).length)
    return .text (.ofOp step) args
  | .real f bits, [] => return .real f bits
  | .realOp f op, args => return .realOp f op args
  | .optionOp payload step, [a] => do
    let kind ← flowKind payload
    guard kind.boxed
    return .option kind step a
  | .vecOp element step, args => do
    guard (args.length == (vecInputs element step).length)
    return .vec element step args
  | .resultOp value error step, [a] => do
    let value ← flowKind value
    let error ← flowKind error
    guard (value.boxed && error.boxed)
    return .outcome value error step a
  | .transfer s slot true, [] => return .transfer s slot none
  | .transfer s slot false, [src] => return .transfer s slot (some src)
  | .compare op (.real f), [a,b] => return .realCompare f op a b
  | .boolean b, [] => return .boolean b
  | .boolNot, [a] => return .boolNot a
  | .boolAnd, [a,b] => return .boolAnd a b
  | .boolOr, [a,b] => return .boolOr a b
  -- A generated reverse function and a function with objects are called as any other.
  | .call target, args | .callWith target _, args | .pullback _ target, args => return .invoke target.symbol args
  | .finiteOrdinal _ n, [] => return .finite n
  | .compare .eq (.finite _), [a,b] => return .finiteEq a b
  | .compare .ne (.finite _), [a,b] => return .finiteNe a b
  | .compare .eq .unit, [_,_] => return .boolean true
  | .compare .ne .unit, [_,_] => return .boolean false
  | .lookupOrdinal site, args => return .lookup (← table.lookups.lookup site) args
  | .view .., [a] => return .view a
  | .primitive declaration operands result, args =>
    return .primitive (← table.declared[declaration]?) (← operands.mapM flowKind) (← flowKind result) args
  | code@(.pack ..), args | code@(.packageWitness ..), args | code@(.packageField ..), args => do
    return .primitive (← table.packages.lookup (← packageCall? code)) (← code.operands.mapM flowKind)
      (← flowKind code.result) args
  | _, _ => none

/-- A storage call with the slots of its extents and the positions of its
coefficient tables. -/
def translateCall (table : Table) (slot : Ref → Option Nat) (site : Site Ref) : Option StorageCall := do
  let site ← site.mapM slot
  let diagonals ← site.diagonals.mapM fun d => (table.diagonalIds[d.entries]?).map (·,d.uniform)
  let result : StorageCall := ⟨site.target, site.arguments, diagonals, site.places⟩
  guard (result.site table.diagonals = some site)
  return result

def readKind : String → Option Kind
  | "Unit" => some .unit
  | "Indexed" => some .indexed
  | "Finite" => some .finite
  | "Status" => some .status
  | "Option" => some .option
  | "Vec" => some .vec
  | "Result" => some .outcome
  | "IOError" => some .fault
  | "String" => some .text
  | "F32<CC>" => some (.complex .binary32) | "F64<CC>" => some (.complex .binary64)
  | "F32<RR>" => some (.real .binary32) | "F64<RR>" => some (.real .binary64)
  | t => Kind.read t

/-- The slot of an SSA value in block `i`, which has `params` parameters of its
own and then `live` captured values at `positions`. -/
def slotOf (i params live : Nat) (positions : Std.HashMap Ref Nat) (r : Ref) : Option Nat :=
  if r.block == i then some (if r.slot < params then r.slot else r.slot + live) else positions[r]?

/-- Translate one SSA block with the dominating values required by its successors. -/
def translateBlock (f : MidIR.Function .execution) (extra : Array (List Ref))
    (b : MidIR.Block .execution) (i : Nat) (table : Table := {}) : Option Block := do
  let kind (r : Ref) := do table.kind (← f.typeOf r)
  let live ← extra[i]?
  let positions := Std.HashMap.ofList (live.zipIdx b.params.size)
  let localSlot := slotOf i b.params.size live.length positions
  let edge (e : MidIR.Edge) := do
    return Edge.mk e.dest (← (e.args ++ (← extra[e.dest]?)).mapM localSlot)
  let params := (← b.params.toList.mapM table.kind) ++ (← live.mapM kind)
  let ops ← b.ops.toList.mapM fun op => do translateOp op.code (← op.args.mapM localSlot) table
  let term : Option Exit := match b.term with
    | .ret _ r => Exit.ret <$> localSlot r
    | .jump e => Exit.jump <$> edge e
    | .branch r y n => do return .branch (← localSlot r) (← edge y) (← edge n)
    | .invoke site y n => do return .invoke (← translateCall table localSlot site) (← edge y) (← edge n)
    | .fail _ refusal => some (.fail refusal)
  return ⟨params, ops, ← term⟩

def translateFn (env : Indexed.Environment) (f : MidIR.Function .execution) (table : Table := {})
    (exported : Option String := none) : Option Func := do
  guard (validFunction env f)
  let extra ← captures f
  guard (extra[0]? == some [])
  let blocks ← f.blocks.zipIdx.mapM fun (b,i) => translateBlock f extra b i table
  return ⟨← table.kind f.result, blocks, exported⟩

/-- The declared primitives that the functions of a module apply. -/
def usedPrimitives (m : MidIR.Module .execution) : List Indexed.Core.NamedPrimitive :=
  let used : Std.HashSet Indexed.DeclId := m.functions.foldl (init := {}) fun used f =>
    f.blocks.foldl (init := used) fun used b => b.ops.foldl (init := used) fun used op =>
      match op.code with
      | .primitive declaration .. => used.insert declaration
      | _ => used
  m.primitives.filter fun named => used.contains named.id

/-- As in the evaluation of Core, the first declaration of an identifier counts. -/
def primitiveTable (used : List Indexed.Core.NamedPrimitive) : Std.HashMap Indexed.DeclId Nat :=
  used.zipIdx.foldl (fun table (named, i) => table.insertIfNew named.id i) {}

private def operations (m : MidIR.Module .execution) : List (Opcode .execution) :=
  m.functions.toList.flatMap fun f => f.blocks.toList.flatMap fun b => b.ops.toList.map (·.code)

/-- The distinct calls that build or open the packages of a module. -/
def packageCalls (m : MidIR.Module .execution) : List PrimitiveCall :=
  ((operations m).filterMap packageCall?).eraseDups

private def lookupUses (m : MidIR.Module .execution) : List FiniteLookup :=
  (operations m).filterMap fun | .lookupOrdinal site => some site | _ => none

/-- The distinct finite lookups of a module. -/
def lookupSites (m : MidIR.Module .execution) : List FiniteLookup := (lookupUses m).eraseDups

/-- The bounds that hold before the checker expands the rows of a table. -/
def lookupFailure? (m : MidIR.Module .execution) : Option String := Id.run do
  if (lookupUses m).length > maxSlots then return some s!"at most {maxSlots} finite table lookups"
  let mut rows := 0
  for site in lookupSites m do
    unless site.inputs.length ≤ Indexed.FiniteTables.maxInputs do return some s!"at most {Indexed.FiniteTables.maxInputs} finite table inputs"
    let some axes := site.inputs.mapM (Indexed.FiniteSort.tags m.env) | return some "invalid finite table axes"
    let dims := axes.map List.length
    unless dims.all (· ≤ 4096) && dims.prod ≤ 4096 do return some "at most 4096 finite table rows or tags per axis"
    rows := rows + dims.prod
  return if rows > maxRows then some s!"at most {maxRows} rows of finite tables" else none

/-- The rows of a checked finite lookup in the order of its input ordinals. -/
def finiteTable? (env : Indexed.Environment) (site : FiniteLookup) : Option FiniteTable := do
  let plan ← site.plan? env
  return ⟨plan.domains.map List.length, ← plan.dense?⟩

/-- The distinct coefficient tables of the storage calls, by first use. -/
def diagonalTables (m : MidIR.Module .execution) : Array (List UInt64) × Std.HashMap (List UInt64) Nat :=
  m.functions.foldl (init := (#[], {})) fun acc f => f.blocks.foldl (init := acc) fun acc b =>
    match b.term with
    | .invoke site .. => site.diagonals.foldl (init := acc) fun (tables, ids) d =>
        if ids.contains d.entries then (tables, ids) else (tables.push d.entries, ids.insert d.entries tables.size)
    | _ => acc

def Table.of (m : MidIR.Module .execution) : Table :=
  let used := usedPrimitives m
  let (diagonals, diagonalIds) := diagonalTables m
  {declared := primitiveTable used, packages := (packageCalls m).zipIdx used.length,
    lookups := (lookupSites m).zipIdx, diagonals, diagonalIds}

/-- An integer of the function is a literal that it returns: no operation and
no output reads one, and no other operation makes one. -/
def statusOnly (f : MidIR.Function .execution) (outputs : Array (Nat × Option String)) : Bool :=
  f.result == .int && (f.blocks.all fun b => b.ops.all fun op =>
    !op.code.operands.contains .int && (op.code matches .integer _ || op.code.result != .int)) &&
  outputs.all fun (i,_) => (f.blocks[i]?).all fun b => b.params[0]? != some .int

/-- The table for one function of a module. The process status of an entry
that only returns literals needs no boxed integer. -/
def Table.for (table : Table) (m : MidIR.Module .execution) (outputs : Array (Nat × Option String))
    (f : MidIR.Function .execution) : Table :=
  {table with status := m.entry == some f.coreId && statusOnly f outputs &&
    m.functions.all fun g => g.blocks.all fun b => b.ops.all fun op => op.code.callee?.all (·.symbol != f.target.symbol)}

/-- Translate a module. `names` has the source name of each function that a
library exports, at the index of the function. -/
def translate (m : MidIR.Module .execution) (header : TargetHeader)
    (outputs : Array (Nat × Option String) := #[]) (names : Array (Option String) := #[]) : Option Code := do
  guard (m.functions.size ≤ maxSlots && validSymbols m)
  guard (lookupFailure? m).isNone
  let calls ← (usedPrimitives m).mapM (·.binding.erasedCall?)
  let tables ← (lookupSites m).mapM (finiteTable? m.env)
  let table := Table.of m
  let functions ← m.functions.mapM fun f => translateFn m.env f (table.for m outputs f) names[f.coreId]?.join
  let c := Code.mk header functions m.entry outputs (calls ++ packageCalls m).toArray tables.toArray
    table.diagonals
  guard c.valid
  return c

/-- Diagnose the same shape bounds when translation fails before a model
can be run. The incoming slots include the computed live captures. -/
def sizeFailure? (m : MidIR.Module .execution) (outputs : Array (Nat × Option String)) :
    Option String := Id.run do
  if m.functions.size > maxSlots then return some s!"at most {maxSlots} functions"
  if outputs.foldl (fun n row => n + (row.2.getD "").utf8ByteSize) 0 > maxLabelBytes then
    return some s!"at most {maxLabelBytes} bytes of output labels"
  if let some why := lookupFailure? m then return some why
  for f in m.functions do
    if f.blocks.size > maxBlocks then return some s!"at most {maxBlocks} blocks per function"
    unless validFunction m.env f do return none
    let some extra := captures f | return some s!"at most {Limits.elaborationWork} capture work units per function"
    let mut work := 0
    for (b,i) in f.blocks.toList.zipIdx do
      let count := b.params.size + (extra[i]?.getD []).length + b.ops.size
      if count > maxSlots then return some s!"at most {maxSlots} SSA slots per block"
      work := work + count
      let edgeWork (e : MidIR.Edge) := e.args.length + (extra[e.dest]?.getD []).length
      work := work + match b.term with
        | .jump e => edgeWork e
        | .branch _ a b | .invoke _ a b => edgeWork a + edgeWork b
        | .ret .. | .fail .. => 0
      if work > Limits.elaborationWork then return some s!"at most {Limits.elaborationWork} slot and edge work units per function"
  return none

end VastitasKernel.LLVM.ExactFlow
