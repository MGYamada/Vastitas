import VastitasKernel.MidIR.IR

set_option autoImplicit false

namespace VastitasKernel.MidIR
variable {p : Phase}

private def Block.slotType (b : Block p) (slot : Nat) : Option Ty :=
  if slot < b.params.size then b.params[slot]?
  else (b.ops[slot - b.params.size]?).map (·.code.result)

/-- No block performs a storage call or takes the first-error exit. The
backends for pure modules require this; a storage schedule has its own. -/
def pureTerminators {p : Phase} (f : Function p) : Bool :=
  f.blocks.all fun b => match b.term with
    | .invoke .. | .fail _ => false
    | .ret .. | .jump _ | .branch .. => true

/-- The target of a jump that does not go forward. -/
def Terminator.back? (t : Terminator) (i : Nat) : Option Nat :=
  match t with
  | .jump edge => if edge.dest ≤ i then some edge.dest else none
  | _ => none

def Block.back? (b : Block p) (i : Nat) : Option Nat := b.term.back? i

def Function.looping (f : Function p) : Bool :=
  f.blocks.toList.zipIdx.any fun (b,i) => (b.back? i).isSome

/-- The latch of each loop header: the one block that jumps back to it. The
entry is no header, the blocks from each header to its latch nest, and no
operation of a function with a loop has a storage effect. -/
def Function.latches (f : Function p) : Option (Array (Option Nat)) := do
  let mut latches := Array.replicate f.blocks.size none
  unless f.looping do return latches
  guard (pureTerminators f && f.blocks.all fun b => b.ops.all fun op => !(op.code matches .storage ..))
  for (b,i) in f.blocks.toList.zipIdx do
    if let some header := b.back? i then
      guard (0 < header && header < i && latches[header]? == some none)
      latches := latches.set! header (some i)
  let mut enclosing := []
  for i in [:f.blocks.size] do
    if let some latch := latches[i]?.join then
      guard (enclosing.head?.all (latch < ·))
      enclosing := latch :: enclosing
    if enclosing.head? == some i then enclosing := enclosing.tail
  return latches

/-- Control flow is structured. Block order is topological except for the
jump from the latch of a loop to its header. Each incoming forward edge
contributes its dominators; intersection prevents a definition on only one arm
from reaching a join. A header dominates every block up to its latch, so the
jump back changes no dominator. -/
def validFunction (env : Indexed.Environment) (f : Function p) : Bool := Id.run do
  let some entry := f.blocks[0]? | return false
  unless entry.params == f.params && f.result.valid env do return false
  let some latches := f.latches | return false
  let mut enclosing : List (Nat × Nat) := []
  let mut incoming : Array (Option (Std.HashSet Nat)) := Array.replicate f.blocks.size none
  incoming := incoming.set! 0 (some {})
  for h : i in [:f.blocks.size] do
    let block := f.blocks[i]
    let some dom := incoming[i]?.join | return false
    enclosing := enclosing.dropWhile (·.2 < i)
    unless enclosing.all (fun (header,_) => dom.contains header) do return false
    if let some latch := latches[i]?.join then enclosing := (i,latch) :: enclosing
    unless block.params.all (·.valid env) do return false
    let lookup (limit : Nat) (r : Ref) : Option Ty := do
      if r.block == i then guard (r.slot < limit) else guard (dom.contains r.block)
      (← f.blocks[r.block]?).slotType r.slot
    for j in [:block.ops.size] do
      let some op := block.ops[j]? | return false
      unless op.code.valid env && op.args.mapM (lookup (block.params.size + j)) == some op.code.operands do
        return false
    let read := lookup (block.params.size + block.ops.size)
    let edges ← match block.term with
      | .ret token value =>
        if token.block != i || read value != some f.result then return false
        pure []
      | .jump edge => pure [edge]
      | .branch condition yes no =>
        if read condition != some .bool || yes.dest == no.dest then return false
        pure [yes, no]
      | .invoke call normal failure =>
        if p != .execution || !call.valid || normal.dest == failure.dest then return false
        pure [normal, failure]
      | .fail token =>
        if p != .execution || token.block != i then return false
        pure []
    let nextDom := dom.insert i
    for edge in edges do
      let some target := f.blocks[edge.dest]? | return false
      unless (i < edge.dest || latches[edge.dest]?.join == some i) && edge.token.block == i &&
          edge.args.mapM read == some target.params.toList do return false
      if edge.dest ≤ i then continue
      let merged := match incoming[edge.dest]?.join with
        | none => nextDom
        | some earlier => earlier.inter nextDom
      incoming := incoming.set! edge.dest (some merged)
  return true

/-- The callee of a pullback runs no call: a pullback may name a later
function without forming a cycle. -/
def Function.leaf (f : Function p) : Bool :=
  f.blocks.all fun b => b.ops.all fun op => match op.code with
    | .call _ | .pullback .. => false
    | _ => true

/-- A primitive operation applies a declaration of the module, and its operand
and result types form a call of that declaration. -/
def Module.validPrimitive (m : Module p) (declaration : Indexed.DeclId) (operands : List Ty) (result : Ty) :
    Bool := Id.run do
  let some named := m.primitives.find? (·.id == declaration) | return false
  let some arguments := operands.mapM Ty.valueType? | return false
  let some output := result.valueType? | return false
  return Indexed.validPrimitiveCall m.env named.binding [] 0 arguments output

/-- Every Core symbol and specialization is unique. Distinct checked methods
can share the family FunctionId. Calls must match the full target, including
that family, its specialization key, and ABI. The generated backward function
of a reverse site is reached only through the pullback of that site, in the
function that holds it. It takes that function's specialization and runs no
call. Every primitive operation is a call of a declared primitive. -/
def validSymbols (m : Module p) : Bool := Id.run do
  if let some id := m.entry then
    let some main := m.functions[id]? | return false
    unless main.id.owner.name == "main" && main.id.owner.scope.path.isEmpty &&
        main.params.isEmpty && main.result == .int do return false
  -- The generated function of each pullback, with the specialization of its caller.
  let mut generated : Std.HashMap Nat Indexed.FunctionSource.Compiler.Key := {}
  for f in m.functions do
    for block in f.blocks do
      for op in block.ops do
        if let .pullback entry target := op.code then
          let some callee := m.functions[target.symbol]? | return false
          unless entry.caller == f.coreId && decide (callee.target = target) && callee.leaf &&
              !generated.contains target.symbol do return false
          generated := generated.insert target.symbol f.specialization
  let mut keys : Std.HashSet Indexed.FunctionSource.Compiler.Key := {}
  for (f, i) in m.functions.toList.zipIdx do
    unless f.coreId == i && (f.specialization.targets.all fun t => !t.isProbe) do return false
    match generated[i]? with
    | some key => unless f.specialization == key do return false
    | none =>
      if keys.contains f.specialization then return false
      keys := keys.insert f.specialization
    for block in f.blocks do
      for op in block.ops do
        match op.code with
        | .call target =>
          let some callee := m.functions[target.symbol]? | return false
          unless target.symbol < i && decide (callee.target = target) &&
              !generated.contains target.symbol do return false
        | .primitive declaration operands result =>
          unless m.validPrimitive declaration operands result do return false
        | _ => pure ()
  return true

/-- Module-wide validation in the module's phase: valid symbols, calls,
pullbacks and primitives, and every function valid against the module's
declarations. -/
def Module.valid (m : Module p) : Bool :=
  validSymbols m && m.functions.all (validFunction m.env)

def Op.execute (env : Indexed.Environment) (op : Op .optimization) : Option (Op .execution) := do
  return ⟨← op.code.execute env, op.args⟩

def Block.execute (env : Indexed.Environment) (b : Block .optimization) :
    Option (Block .execution) := do
  let ops ← b.ops.mapM (Op.execute env)
  return { b with ops }

def Function.execute (env : Indexed.Environment) (f : Function .optimization) :
    Option (Function .execution) := do
  guard (validFunction env f)
  let blocks ← f.blocks.mapM (Block.execute env)
  let out := { f with blocks : Function .execution }
  guard (validFunction env out)
  return out

def Module.execute (m : Module .optimization) : Option (Module .execution) := do
  guard (validSymbols m)
  let functions ← m.functions.mapM (Function.execute m.env)
  return { m with functions }

end VastitasKernel.MidIR
