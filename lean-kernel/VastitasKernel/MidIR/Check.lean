import VastitasKernel.MidIR.IR

set_option autoImplicit false

namespace VastitasKernel.MidIR
variable {p : Phase}

def Block.slotType (b : Block p) (slot : Nat) : Option Ty :=
  if slot < b.params.size then b.params[slot]?
  else (b.ops[slot - b.params.size]?).map (·.code.result)

/-- The type of the parameter or the operation that a reference names. -/
def Function.typeOf (f : Function p) (r : Ref) : Option Ty := do (← f.blocks[r.block]?).slotType r.slot

/-- An edge passes one value of its type to each parameter of its destination. -/
def Function.passes (f : Function p) (e : Edge) : Bool :=
  (f.blocks[e.dest]?).any fun target => e.args.mapM f.typeOf == some target.params.toList

/-- An edge leads to the first-error exit of a storage call without an operation
before it. -/
def Function.stops (f : Function p) (e : Edge) : Bool :=
  e.args.isEmpty && (f.blocks[e.dest]?).any fun target =>
    target.params.isEmpty && target.ops.isEmpty && target.term matches .fail _ none

/-- Every operation, edge and return reads values of the types that it
declares, and an operation reads earlier values of its own block. A failed call
stops the function. Whether the other blocks ran before is a separate check. -/
def Function.typed (env : Indexed.Environment) (f : Function p) : Bool :=
  (f.blocks[0]?).any (·.params == f.params) && f.result.valid env && f.blocks.toList.zipIdx.all fun (b,i) =>
    b.params.all (·.valid env) &&
    b.ops.toList.zipIdx.all (fun (op,j) => op.code.valid env && op.args.mapM f.typeOf == some op.code.operands &&
      op.args.all fun r => r.block != i || r.slot < b.params.size + j) &&
    match b.term with
    | .ret _ value => f.typeOf value == some f.result
    | .jump edge => f.passes edge
    | .branch condition yes no => f.typeOf condition == some .bool && f.passes yes && f.passes no
    | .invoke site normal failure => site.reads.all (f.typeOf · == some .int) && f.passes normal && f.passes failure &&
      f.stops failure
    | .fail .. => true

/-- No block performs a storage call or takes the first-error exit. The
backends for pure modules require this; a storage schedule has its own. -/
def pureTerminators {p : Phase} (f : Function p) : Bool :=
  f.blocks.all fun b => match b.term with
    | .invoke .. | .fail .. => false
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
  guard (pureTerminators f && f.blocks.all fun b => b.ops.all fun op => !(op.code matches .storage .. | .shaped _))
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

/-- The brands of the object parameters, each with one parameter. The types of
the parameters and the result mention no other local object. -/
def Function.brands (f : Function p) : Option (List Nat) := do
  let references := f.params.toList.filterMap Ty.reference?
  guard ((f.result :: f.params.toList).all fun ty => ty.refs.all fun ref => decide (ref.Scoped references))
  let brands := references.filterMap Indexed.Core.Typing.localSerial
  guard brands.Nodup
  return brands

/-- The field of a package has the brand of a witness that was opened from the
same package value. -/
def Function.opens (f : Function p) (args : List Ref) : Bool :=
  match args with
  | [package, witness] => ((do
      let block ← f.blocks[witness.block]?
      guard (block.params.size ≤ witness.slot)
      block.ops[witness.slot - block.params.size]?) : Option (Op p)).any fun op =>
        op.code matches .packageWitness .. && op.args == [package]
  | _ => false

/-- Each terminator takes the effect token of its own block, so the effects of
a function have one order on every path. -/
def Function.threaded (f : Function p) : Bool :=
  f.blocks.toList.zipIdx.all fun (b, i) => b.term.tokens.all (·.block == i)

/-- The function is typed and its control flow is structured. Block order is topological except for the
jump from the latch of a loop to its header. Each incoming forward edge
contributes its dominators; intersection prevents a definition on only one arm
from reaching a join. A header dominates every block up to its latch, so the
jump back changes no dominator. At most one parameter or operation introduces
the brand of a local object, and no loop repeats that operation, so two values
whose types name one object belong to it. -/
def validFunction (env : Indexed.Environment) (f : Function p) : Bool := f.typed env && f.threaded && Id.run do
  let some latches := f.latches | return false
  let some parameters := f.brands | return false
  let mut brands := parameters
  let mut enclosing : List (Nat × Nat) := []
  let mut incoming : Array (Option (Std.HashSet Nat)) := Array.replicate f.blocks.size none
  incoming := incoming.set! 0 (some {})
  for h : i in [:f.blocks.size] do
    let block := f.blocks[i]
    let some dom := incoming[i]?.join | return false
    enclosing := enclosing.dropWhile (·.2 < i)
    unless enclosing.all (fun (header,_) => dom.contains header) do return false
    if let some latch := latches[i]?.join then enclosing := (i,latch) :: enclosing
    let defined (r : Ref) : Bool := r.block == i || dom.contains r.block
    for op in block.ops do
      unless op.args.all defined do return false
      if op.code matches .packageField .. then
        unless f.opens op.args do return false
      if let some brand := op.code.brand? then
        if !enclosing.isEmpty || brands.contains brand then return false
        brands := brand :: brands
    let passes : Bool := match block.term with
      | .ret _ value => defined value
      | .jump _ => true
      | .branch condition yes no => defined condition && yes.dest != no.dest
      | .invoke site normal failure =>
        p == .execution && site.valid && site.reads.all defined && normal.dest != failure.dest
      | .fail _ refusal => p == .execution || refusal.isSome
    unless passes do return false
    let nextDom := dom.insert i
    for edge in block.term.edges do
      unless (i < edge.dest || latches[edge.dest]?.join == some i) && edge.args.all defined do return false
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
    | .call _ | .callWith .. | .pullback .. => false
    | _ => true

/-- A primitive operation applies a declaration of the module, and its operand
and result types form a call of that declaration. `validFunction` checks that
the brand of a fresh result is new. -/
def Module.validPrimitive (m : Module p) (declaration : Indexed.DeclId) (operands : List Ty) (result : Ty) :
    Bool := Id.run do
  let some named := m.primitives.find? (·.id == declaration) | return false
  let some arguments := operands.mapM Ty.valueType? | return false
  let some output := result.valueType? | return false
  let brand := (result.reference?.bind Indexed.Core.Typing.localSerial).getD 0
  return Indexed.validPrimitiveCall m.env named.binding [] brand arguments output

/-- A package type names a declared case of its family. -/
def Module.declaresType (m : Module p) : Ty → Bool
  | .package application => (m.declarations.package? application).isSome
  | _ => true

/-- A package operation follows the declared case that its package type names:
a new package has the witness and the fields of the case, and an opened one
has their types over the opened witness. -/
def Module.validPackage (m : Module p) : Opcode p → Bool
  | .pack application type witness fields =>
    decide (Indexed.Core.Typing.PackageTyping m.declarations application ⟨.object type, some witness⟩
      (fields.map fun field => ⟨.indexed field, none⟩))
  | .packageWitness application type _ =>
    (m.declarations.package? application).any (·.witnessType == type)
  | .packageField application type brand index field =>
    (m.declarations.package? application).any fun shape => shape.witnessType == type &&
      (shape.instantiate (.local type brand))[index]? == some field
  | _ => true

/-- The function that an operation calls. -/
def Opcode.callee? : Opcode p → Option CallTarget
  | .call target | .callWith target _ | .pullback _ target => some target
  | _ => none

/-- Each call names the function at its symbol by its full target. -/
def Module.linked (m : Module p) : Bool :=
  m.functions.all fun f => f.blocks.all fun b => b.ops.all fun op =>
    op.code.callee?.all fun target => (m.functions[target.symbol]?).any fun callee => decide (callee.target = target)

/-- Every Core symbol and specialization is unique. Distinct checked methods
can share the family FunctionId. Calls must match the full target, including
that family, its specialization key, and ABI. The generated backward function
of a reverse site is reached only through the pullback of that site, in the
function that holds it. It takes that function's specialization and runs no
call. Every primitive operation is a call of a declared primitive, and every
package has a declared case. -/
def validSymbols (m : Module p) : Bool := m.linked && Id.run do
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
          unless entry.caller == f.coreId && callee.leaf && !generated.contains target.symbol do return false
          generated := generated.insert target.symbol f.specialization
  let mut keys : Std.HashSet Indexed.FunctionSource.Compiler.Key := {}
  for (f, i) in m.functions.toList.zipIdx do
    unless f.coreId == i && (f.specialization.targets.all fun t => !t.isProbe) &&
        m.declaresType f.result && f.params.all m.declaresType do return false
    match generated[i]? with
    | some key => unless f.specialization == key do return false
    | none =>
      if keys.contains f.specialization then return false
      keys := keys.insert f.specialization
    for block in f.blocks do
      for op in block.ops do
        match op.code with
        | .call target | .callWith target _ =>
          unless target.symbol < i && !generated.contains target.symbol do return false
        | .primitive declaration operands result =>
          unless m.validPrimitive declaration operands result do return false
        | .pack .. | .packageWitness .. | .packageField .. => unless m.validPackage op.code do return false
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
