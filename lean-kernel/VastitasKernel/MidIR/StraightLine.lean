import VastitasKernel.MidIR.Lower

set_option autoImplicit false

/-! A translation validator from a checked Core function to its one-block
optimization function (#752). It walks the Core body in evaluation order and
matches each instruction against the next one of the block, with operands
that name the SSA slots of earlier values. The data witness lists the SSA
slot of each let binding in binding order. Every instruction must also read
operands of its declared types, so the block has a value for every argument
list of the parameter types. The Oracle proves that, for every witness,
acceptance makes each value of the block a value of the Core function, and
that the block then refines the function on every argument list of its
parameter types. A function with calls matches each call against the target
that a resolver selects for the callee's Core symbol; the Oracle proves this
validator sound relative to the Core functions of those targets. -/
namespace VastitasKernel.MidIR.StraightLine
open Indexed

/-- The instructions still to match, the slot the next one defines and the
slots of the let bindings seen so far, last first. -/
structure State where
  ops : List (Op .optimization)
  next : Nat
  lets : List Nat

/-- Match the next instruction and return the slot it defines. -/
def expect (code : Opcode .optimization) (refs : List Nat) (s : State) : Option (Nat × State) :=
  match s.ops with
  | op :: rest =>
    if op = ⟨code, refs.map (⟨0, ·⟩)⟩ then some (s.next, ⟨rest, s.next + 1, s.lets⟩) else none
  | [] => none

mutual
/-- Return the slot of the term's value. Only straight-line terms match. A
call matches after its arguments, in order, as the call of the target that
`resolve` selects for its Core symbol. -/
def walk (resolve : Nat → Option CallTarget) (ctx : List (Nat × Nat)) : Core.Term → State → Option (Nat × State)
  | .natural n, s => expect (.natural n) [] s
  | .integer n, s => expect (.integer n) [] s
  | .boolean b, s => expect (.boolean b) [] s
  | .finiteTag sort tag, s => expect (.finiteTag sort tag) [] s
  | .finiteLookup site symbols, s => do expect (.lookupTag site) (← symbols.mapM fun x => ctx.lookup x) s
  | .variable x _, s => (ctx.lookup x).map (·, s)
  | .scope body, s => walk resolve ctx body s
  | .ascribe _ body, s => walk resolve ctx body s
  | .letE x rhs body, s => do
    let (r, s) ← walk resolve ctx rhs s
    walk resolve ((x, r) :: ctx) body ⟨s.ops, s.next, r :: s.lets⟩
  | .unary .not arg _, s => do
    let (a, s) ← walk resolve ctx arg s
    expect .boolNot [a] s
  | .unary .neg arg ann, s =>
    match IntLiteral.inspect (.unary .neg arg ann) with
    | some l => expect (.integer l.val.value) [] s
    | none => do
      let (a, s) ← walk resolve ctx arg s
      expect (.exactOp .neg) [a] s
  | .pair e l r, s => do
    let (a, s) ← walk resolve ctx l s
    let (b, s) ← walk resolve ctx r s
    expect (.exactOp (.pair e)) [a, b] s
  | .project e first arg, s => do
    let (a, s) ← walk resolve ctx arg s
    expect (.exactOp (.project e first)) [a] s
  | .natToInt arg, s => do
    let (a, s) ← walk resolve ctx arg s
    expect (.exactOp .natToInt) [a] s
  | .binary op l r _, s =>
    match ExactFold.literalComparison op l r with
    | some b => expect (.boolean b) [] s
    | none => do
      let code ← binaryCode op l.result.type r.result.type
      let (a, s) ← walk resolve ctx l s
      let (b, s) ← walk resolve ctx r s
      expect code [a, b] s
  | .call id arguments [] _, s => do
    let t ← resolve id
    let (refs, s) ← walkArgs resolve ctx arguments s
    expect (.call t) refs s
  | _, _ => none

/-- The slots of the arguments, in order. -/
def walkArgs (resolve : Nat → Option CallTarget) (ctx : List (Nat × Nat)) :
    List Core.Term → State → Option (List Nat × State)
  | [], s => some ([], s)
  | t :: ts, s => do
    let (a, s) ← walk resolve ctx t s
    let (as, s) ← walkArgs resolve ctx ts s
    return (a :: as, s)
end

/-- Opcodes with a value for every operand list of their declared types. A
finite lookup of a checked module has a complete table. A step on an
`IOError` or on a string is none of them: the validator has no value of these
types. -/
def total : Opcode .optimization → Bool
  | .exactOp (.fault _) | .exactOp .faultTag | .exactOp (.faultPart _) => false
  | .natural _ | .integer _ | .boolean _ | .exactOp _ | .boolNot | .boolAnd | .boolOr => true
  | .view _ _ _ none => true
  | .finiteTag .. | .lookupTag _ => true
  | .compare _ .nat | .compare _ .int => true
  | .compare k .bool | .compare k (.finite _) => k == .eq || k == .ne
  | _ => false

/-- A variable can retain the reference of a parameter through bindings and
scopes. The return type has no such reference. Calls have their own target
and object substitution. -/
def returned : Core.Term → Option Core.Result
  | .variable _ result => some result
  | .scope t | .letE _ _ t => returned t
  | .ascribe ty t => (returned t).map fun r => ⟨ty, r.reference⟩
  | _ => none

/-- Match precisely the view that hides the reference on return. The module
also checks the source type, its reference and refinement to the target. -/
def walkResult (resolve : Nat → Option CallTarget) (ctx : List (Nat × Nat)) (t : Core.Term)
    (result : Core.DataType) (s : State) : Option (Nat × State) :=
  match returned t, result with
  | some ⟨.object source, some ref⟩, .object target => do
    let (slot, s) ← walk resolve ctx t s
    expect (.view source (some ref) target none) [slot] s
  | _, _ => walk resolve ctx t s

/-- The let slots, in binding order, of a matched function whose calls name
the targets that `resolve` selects. -/
def matchedWith (resolve : Nat → Option CallTarget) (f : Core.Function) (g : Function .optimization) :
    Option (List Nat) := do
  let [b] := g.blocks.toList | none
  let .ret _ ⟨0, result⟩ := b.term | none
  guard (b.params == g.params && b.params.size == f.parameters.length)
  let ctx := f.parameters.zipIdx.map fun (p, i) => (p.symbol, i)
  let (slot, s) ← walkResult resolve ctx f.body f.returnType ⟨b.ops.toList, b.params.size, []⟩
  guard (slot == result && s.ops.isEmpty)
  return s.lets.reverse

/-- A function without parameters whose Int body folds to one literal. -/
def folded (f : Core.Function) (g : Function .optimization) : Bool :=
  f.parameters.isEmpty && g.params.isEmpty && match ExactFold.integer f.body with
    | some n => decide (g.blocks = #[(IntLiteral.integer n.val).block .optimization])
    | none => false

/-- The validator of a function whose calls name the targets that `resolve`
selects. The Oracle proves it sound relative to the Core functions of those
targets. -/
def validateWith (resolve : Nat → Option CallTarget) (f : Core.Function) (g : Function .optimization)
    (w : List Nat) : Bool :=
  decide (matchedWith resolve f g = some w) || (folded f g && w.isEmpty)

def witnessWith (resolve : Nat → Option CallTarget) (f : Core.Function) (g : Function .optimization) :
    List Nat :=
  (matchedWith resolve f g).getD []

/-! ## The straight functions of a linked module

A Core function is straight when its body lies in the fragment that `walk`
matches, with total instructions, and every callee is straight. The fragment
is a property of the checked Core alone. The levels are data: zero for any
other function, else more than the level of each callee. The check recomputes
every condition, and for each straight function it demands that the validator
accepts the optimization function. So a lowering that the validator does not
follow fails the build of the program. -/

/-- The unary operators that `walk` matches. The conversion of an integer of
a fixed width has a total instruction and no case of `walk`, so a function
with it is not straight. A step of an error type of one number has no
instruction and no case of `walk` either, and a step on an `IOError` or on a
string has no case of `walk`. -/
def walked : UnaryOp → Bool
  | .not | .neg => true
  | _ => false

mutual
/-- The terms that `walk` matches and whose instructions are total. -/
def simple : Core.Term → Bool
  | .natural _ | .integer _ | .boolean _ | .finiteTag .. | .finiteLookup .. | .variable .. => true
  | .scope body | .ascribe _ body | .natToInt body | .project _ _ body => simple body
  | .letE _ rhs body | .pair _ rhs body => simple rhs && simple body
  | .unary op arg ann => (op == .neg && (IntLiteral.inspect (.unary .neg arg ann)).isSome) ||
      walked op && total (unaryCode .optimization op arg.result.type) && simple arg
  | .binary op l r _ => (ExactFold.literalComparison op l r).isSome ||
      (binaryCode op l.result.type r.result.type).any total && simple l && simple r
  | .call _ arguments [] _ => simpleArgs arguments
  | _ => false

def simpleArgs : List Core.Term → Bool
  | [] => true
  | t :: ts => simple t && simpleArgs ts
end

/-- Every instruction reads slots of the first block, defined earlier, of its
declared operand types. It is total or a call that `callee` accepts. -/
def callsFrom (callee : CallTarget → Bool) (types : List Ty) : List (Op .optimization) → Bool
  | [] => true
  | op :: rest => (match op.code with | .call t => callee t | code => total code) && op.args.all (·.block == 0) &&
      op.args.map (fun r => types[r.slot]?) == op.code.operands.map some &&
      callsFrom callee (types ++ [op.code.result]) rest

/-- One block with typed instructions returns a value of the declared result. -/
def shaped (callee : CallTarget → Bool) (g : Function .optimization) : Bool :=
  match g.blocks.toList with
  | [b] => b.params == g.params && callsFrom callee b.params.toList b.ops.toList && match b.term with
    | .ret _ ⟨0, r⟩ => (b.params.toList ++ b.ops.toList.map (·.code.result))[r]? == some g.result
    | _ => false
  | _ => false

/-- The target of the optimization function of a Core symbol: `locals`
maps the original symbol of each local function to its index. -/
def resolver (locals : Std.HashMap Nat Nat) (originals : Array Nat) (opt : Module .optimization) (id : Nat) :
    Option CallTarget := do
  let i ← locals[id]?
  guard (originals[i]? == some id)
  return (← opt.functions[i]?).target

/-- The level of a Core symbol. -/
def levelOf (levels : Array Nat) (id : Nat) : Nat := (levels[id]?).getD 0

/-- The condition of the level of one function. `skip` is the symbol of an
entry with observed bindings, whose lowering is not the one of its body. -/
def levelAt (skip : Option Nat) (originals : Array Nat) (resolve : Nat → Option CallTarget) (levels : Array Nat)
    (id : Nat) (f : Core.Function) (g : Function .optimization) : Bool :=
  match levelOf levels id with
  | 0 => skip == some id || !(simple f.body && f.body.callIds.all (levelOf levels · != 0))
  | n + 1 => shaped (fun t => (originals[t.symbol]?).any fun c => levelOf levels c != 0 && levelOf levels c ≤ n) g &&
      validateWith resolve f g (witnessWith resolve f g)

/-- The condition of each level. `fs` holds each Core function at its symbol. -/
def leveled (fs : Array Core.Function) (skip : Option Nat) (originals : Array Nat) (opt : Module .optimization)
    (levels : Array Nat) : Bool :=
  let resolve := resolver (Std.HashMap.ofList originals.toList.zipIdx) originals opt
  opt.functions.toList.zipIdx.all fun (g, i) => match originals[i]? with
    | none => false
    | some id => (fs[id]?).any fun f => levelAt skip originals resolve levels id f g

/-- The levels of a module. Each function waits for its callees. -/
def levels (fs : Array Core.Function) (skip : Option Nat) (originals : Array Nat) : Array Nat := Id.run do
  let size := fs.size
  let mut waits : Array Nat := Array.replicate size 0
  let mut callers : Array (List Nat) := Array.replicate size []
  let mut ready : List Nat := []
  for id in originals do
    let some f := fs[id]? | continue
    unless skip != some id && simple f.body do continue
    let callees := f.body.callIds
    waits := waits.set! id callees.length
    for callee in callees do callers := callers.modify callee (id :: ·)
    if callees.isEmpty then ready := id :: ready
  let mut out : Array Nat := Array.replicate size 0
  let mut next : Array Nat := Array.replicate size 1
  for _ in [:size] do
    let id :: rest := ready | break
    ready := rest
    let level := next[id]!
    out := out.set! id level
    for caller in callers[id]! do
      next := next.modify caller (max · (level + 1))
      waits := waits.modify caller (· - 1)
      if waits[caller]! == 0 then ready := caller :: ready
  return out

/-- Levels that satisfy their conditions. -/
structure Levels (fs : Array Core.Function) (skip : Option Nat) (originals : Array Nat)
    (opt : Module .optimization) where
  of : Array Nat
  checked : leveled fs skip originals opt of = true

def Levels.compute (fs : Array Core.Function) (skip : Option Nat) (originals : Array Nat)
    (opt : Module .optimization) : Option (Levels fs skip originals opt) :=
  let found := levels fs skip originals
  if checked : leveled fs skip originals opt found = true then some ⟨found, checked⟩ else none

end VastitasKernel.MidIR.StraightLine
