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

/-- Opcodes with a value for every operand list of their declared types. -/
def total : Opcode .optimization → Bool
  | .natural _ | .integer _ | .boolean _ | .exactOp _ | .boolNot | .boolAnd | .boolOr => true
  | .compare _ .nat | .compare _ .int => true
  | _ => false

/-- Every instruction is total and reads slots of the first block, defined
earlier, of its declared operand types. `types` holds the type of each slot
defined so far. -/
def typedFrom (types : List Ty) : List (Op .optimization) → Bool
  | [] => true
  | op :: rest => total op.code && op.args.all (·.block == 0) &&
      op.args.map (fun r => types[r.slot]?) == op.code.operands.map some &&
      typedFrom (types ++ [op.code.result]) rest

def typed (b : Block .optimization) : Bool := typedFrom b.params.toList b.ops.toList

/-- The let slots, in binding order, of a matched function whose calls name
the targets that `resolve` selects. -/
def matchedWith (resolve : Nat → Option CallTarget) (f : Core.Function) (g : Function .optimization) :
    Option (List Nat) := do
  let [b] := g.blocks.toList | none
  let .ret _ ⟨0, result⟩ := b.term | none
  guard (b.params == g.params && b.params.size == f.parameters.length)
  let ctx := f.parameters.zipIdx.map fun (p, i) => (p.symbol, i)
  let (slot, s) ← walk resolve ctx f.body ⟨b.ops.toList, b.params.size, []⟩
  guard (slot == result && s.ops.isEmpty)
  return s.lets.reverse

/-- The let slots, in binding order, of a matched function without calls
whose instructions are typed. -/
def matched (f : Core.Function) (g : Function .optimization) : Option (List Nat) := do
  let [b] := g.blocks.toList | none
  guard (typed b)
  matchedWith (fun _ => none) f g

/-- A function without parameters whose Int body folds to one literal. -/
def folded (f : Core.Function) (g : Function .optimization) : Bool :=
  f.parameters.isEmpty && g.params.isEmpty && match ExactFold.integer f.body with
    | some n => decide (g.blocks = #[(IntLiteral.integer n.val).block .optimization])
    | none => false

def validate (f : Core.Function) (g : Function .optimization) (w : List Nat) : Bool :=
  decide (matched f g = some w) || (folded f g && w.isEmpty)

/-- The witness the kernel supplies. -/
def witness (f : Core.Function) (g : Function .optimization) : List Nat :=
  (matched f g).getD []

/-- The validator of a function whose calls name the targets that `resolve`
selects. The Oracle proves it sound relative to the Core functions of those
targets. -/
def validateWith (resolve : Nat → Option CallTarget) (f : Core.Function) (g : Function .optimization)
    (w : List Nat) : Bool :=
  decide (matchedWith resolve f g = some w) || (folded f g && w.isEmpty)

def witnessWith (resolve : Nat → Option CallTarget) (f : Core.Function) (g : Function .optimization) :
    List Nat :=
  (matchedWith resolve f g).getD []

end VastitasKernel.MidIR.StraightLine
