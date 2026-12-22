import VastitasKernel.IndexedPrimitiveShapes
import VastitasKernel.IndexedPrimitiveValues
import VastitasKernel.IndexedRelativeAudit

set_option autoImplicit false

/-! One checked descriptor per indexed primitive (#622).

A `PrimitiveDescriptor` holds what the kernel derives for one bound primitive.
The registry (`IndexedPrimitiveRegistry`) builds one descriptor per
`PrimitiveBinding` constructor from the binding's own data; `IndexedPrimitives`
derives the binding validity contract, the operand association, result
inference, the operand count and whether a call allocates from it,
`IndexedCore` the argument hints, `IndexedSourceDiagnostics` the role table,
`IndexedSemantics` the two evaluators and `IndexedCodegen` the lowering of a
call and the literals a generated module shares. A binding's wire form comes
from its `PrimitiveFamily` in `IndexedPrimitiveFamilies`, which the decoder,
the resolver and `scripts/check_primitive_table.py` read; a binding without a family is
built by `resolveBody` or a stage pass.

The validity contract is a `Bool` that the checker runs together with the
`Prop` that the proofs use; the descriptor carries the proof that they agree,
so the two cannot drift apart. The association is a `Shape`, one datum for the
contract, the inference and the diagnostics. The evaluators match the operand
pattern of the shape and return `none` on any other pattern; a variadic entry
accepts any number of integer operands, and the checked operand count, not the
evaluator, fixes it. The logical evaluator builds the values of
`IndexedPrimitiveValues`, the erased one the runtime structures of generated
programs. The oracle states their obligations once,
for any descriptor (`VastitasOracle.IndexedPrimitiveSoundness`). The lowering
writes the generated Lean text of a call from its rendered operands, in the
vocabulary of `Lowering` (runtime names and exact literals of the checked
data, never source spellings), and rejects any other operand list; a variadic
entry renders any number of operands, and the checked operand count, not the
lowering, fixes it. The lowering reads the literals the module shares through
a `RenderContext` and names them; it writes a literal in place only when the
module does not share it. A descriptor grants no authority: the all-body
audits and the public acceptance path are unchanged. -/
namespace VastitasKernel.Indexed
open VastitasKernel.Indexed.Core.Semantics (Value PrimitiveRuntimeValue)

/-- A literal that a generated module declares once and that the lowering of a
call names instead of repeating. -/
inductive SharedLiteral where
  /-- The basis of a relative constant, declared as `basis_k` and named by
  every map over it. -/
  | basis (basis : List AlgebraRuntime.Poly)
  /-- The Gram matrix of a metric or its certified inverse, declared as
  `matrix_k` and named by every `flat` or `sharp` call that applies it. -/
  | matrix (matrix : SmoothRuntime.Matrix)
  /-- The map of a relative or smooth constant, declared as `map_k` and named
  by every call of a constant with that map. -/
  | map (map : AlgebraRuntime.Map)
  /-- The Jacobian table of `map`, declared as `jacobian_k` and named by every
  backward step along a map with that table. The literal holds the map, not
  the table, so that neither an entry nor a call computes the table: the
  context computes it once per map (`RenderContext.share`). -/
  | jacobian (map : AlgebraRuntime.Map)
  /-- The matrix `P` or the inverse `Q` of a frame (Stage 4), polynomials in
  the coordinates as rows, declared as `frame_k` and named by every frame call
  that reads it. -/
  | frame (matrix : PolyMatrix)
  /-- A polynomial that a spectral call reads (Stage 5): the element of a
  module action, or the localization `g` or the characteristic polynomial `χ`
  of a branch, declared as `poly_k` and named by every spectral call that
  reads it. -/
  | poly (polynomial : AlgebraRuntime.Poly)
  /-- A matrix of polynomials that a spectral call reads (Stage 5), as rows:
  the rows `H` of an endomorphism or the adjugate `adj(tI − H)` of a
  spectrum, declared as `rows_k` and named by every spectral call that reads
  it. -/
  | rows (matrix : PolyMatrix)
  deriving Repr, DecidableEq

/-- The kind of a shared literal, which begins its name. -/
def SharedLiteral.kind : SharedLiteral → String
  | .basis _ => "basis"
  | .matrix _ => "matrix"
  | .map _ => "map"
  | .jacobian _ => "jacobian"
  | .frame _ => "frame"
  | .poly _ => "poly"
  | .rows _ => "rows"

/-- What the lowering of a call reads from the whole module: the distinct
literals that the module declares once, and the Jacobian tables that it
computed for them. -/
structure RenderContext where
  literals : List SharedLiteral
  /-- The Jacobian table of each map whose table the module shares. Two maps
  may have one table; `literals` then holds the first of them. -/
  jacobians : List (AlgebraRuntime.Map × List (List AlgebraRuntime.Poly)) := []
  /-- The families of the module with the `frame_map` representation (Stage 4):
  `frame_equal` compares maps of these families and arrays of any other. -/
  frameMaps : List DeclId := []

/-- The Jacobian table of `map`: the one that the context holds, else the one
computed here. -/
def RenderContext.jacobian (ctx : RenderContext) (map : AlgebraRuntime.Map) : List (List AlgebraRuntime.Poly) :=
  (ctx.jacobians.lookup map).getD (SmoothRuntime.jacobian map)

/-- The literal whose declaration a literal names: for the Jacobian table of a
map, the table of the first map of the context with an equal table; for any
other literal, the literal. -/
def RenderContext.declared (ctx : RenderContext) : SharedLiteral → SharedLiteral
  | .jacobian map => .jacobian <| match ctx.jacobians.lookup map with
    | some table => ((ctx.jacobians.find? (·.2 == table)).map (·.1)).getD map
    | none => map
  | literal => literal

/-- The name of a literal that the module shares: its kind, then its position
among the shared literals of that kind. -/
def RenderContext.name? (ctx : RenderContext) (literal : SharedLiteral) : Option String :=
  let literal := ctx.declared literal
  ((ctx.literals.filter (·.kind == literal.kind)).idxOf? literal).map fun index => s!"{literal.kind}_{index}"

/-- The context of a module that shares the distinct `literals`. It computes
the Jacobian table of each listed map once, and it keeps one literal for the
maps with one table. -/
def RenderContext.share (literals : List SharedLiteral) : RenderContext :=
  let jacobians := literals.filterMap fun
    | .jacobian map => some (map, SmoothRuntime.jacobian map)
    | _ => none
  let ctx : RenderContext := { literals, jacobians }
  { ctx with literals := literals.filter fun literal => ctx.declared literal == literal }

/-! ## The text of generated programs

The runtime names and the exact literals of the checked data that the registry
entries and `IndexedCodegen` write. No source spelling is used. -/
namespace Lowering

def runtime (name : String) : String := "VastitasKernel.IndexedRuntime." ++ name
def algebra (name : String) : String := "VastitasKernel.AlgebraRuntime." ++ name
def smooth (name : String) : String := "VastitasKernel.SmoothRuntime." ++ name
def frame (name : String) : String := "VastitasKernel.FrameRuntime." ++ name
def spectral (name : String) : String := "VastitasKernel.SpectralRuntime." ++ name

/-- `(name arg₁ … argₙ)`. -/
def application (name : String) (args : List String) : String :=
  "(" ++ String.intercalate " " (name :: args) ++ ")"

/-- Exact rational literals of the checked map data; no source spelling is used. -/
def renderRat (value : Rat) : String := s!"(mkRat ({value.num} : Int) {value.den})"
def renderTerm (term : AlgebraRuntime.Term) : String :=
  s!"({algebra "Term.mk"} {term.monomial} {renderRat term.coefficient})"
def renderPoly (p : AlgebraRuntime.Poly) : String :=
  s!"([{String.intercalate ", " (p.map renderTerm)}] : {algebra "Poly"})"
def renderPolys (ps : List AlgebraRuntime.Poly) : String :=
  s!"([{String.intercalate ", " (ps.map renderPoly)}] : List {algebra "Poly"})"
/-- The Lean type of a shared literal. -/
def literalType : SharedLiteral → String
  | .basis _ => s!"List {algebra "Poly"}"
  | .matrix _ => smooth "Matrix"
  | .map _ => algebra "Map"
  | .jacobian _ => s!"List (List {algebra "Poly"})"
  | .frame _ => s!"List (List {algebra "Poly"})"
  | .poly _ => algebra "Poly"
  | .rows _ => s!"List (List {algebra "Poly"})"
/-- A literal in place, as the module writes it where it declares the literal:
a basis; a checked metric matrix, row by row, with exact rational entries; a
checked map, with its basis by name when the module shares the basis; a
Jacobian table, column by column, with exact rational coefficients; the
matrix or the inverse of a frame, row by row, with exact rational
coefficients; a polynomial of a spectral call, and a matrix of polynomials of
a spectral call row by row, with exact rational coefficients. -/
def literalValue (ctx : RenderContext) : SharedLiteral → String
  | .basis basis => renderPolys basis
  | .matrix matrix =>
    let rows := matrix.map fun row => s!"[{String.intercalate ", " (row.map renderRat)}]"
    s!"([{String.intercalate ", " rows}] : {smooth "Matrix"})"
  | .map map =>
    let basis := (ctx.name? (.basis map.basis)).getD (renderPolys map.basis)
    s!"({algebra "Map.mk"} {map.arity} {basis} {renderPolys map.images})"
  | .jacobian map =>
    s!"([{String.intercalate ", " ((ctx.jacobian map).map renderPolys)}] : List (List {algebra "Poly"}))"
  | .frame matrix => s!"([{String.intercalate ", " (matrix.map renderPolys)}] : List (List {algebra "Poly"}))"
  | .poly polynomial => renderPoly polynomial
  | .rows matrix => s!"([{String.intercalate ", " (matrix.map renderPolys)}] : List (List {algebra "Poly"}))"
/-- A literal at a call: by name when the module shares it, else in place. -/
def renderLiteral (ctx : RenderContext) (literal : SharedLiteral) : String :=
  (ctx.name? literal).getD (literalValue ctx literal)
/-- A checked metric matrix at a call. -/
def renderMatrix (ctx : RenderContext) (matrix : SmoothRuntime.Matrix) : String := renderLiteral ctx (.matrix matrix)
/-- A checked map at a call. -/
def renderMap (ctx : RenderContext) (map : AlgebraRuntime.Map) : String := renderLiteral ctx (.map map)
/-- The Jacobian table of a checked map at a call. -/
def renderJacobian (ctx : RenderContext) (map : AlgebraRuntime.Map) : String := renderLiteral ctx (.jacobian map)
/-- The matrix or the inverse of a checked frame at a call. -/
def renderFrame (ctx : RenderContext) (matrix : PolyMatrix) : String := renderLiteral ctx (.frame matrix)
/-- A polynomial of a checked spectral binding at a call. -/
def renderPolynomial (ctx : RenderContext) (polynomial : AlgebraRuntime.Poly) : String :=
  renderLiteral ctx (.poly polynomial)
/-- A matrix of polynomials of a checked spectral binding at a call. -/
def renderRows (ctx : RenderContext) (matrix : PolyMatrix) : String := renderLiteral ctx (.rows matrix)
/-- The lowering of a call whose rendered operands do not fit its entry. -/
def arityMismatch : Except String String := .error "closed primitive arity mismatch"

end Lowering

/-- The reverse passes that the kernel compiles into Core (#623). -/
inductive PassKind where
  /-- The pullback of a seed along a map at a point, with saved or recomputed
  forward values. Operands: map, point, seed. -/
  | pullback (mode : SmoothRuntime.PullbackMode)
  /-- The differential of a function to a line at a point: the pullback of the
  coordinate covector at the image. Operands: function, point. -/
  | differential
  /-- The reverse pass of a tape on a seed. Operands: tape, seed. -/
  | backward
  deriving Repr, Inhabited, DecidableEq

/-- The derivative rule of a primitive: what a call contributes when the
kernel compiles a reverse pass into Core (#623). The compilation reads these
rules only; it has no case per binding. -/
inductive ReverseRule where
  /-- The compilation does not open the call. A call of type `Smooth<X, Y>`
  with this rule is one opaque step of any reverse pass that reads it. The
  rule makes no claim about what the call computes: it may run a reverse pass
  itself, as the kernel's own `cotangentJacobian` step does, and the oracle's
  `ReverseSound` promises nothing for it. -/
  | none
  /-- The call is a declared map, with its exact data: one step whose backward
  evaluates the Jacobian table of `map`. -/
  | morphism (map : AlgebraRuntime.Map)
  /-- The call composes the maps at operand positions `after` and `before`:
  the forward runs `before` first, the backward runs `after` first. -/
  | chain (after before : Nat)
  /-- The call saves the forward values of a map at a point as a tape.
  Operands: map, point. -/
  | tape
  /-- The call is a reverse pass of kind `kind`, which the compilation
  replaces by generated forward and backward Core. -/
  | pass (kind : PassKind)
  deriving Repr, Inhabited, DecidableEq

structure PrimitiveDescriptor where
  /-- The operands, their agreements and the result type. -/
  shape : Shape
  /-- The binding contract as the proofs state it. -/
  validProp : Environment → Prop
  /-- The binding contract as the checker decides it. -/
  validBool : Environment → Bool
  /-- The two contracts agree; the registry entry proves it once. -/
  valid_iff : ∀ env, validBool env = true ↔ validProp env
  /-- Resolve these morphism references against the actual Core. -/
  references : List RelativeRef := []
  /-- The audit used in a declaration pass, with a proof it decides this
  very contract. The ordinary path does not consult or add to the memo. -/
  audit : RelativeMemo.Audit validBool := RelativeMemo.direct validBool
  /-- The logical evaluator: the value of a call on operand values of the Core
  semantics, or `none` when they do not match the shape's operand pattern. -/
  eval : Environment → List Value → Option Value
  /-- The erased evaluator: the same call on the runtime structures that
  generated programs link. -/
  evalRuntime : List PrimitiveRuntimeValue → Option PrimitiveRuntimeValue
  /-- The lowering: the generated Lean text of a call from the literals the
  module shares and the rendered operands, or an error on any other operand
  list. A variadic entry renders any number of operands; the checked operand
  count fixes it. -/
  render : RenderContext → List String → Except String String
  /-- The literals a generated module declares once for this entry; none
  unless the entry names them. The module declares the bases of all its
  primitives, and the matrices, maps and Jacobian tables of the primitives
  that its functions call (`Codegen.renderContext`). -/
  literals : List SharedLiteral := []
  /-- The derivative rule: what a call contributes to compiled reverse Core.
  Every entry states it; there is no default. -/
  reverse : ReverseRule

/-- A descriptor whose contract is one executable check; its calls share no
literal unless given. -/
def PrimitiveDescriptor.ofBool (shape : Shape) (check : Environment → Bool)
    (eval : Environment → List Value → Option Value)
    (evalRuntime : List PrimitiveRuntimeValue → Option PrimitiveRuntimeValue)
    (render : RenderContext → List String → Except String String)
    (reverse : ReverseRule)
    (literals : List SharedLiteral := [])
    (references : List RelativeRef := [])
    (audit : RelativeMemo.Audit check := RelativeMemo.direct check) : PrimitiveDescriptor where
  shape := shape
  validProp env := check env = true
  validBool := check
  valid_iff _ := Iff.rfl
  references := references
  audit := audit
  eval := eval
  evalRuntime := evalRuntime
  render := render
  literals := literals
  reverse := reverse

/-- The descriptor of an evidence binding: its contract is one executable
check, no call is well formed, none evaluates and none is lowered. -/
def PrimitiveDescriptor.evidence (check : Environment → Bool)
    (references : List RelativeRef := [])
    (audit : RelativeMemo.Audit check := RelativeMemo.direct check) : PrimitiveDescriptor :=
  .ofBool .uncallable check (fun _ _ => none) (fun _ => none) (fun _ _ => Lowering.arityMismatch) .none
    (references := references) (audit := audit)

/-- The distinct literals the entries share, in declaration order. -/
def PrimitiveDescriptor.sharedLiterals (entries : List PrimitiveDescriptor) : List SharedLiteral :=
  entries.foldl (fun found entry => entry.literals.foldl
    (fun found literal => if found.contains literal then found else found ++ [literal]) found) []

end VastitasKernel.Indexed
