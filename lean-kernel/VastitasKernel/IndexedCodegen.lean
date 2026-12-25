import VastitasKernel.FiniteLookupLayout
import VastitasKernel.IndexedTypeAudit
import VastitasKernel.IndexedObservation

/-! Native lowering of the independently audited declaration-driven Core.
Generated modules import IndexedRuntime, and AlgebraRuntime, SmoothRuntime,
FrameRuntime or SpectralRuntime only when they use them. Names and representation choices come from numeric
positions and validated contracts, never source spellings. The text of a
primitive call comes from the registry entry of its binding
(`PrimitiveBinding.contract`), in the vocabulary of `Lowering`. The literals
a module declares once come from the same entries: the bases from the entries
of all its primitives, the matrices, maps and Jacobian tables from the entries
of the primitives that the generated functions call. The generated steps of
compiled reverse Core are primitives of the module, so their tables are among
them. A call names such a literal, so the size of a module does not grow by a
literal per call. -/
namespace VastitasKernel.Indexed.Core.Codegen
open Typing
open VastitasKernel.Indexed.Lowering (runtime algebra smooth frame spectral application literalType literalValue)

/-- Collect leaf references in deterministic evaluation order. -/
private def mentions (leaf : Term → List α) (term : Term) : List α :=
  leaf term ++ match term with
  | .primitive _ args _ | .call _ args _ _ => args.flatMap (mentions leaf)
  | .unary _ a _ | .project _ _ a | .natToInt a | .scope a | .ascribe _ a => mentions leaf a
  | .binary _ a b _ | .pair _ a b | .unpack _ _ a b | .letE _ a b => mentions leaf a ++ mentions leaf b
  | .branch c a b _ => mentions leaf c ++ mentions leaf a ++ mentions leaf b
  | .pack _ witness fields => mentions leaf witness ++ fields.flatMap (mentions leaf)
  | .region _ _ flow b => flow.terms.flatMap (mentions leaf) ++ mentions leaf b
  | .finiteTag .. | .finiteLookup .. | .natural _ | .integer _ | .boolean _ | .unit | .real .. | .variable .. => []
decreasing_by flow_decreasing

private def primitiveIds := mentions (fun term => match term with | .primitive id .. => [id] | _ => [])

private structure LookupNames where
  sites : Array FiniteLookup := #[]
  ids : Std.HashMap FiniteLookup Nat := {}

private def lookupNames (functions : List Function) : LookupNames := Id.run do
  let mut names : LookupNames := {}
  for f in functions do
    for site in mentions (fun term => match term with | .finiteLookup site _ => [site] | _ => []) f.body do
      unless names.ids.contains site do
        names := ⟨names.sites.push site, names.ids.insert site names.sites.size⟩
  return names

/-- What the lowering of a call reads from the module: the distinct literals
that the module declares once and every call names. The bases are those that
the entries of all its checked primitives share, in declaration order
(`basis_k`). The matrices, maps, Jacobian tables, frame matrices and the
polynomials and polynomial matrices of spectral calls are those that the
entries of the `called` primitives share, in declaration order (`matrix_k`,
`map_k`, `jacobian_k`, `frame_k`, `poly_k`, `rows_k`), so a primitive that no
generated function calls adds none. The context computes the Jacobian table of each such map once, and
lists the frame map families of the module, which `frame_equal` reads. -/
def renderContext (env : Declarations) (called : DeclId → Bool) : RenderContext :=
  let shared := fun (primitives : List NamedPrimitive) =>
    PrimitiveDescriptor.sharedLiterals (primitives.map fun entry => entry.binding.contract)
  let ctx := RenderContext.share ((shared env.primitives).filter (· matches .basis _) ++
    (shared (env.primitives.filter fun entry => called entry.id)).filter fun literal => !(literal matches .basis _))
  -- `frame_equal` lowers by the representation of its family (Stage 4).
  { ctx with frameMaps := env.indexed.filterMap fun entry => match entry.declaration with
      | .family family => if family.representation == .frameMap then some entry.id else none
      | _ => none }
private def variableName (symbol : Nat) : String := s!"v_{symbol}"
private def functionName (symbol : Nat) : String := s!"f_{symbol}"
private def packageName (index : Nat) : String := s!"Package_{index}"

private def packageCases (env : Declarations) : List (Application × PackageShape) :=
  env.packages.flatMap fun declaration => declaration.cases.map fun shape =>
    (⟨declaration.id, [.domain shape.witnessType.domain, .marker shape.witnessType.marker]⟩, shape)

private def renderType (env : Declarations) : DataType → Except String String
  | .finite _ => .ok "Nat"
  | .pure .nat => .ok "Nat"
  | .pure .int => .ok "Int"
  | .pure .bool => .ok "Bool"
  | .pure .unit => .ok "Unit"
  | .pure (.pair .nat) => .ok "(Prod Nat Nat)"
  | .pure (.pair .int) => .ok "(Prod Int Int)"
  | .pure (.real _) => .error "represented scalars have no generated Lean value"
  | .object _ => .ok (runtime "Object")
  | .indexed application => match lookup env.indexed application.family with
    | some (.family family) => .ok (match family.representation with
        | .token => "Unit" | .point => runtime "Point" | .morphism => runtime "Morphism"
        | .relative => algebra "Map" | .smooth => smooth "Program"
        | .fiber _ => s!"(Option {smooth "Fiber"})" | .tape => smooth "Tape"
        -- No value has a metric form, frame, reading or physical metric type,
        -- nor a free module, endomorphism, spectrum or branch type (Stage 5),
        -- nor a transition average, model, calibration, dataset or
        -- comparison type (Stage 6).
        | .metricForm | .frame | .reading | .physicalMetric
        | .freeModule | .endomorphism | .spectrum | .branch
        | .transitionAverage | .model | .calibration | .dataset | .comparison => "Unit"
        -- The coordinates of a vector or covector in a frame are a fiber.
        | .frameFiber _ => s!"(Option {smooth "Fiber"})"
        | .frameMap => frame "FrameMatrixValue")
    | _ => .error "indexed family missing from checked declarations"
  | .package application => do
      let some entry := (packageCases env).zipIdx.find? fun entry => entry.1.1 == application
        | throw "existential case missing from checked declarations"
      return packageName entry.2

/-- The lowering of a call is its registry entry's. -/
def renderPrimitive (ctx : RenderContext) (binding : PrimitiveBinding) (args : List String) :
    Except String String :=
  binding.contract.render ctx args

private def renderBinary (operator : BinaryOp) (left right : String) : String :=
  match operator with
  | .lt | .le | .gt | .ge => s!"(decide ({left} {operator.symbol} {right}))"
  | _ => s!"({left} {operator.symbol} {right})"

private def renderAddress : FiniteLookup.Layout → Nat → String × List String
  | .done, _ => ("0", [])
  | .axis width stride rest, i =>
    let (suffix, checks) := renderAddress rest (i + 1)
    (s!"(a{i} * {stride} + {suffix})", s!"a{i} < {width}" :: checks)

/-- A mixed-radix index addresses the Cartesian product in declaration order.
The generated data is shared between all uses of the same selected signature.
The bounds branch also covers impossible calls on a product with an empty factor. -/
private def renderTable (env : Declarations) (site : FiniteLookup) (id : Nat) : Except String String := do
  let some plan := site.plan? env.indexed | throw "invalid finite table specialization"
  let some results := plan.dense? | throw "invalid finite table ordinal layout"
  let widths := plan.domains.map List.length
  let params := widths.zipIdx.map fun (_, i) => s!" (a{i} : Nat)"
  let (index, checks) := renderAddress (.ofWidths widths) 0
  let data := s!"finite_data_{id}"
  let read := s!"(match {data}[{index}]? with | some result => result | none => unreachable!)"
  let body := if checks.isEmpty then read else s!"if {String.intercalate " && " checks} then {read} else unreachable!"
  return s!"def {data} : Array Nat := #[{String.intercalate ", " (results.map toString)}]\n" ++
    s!"def finite_table_{id}{String.join params} : Nat :=\n  {body}\n"

private def renderTerm (env : Declarations) (ctx : RenderContext) (lookups : LookupNames) : Term → Except String String
  | .finiteLookup site symbols => do
      let some id := lookups.ids[site]? | throw "missing finite table specialization"
      return application s!"finite_table_{id}" (symbols.map variableName)
  | .finiteTag id tag => do
      let some tags := FiniteSort.tags env.indexed id | throw "missing finite carrier"
      let some i := tags.idxOf? tag | throw "invalid finite tag"
      return s!"({i} : Nat)"
  | .natural value => .ok s!"({value} : Nat)"
  | .integer value => .ok s!"({value} : Int)"
  | .boolean value => .ok (if value then "true" else "false")
  | .unit => .ok "()"
  | .real .. => .error "represented scalars have no generated Lean value"
  | .variable symbol _ => .ok (variableName symbol)
  | .unary operator value _ => do
      let value ← renderTerm env ctx lookups value
      return match operator with | .neg => s!"(-{value})" | .not => s!"(!{value})"
  | .binary operator left right _ => do
      let a ← renderTerm env ctx lookups left
      let b ← renderTerm env ctx lookups right
      if operator == .div then
        match left.result.type, right.result.type with
        | .pure .nat, .pure .int => return application "Int.ediv" [application "Int.ofNat" [a], b]
        | .pure .int, .pure .nat => return application "Int.ediv" [a, application "Int.ofNat" [b]]
        | .pure .int, .pure .int => return application "Int.ediv" [a, b]
        | _, _ => pure ()
      return renderBinary operator a b
  | .pair _ first second => do
      return application "Prod.mk" [← renderTerm env ctx lookups first, ← renderTerm env ctx lookups second]
  | .project _ first value => do
      return application (if first then "Prod.fst" else "Prod.snd") [← renderTerm env ctx lookups value]
  | .natToInt value => do return application "Int.ofNat" [← renderTerm env ctx lookups value]
  | .ascribe _ value | .scope value => renderTerm env ctx lookups value
  | .primitive id arguments _ => do
      let some binding := env.primitive? id | throw "missing checked primitive declaration"
      renderPrimitive ctx binding (← arguments.mapM (renderTerm env ctx lookups))
  | .call id arguments _ _ => do
      return application (functionName id) (← arguments.mapM (renderTerm env ctx lookups))
  | .branch condition yes no _ => do
      return s!"(if {← renderTerm env ctx lookups condition} then {← renderTerm env ctx lookups yes} else {← renderTerm env ctx lookups no})"
  | .pack id witness fields => do
      let name ← renderType env (.package id)
      return application (name ++ ".mk") ((← renderTerm env ctx lookups witness) :: (← fields.mapM (renderTerm env ctx lookups)))
  | .unpack witnessSymbol fieldSymbols package body => do
      let name := s!"packed_{witnessSymbol}"
      let fields := fieldSymbols.zipIdx.map fun (symbol, index) =>
        s!"let {variableName symbol} := {name}.field_{index}; "
      return s!"(let {name} := {← renderTerm env ctx lookups package}; let {variableName witnessSymbol} := {name}.witness; " ++
        String.join fields ++ s!"{← renderTerm env ctx lookups body})"
  | .letE symbol value body => do
      return s!"(let {variableName symbol} := {← renderTerm env ctx lookups value}; {← renderTerm env ctx lookups body})"
  | .region .. => throw "a control-flow region has no generated Lean text"

private def renderPackage (env : Declarations) (shape : PackageShape) (index : Nat) : Except String String := do
  let fields ← (shape.instantiate (.local shape.witnessType 0)).zipIdx.mapM fun (field, index) => do
    return s!"  field_{index} : {← renderType env (.indexed field)}\n"
  return s!"structure {packageName index} where\n  witness : {runtime "Object"}\n" ++ String.join fields

private def renderFunction (env : Declarations) (ctx : RenderContext) (lookups : LookupNames) (function : Function) :
    Except String String := do
  let parameters ← function.parameters.mapM fun parameter => do
    return s!"({variableName parameter.symbol} : {← renderType env parameter.result.type})"
  let parameterText := if parameters.isEmpty then "" else " " ++ String.intercalate " " parameters
  return s!"def {functionName function.id}{parameterText} : {← renderType env function.returnType} :=\n  " ++
    (← renderTerm env ctx lookups function.body) ++ "\n"

/-- The functions that a library with the roots `roots` emits: the roots and
every function that they call, in module order. -/
def reachableFunctions (module : Module) (roots : List Nat) : List Function := Id.run do
  let mut reachable : Std.HashSet Nat := Std.HashSet.ofList roots
  for function in module.functions.reverse do
    if reachable.contains function.id then
      for callee in function.body.callIds do
        reachable := reachable.insert callee
  return module.functions.filter fun function => reachable.contains function.id

/-- The context that renders the functions `emitted` of `module`: the literals
that the primitives they call share. -/
def libraryContext (module : Module) (emitted : List Function) : RenderContext :=
  let called : Std.HashSet DeclId := Std.HashSet.ofList (emitted.flatMap fun function => primitiveIds function.body)
  renderContext module.declarations called.contains

/-- Recheck all declarations, bodies, identities and actual dependencies at the
last compiler boundary, including functions omitted by reachability lowering. -/
def generateLibrary {requireMain : Bool} (checked : Typing.CheckedModule requireMain)
    (roots : List Nat) : Except String String := do
  let module := checked.module
  match Typing.checkModule module requireMain with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  unless roots.all (fun id => module.functions.any (·.id == id)) do
    throw "native library root has no checked function"
  let packages ← (packageCases module.declarations).zipIdx.mapM fun (entry, index) =>
    renderPackage module.declarations entry.2 index
  let emitted := reachableFunctions module roots
  let ctx := libraryContext module emitted
  let lookups := lookupNames emitted
  let tables ← lookups.sites.toList.zipIdx.mapM fun (site, i) => renderTable module.declarations site i
  let functions ← emitted.mapM (renderFunction module.declarations ctx lookups)
  -- Each shared literal is declared once, under the name that its calls write.
  let declare := fun (literals : List SharedLiteral) => literals.filterMap fun literal =>
    (ctx.name? literal).map fun name => s!"def {name} : {literalType literal} :=\n  {literalValue ctx literal}\n"
  let (bases, calledLiterals) := ctx.literals.partition (· matches .basis _)
  let literalDefinitions := declare calledLiterals
  -- Only programs that use exact algebra, smooth programs, frame matrices or
  -- spectral observations import those runtimes.
  let texts := literalDefinitions ++ packages ++ tables ++ functions
  let usesAlgebra := texts.any fun text => (text.splitOn (algebra "")).length > 1
  let usesSmooth := texts.any fun text => (text.splitOn (smooth "")).length > 1
  let usesFrame := texts.any fun text => (text.splitOn (frame "")).length > 1
  let usesSpectral := texts.any fun text => (text.splitOn (spectral "")).length > 1
  let imports := "import VastitasKernel.IndexedRuntime\n" ++
    (if usesAlgebra then "import VastitasKernel.AlgebraRuntime\n" else "") ++
    (if usesSmooth then "import VastitasKernel.SmoothRuntime\n" else "") ++
    (if usesFrame then "import VastitasKernel.FrameRuntime\n" else "") ++
    (if usesSpectral then "import VastitasKernel.SpectralRuntime\n" else "")
  -- A map names its basis, so the bases come first.
  let basisDefinitions := if usesAlgebra then declare bases else []
  return imports ++ "\nset_option maxRecDepth 32768\n" ++
    "set_option maxHeartbeats 2000000\nset_option linter.unusedVariables false\n\n" ++
    "namespace VastitasGenerated\n\n" ++ String.intercalate "\n" (basisDefinitions ++ texts) ++
    "\nend VastitasGenerated\n"

def functionReference (id : Nat) : String := "VastitasGenerated." ++ functionName id

/-- The exit status of a native program: the `Int` result of its entry point
modulo 256, Euclidean as in C and POSIX, so 300 is 44 and −1 is 255 (#836). -/
def exitStatus (result : String) : String :=
  s!"(UInt32.ofNat (Int.toNat (Int.emod {result} 256)))"

/-- The text that `show!` writes for the value `value` of type `type` (#836):
`Int` and `Nat` in decimal, `Bool` as `true` or `false`, `Unit` as `()` and a
`Pair` as `(a, b)`. No other type has one. -/
def display : DataType → String → Option String
  | .pure .nat, value | .pure .int, value => some s!"(toString {value})"
  | .pure .bool, value => some s!"(if {value} then \"true\" else \"false\")"
  | .pure .unit, _ => some "\"()\""
  | .pure (.pair _), value =>
    some s!"(\"(\" ++ toString {value}.1 ++ \", \" ++ toString {value}.2 ++ \")\")"
  | _, _ => none

/-- The entry point of the native program for the checked function `main` of
`module`. It returns the exit status of the result of `main` and writes
nothing else (#836). With outputs, it binds the top-level statements of
the body of `main` in order, up to the last observed one, and writes each
observed value once, after binding it, as `label = value` with a line feed on
standard error, so that standard output stays the program's own (#840); then it
returns the exit status of the rest of the body. The
values are those of the pure library's terms: the entry point renders them
with the same context, inside the generated namespace. -/
def entryPoint (module : Module) (main : Nat) : List Output → Except String String
  | [] => .ok ("\ndef main : IO UInt32 :=\n  pure " ++ exitStatus (functionReference main) ++ "\n")
  | outputs@(_ :: _) => do
    let some function := module.functions.find? (·.id == main)
      | throw "observed entry point has no checked function"
    let .scope body := function.body | throw "observed entry point is not a block"
    let some (steps, rest) := Observation.statements (Output.extent (outputs.map (·.symbol)) body) body
      | throw "an output names no top-level statement of main"
    unless outputs.all fun output => steps.any fun step =>
        (match step with | .letE symbol _ => symbol == output.symbol | _ => false) do
      throw "an output inside a loop or an `if` has no generated Lean text"
    let env := module.declarations
    let emitted := reachableFunctions module [main]
    let ctx := libraryContext module emitted
    let lookups := lookupNames emitted
    let mut lines := ""
    for step in steps do
      match step with
      | .letE symbol value =>
        lines := lines ++ s!"  let {variableName symbol} := ({← renderTerm env ctx lookups value})\n"
        if let some output := outputs.find? (·.symbol == symbol) then
          let some text := display value.result.type (variableName symbol)
            | throw "an observed value cannot be displayed"
          if let some label := output.label then
            lines := lines ++ s!"  IO.eprintln ({label.quote} ++ \" = \" ++ {text})\n"
          else
            lines := lines ++ s!"  IO.println {text}\n"
      | .unpack witness fields package =>
        let name := s!"packed_{witness}"
        lines := lines ++ s!"  let {name} := ({← renderTerm env ctx lookups package})\n" ++
          s!"  let {variableName witness} := {name}.witness\n" ++
          String.join (fields.zipIdx.map fun (symbol, index) =>
            s!"  let {variableName symbol} := {name}.field_{index}\n")
      | .region .. => throw "a control-flow region has no generated Lean text"
    let result ← renderTerm env ctx lookups rest
    return "\nopen VastitasGenerated in\ndef main : IO UInt32 := do\n" ++ lines ++
      "  pure " ++ exitStatus ("(" ++ result ++ ")") ++ "\n"

/-- The native program of a checked module with an entry point: the library of
`main`, then the entry point with the outputs `outputs`. -/
def generate (checked : Typing.CheckedModule true) (outputs : List Output := []) :
    Except String String := do
  let some main := checked.module.main | throw "native compilation requires an entrypoint"
  let source ← generateLibrary checked [main]
  return source ++ (← entryPoint checked.module main outputs)

end VastitasKernel.Indexed.Core.Codegen
