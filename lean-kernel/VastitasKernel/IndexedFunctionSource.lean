import VastitasKernel.IndexedSource
import VastitasKernel.Surface

/-! Source syntax before Fn erasure. Data types reuse the indexed
annotation AST. Fn signatures retain source paths until their writing scope is known;
the public decoder (`IndexedBodyProtocol`) constructs this AST, then
`ResourceSource.Wire.check` composes its compiler with dispatch and authority
validation. This AST is not an
independent wire acceptance entry point. -/
namespace VastitasKernel.Indexed.FunctionSource

abbrev SignatureSyntax := Surface.TypeExpr Source.DataType
abbrev Signature := Surface.TypeExpr Core.DataType

def callableSourceData : Source.DataType → Bool
  | .pure .nat | .pure .int | .pure .bool | .pure .unit | .pure (.real _) | .pure (.complex _) | .finiteHom .. => true
  | _ => false

def callableCoreData : Core.DataType → Bool
  | .pure .nat | .pure .int | .pure .bool | .pure .unit | .pure (.real _) | .pure (.complex _) | .finite (.hom ..) => true
  | _ => false

inductive FnType where
  | data (type : Source.DataType)
  | function (signature : SignatureSyntax)
  deriving Repr, Inhabited

/-- A function-valued type contains an actual Fn shape, not an arbitrary data
annotation disguised by the outer constructor. -/
def FnType.Valid : FnType → Bool
  | .data _ => true
  | .function s => s.isFunction && s.allData callableSourceData && s.withinDepth Limits.typeNesting

def FnType.callable : FnType → Option SignatureSyntax
  | .data ty => if callableSourceData ty then some (.data ty) else none
  | .function signature => if (FnType.function signature).Valid then some signature else none

structure Param where
  name : String
  type : FnType
  span : Span := {}
  deriving Repr, Inhabited

/-- Static model and object parameters. The schema declaration determines
whether an unqualified model binder names a category or a Monad. -/
inductive StaticBinder where
  | canonical (name : String) (domain : Source.Path) (span : Span)
  | metricOn (name object : String) (span : Span)
  | nondegenerate (name metric : String) (cotangent tangent : Source.Path) (span : Span)
  | category (name : String) (schema : Source.Path) (span : Span)
  | object (name category : String) (span : Span)
  | monadObject (name monad : String) (span : Span)
  deriving Repr, Inhabited

def StaticBinder.nameSpan : StaticBinder → String × Span
  | .category n _ s | .object n _ s | .monadObject n _ s | .canonical n _ s
  | .metricOn n _ s | .nondegenerate n _ _ _ s => (n, s)

inductive StaticArguments where
  | ordered (indices : List Source.Path)
  | metric (metric evidence : Source.Path)
  deriving Repr, Inhabited

def StaticArguments.length : StaticArguments → Nat
  | .ordered indices => indices.length
  | .metric .. => 2

/-- The pattern of an arm of a `match`. -/
inductive Pattern where
  /-- A name for the value, or `_`. -/
  | bind (name : String) (span : Span)
  /-- `true` or `false` -/
  | boolean (value : Bool) (span : Span)
  /-- `None` -/
  | absent (span : Span)
  /-- `Some(p)` -/
  | present (payload : Pattern) (span : Span)
  /-- `Ok(p)` -/
  | success (payload : Pattern) (span : Span)
  /-- `Err(p)` -/
  | failure (payload : Pattern) (span : Span)
  /-- `IOError::Name`: a constructor of `IOError` without a part, by its name. -/
  | plainFault (name : String) (span : Span)
  /-- `IOError::Name(p)`: a constructor of `IOError` with its part. -/
  | fault (name : String) (payload : Pattern) (span : Span)
  deriving Repr, Inhabited

/-- A form of a vector that the grammar has beside a call. -/
inductive VectorForm where
  /-- `[a, b]`: the operands are the items. -/
  | literal
  /-- `v[i]`: the vector and the index. -/
  | index
  /-- `v.len()`: the vector. -/
  | length
  /-- `v.get(i)`: the vector and the index. -/
  | get
  deriving Repr, Inhabited, DecidableEq

/-- A form of a string that the grammar has beside a call. -/
inductive TextForm where
  /-- `"…"`: the literal with its two quotes, as the source spells it. It has
  no operand. -/
  | literal (spelling : String)
  /-- `s.byte_len()`: the string. -/
  | byteLength
  /-- `s.scalar_len()`: the string. -/
  | scalarLength
  /-- `s.is_boundary(i)`: the string and the byte offset. -/
  | boundary
  deriving Repr, Inhabited, DecidableEq

def Pattern.span : Pattern → Span
  | .bind _ span | .boolean _ span | .absent span | .present _ span | .success _ span | .failure _ span
  | .plainFault _ span | .fault _ _ span => span

/-- The names that a pattern binds, with their places. `_` binds nothing. -/
def Pattern.bindings : Pattern → List (String × Span)
  | .bind name span => if name == "_" then [] else [(name, span)]
  | .present payload _ | .success payload _ | .failure payload _ | .fault _ payload _ => payload.bindings
  | .boolean .. | .absent _ | .plainFault .. => []

def Pattern.names (pattern : Pattern) : List String := pattern.bindings.map (·.1)

def Pattern.nodes : Pattern → Nat
  | .present payload _ | .success payload _ | .failure payload _ | .fault _ payload _ => 1 + payload.nodes
  | .bind .. | .boolean .. | .absent _ | .plainFault .. => 1

mutual
  inductive Expr where
    | integer (value : String) (span : Span)
    /-- The text of a floating-point literal. -/
    | float (value : String) (span : Span)
    | boolean (value : Bool) (span : Span)
    | unit (span : Span)
    | variable (name : String) (span : Span)
    | functionValue (path : Source.Path) (span : Span)
    | call (callee : Source.Path) (arguments : List Expr) (span : Span)
    | finiteCall (callee : Source.Path) (indices : StaticArguments) (arguments : List Expr) (span : Span)
    | finiteLookup (table : Source.Path) (arguments : List Expr) (span : Span)
    | invoke (callee : Expr) (arguments : List Expr) (span : Span)
    | lambda (params : List Param) (result : FnType) (body : Block) (span : Span)
    | lifted (id : Nat) (span : Span) -- backend-only, rejected in source
    | unary (operator : String) (operand : Expr) (span : Span)
    | binary (operator : String) (left right : Expr) (span : Span)
    | branch (condition : Expr) (yes no : Block) (span : Span)
    | block (body : Block) (span : Span)
    | pack (type : Source.DataType) (witness : Expr) (fields : List Expr) (span : Span)
    /-- `loop { … }` whose value a `let`, an assignment or a block takes. -/
    | loopE (body : Block) (span : Span)
    /-- `match scrutinee { pattern => value, … }`: arm `i` has `patterns[i]`
    and `values[i]`. -/
    | matchE (scrutinee : Expr) (patterns : List Pattern) (values : List Expr) (span : Span)
    /-- A form of a vector, with its operands in the order of the text. -/
    | vector (form : VectorForm) (operands : List Expr) (span : Span)
    /-- A form of a string, with its operands in the order of the text. -/
    | text (form : TextForm) (operands : List Expr) (span : Span)
    /-- `operand?`: the value of `Ok`, or an early return of the function with
    the error. -/
    | propagate (operand : Expr) (span : Span)
    /-- A macro call `callee!(…)` as a request holds it: the tokens between the
    parentheses are no part of the tree. -/
    | macroCall (callee : Source.Path) (span : Span)
    /-- A macro call with the expression that the kernel reads for its
    expansion. No request holds this form: the kernel makes it from the tokens
    of the call. -/
    | expansion (callee : Source.Path) (value : Expr) (span : Span)
    deriving Repr, Inhabited
  inductive Stmt where
    | letE (name : String) (annotation : Option FnType) (value : Expr) (span : Span)
    | unpack (value : Expr) (witness : String) (fields : List String) (span : Span)
    /-- `let mut` -/
    | mutE (name : String) (annotation : Option FnType) (value : Expr) (span : Span)
    | assign (name : String) (value : Expr) (span : Span)
    | ifE (condition : Expr) (yes : Block) (no : Option Block) (span : Span)
    /-- `for name in first..last`, or `first..=last` -/
    | forE (name : String) (first last : Expr) (inclusive : Bool) (body : Block) (span : Span)
    | whileE (condition : Expr) (body : Block) (span : Span)
    | loopE (body : Block) (span : Span)
    | breakE (value : Option Expr) (span : Span)
    | continueE (span : Span)
    deriving Repr, Inhabited
  inductive Block where
    | mk (statements : List Stmt) (result : Expr) (span : Span)
    deriving Repr, Inhabited
end

/-- No source identifier can refer to the result of a standalone print. -/
def printBinding (name : String) (annotation : Option FnType) (span : Span) : Bool :=
  annotation.isNone && name == s!"$println_{span.start}"

/-- Synthetic Reader bindings live outside the alphabet of source identifiers.
The body checker and the independent source replay recognize the same let. -/
def divisionPolicyKey? (name : String) (annotation : Option FnType) (value : Expr)
    (header : Span) : Option Expr := do
  let .call callee [key] span := value | none
  guard (annotation.isNone && name == s!"$newmath_{header.start}" &&
    callee.path == ["newmath", "ask"] && span == header)
  return key

/-- The first let of a `float NativeFast { … }` block. It only marks the block:
the profile has one environment, so the let leaves nothing in Core. -/
def nativeFloat (name : String) (annotation : Option FnType) (value : Expr) (header : Span) : Option Source.Path := do
  let .call callee [] span := value | none
  guard (annotation.isNone && name == s!"$float_{header.start}" &&
    callee.path == ["float", "native_fast"] && span == header)
  return callee

/-- A statement scope uses a one-arm conditional. Its synthetic true
condition has exactly the span of the profile header. -/
def floatStatement (condition : Expr) (yes : Block) (no : Option Block) : Bool :=
  match condition, yes, no with
  | .boolean true span, .mk (.letE name ty value header :: _) _ _, none =>
    span == header && (nativeFloat name ty value header).isSome
  | _, _, _ => false

def Expr.span : Expr → Span
  | .integer _ span | .float _ span | .boolean _ span | .unit span | .variable _ span
  | .finiteCall _ _ _ span | .finiteLookup _ _ span | .functionValue _ span | .call _ _ span
  | .invoke _ _ span | .lambda _ _ _ span
  | .lifted _ span | .unary _ _ span | .binary _ _ _ span | .branch _ _ _ span
  | .block _ span | .pack _ _ _ span | .loopE _ span | .matchE _ _ _ span | .vector _ _ span
  | .text _ _ span | .propagate _ span | .macroCall _ span | .expansion _ _ span => span

def Stmt.span : Stmt → Span
  | .letE _ _ _ span | .unpack _ _ _ span | .mutE _ _ _ span | .assign _ _ span | .ifE _ _ _ span
  | .forE _ _ _ _ _ span | .whileE _ _ span | .loopE _ span | .breakE _ span | .continueE span => span

inductive Entry where
  | direct
  | pure
  | fromFn (stdout stderr : Option String)
  | callback (stdout stderr : Option String)
  | named
  | factory
  deriving Repr, Inhabited, BEq

def Entry.computation : Entry → Bool
  | .pure | .fromFn .. | .named | .factory => true
  | _ => false

structure ActionGroup where
  save : Option String
  continuations : List Source.Path
  deriving Repr, Inhabited

structure ActionPlan where
  groups : List ActionGroup := []
  effects : Option (List String) := none
  callbackResult : Option Core.PureType := none
  deriving Repr, Inhabited

def ActionPlan.steps (plan : ActionPlan) := plan.groups.flatMap (·.continuations)

def FnType.ioData : FnType → Bool
  | .data (.pure t) => match t with
    | .int | .nat | .unit | .bool | .pair .. => true
    | _ => false
  | _ => false

structure Function where
  name : String
  params : List Param
  result : FnType
  body : Block
  isPublic : Bool := false
  span : Span := {}
  finiteBinders : List StaticBinder := []
  /-- The data signature describes the values carried between actions.
  Only a direct function can be called through this signature. -/
  entry : Entry := .direct
  plan : ActionPlan := {}
  deriving Repr, Inhabited

def Function.stdio (f : Function) : Bool := f.entry != .direct

def Function.callable (function : Function) : Option SignatureSyntax := do
  guard (function.finiteBinders.isEmpty && !function.stdio)
  let parameters ← function.params.mapM (fun param => param.type.callable)
  let result ← function.result.callable
  return .function parameters result

def Function.higher (function : Function) : Bool :=
  function.params.any (fun param => match param.type with | .function _ => true | _ => false) ||
    match function.result with | .function _ => true | _ => false

/-- Only names, visibility and spans are consumed by namespace resolution.
The intentionally ill-typed placeholder cannot replace actual body checking. -/
def Function.namespaceHeader (function : Function) : Source.Function := {
  name := function.name, params := [], result := .pure .int,
  body := .mk [] (.unit function.span) function.span,
  isPublic := function.isPublic, span := function.span }

structure Module where
  module : Namespace.Module
  declarations : List Source.Declaration
  functions : List Function
  deriving Repr, Inhabited

structure Package where
  id : Namespace.PackageId
  dependencies : List Namespace.Dependency
  modules : List Module
  geometryCompat : Option (GeometryProfile Source.Path) := none
  deriving Repr, Inhabited

structure Program where
  file : String
  root : String
  packages : List Package
  extended : Bool := false
  editable : Bool := false
  authority : Bool := false
  deriving Repr, Inhabited

def Program.headers (program : Program) : Source.Program := {
  file := program.file, root := program.root,
  extended := program.extended, editable := program.editable, authority := program.authority,
  packages := program.packages.map fun pkg => {
    id := pkg.id, dependencies := pkg.dependencies, geometryCompat := pkg.geometryCompat,
    modules := pkg.modules.map fun m => {
      module := { m.module with
        hasFiniteCompose := m.functions.any (fun f => f.name == "compose" && !f.finiteBinders.isEmpty) },
      declarations := m.declarations,
      -- A finite callable forwarding method shares the represented method's
      -- namespace entry. Every method remains in finiteFunctions for checking.
      functions := m.functions.filterMap fun f =>
        if !f.finiteBinders.isEmpty && f.higher then none else some f.namespaceHeader } } }

private def Program.namedFunctions (program : Program) : List (DeclId × Function) :=
  program.packages.flatMap fun pkg => pkg.modules.flatMap fun m =>
    m.functions.map fun function => (⟨⟨pkg.id, m.module.path⟩, function.name⟩, function)

/-- Ordinary functions are lifted into executable definitions immediately.
Finite templates stay in the same namespace and are instantiated after type inference. -/
def Program.functions (program : Program) : List (DeclId × Function) :=
  program.namedFunctions.filter fun (_, f) => f.finiteBinders.isEmpty

def Program.finiteFunctions (program : Program) : List (DeclId × Function) :=
  program.namedFunctions.filter fun (_, f) => !f.finiteBinders.isEmpty

end VastitasKernel.Indexed.FunctionSource
