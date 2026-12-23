import VastitasKernel.FiniteFunctionTemplate
import VastitasKernel.FiniteProjection
import VastitasKernel.IndexedFunctionScope

set_option autoImplicit false

/-! Symbolic checking of a finite function over a canonical smooth affine
object (#626). Fixed endpoints, families and primitives resolve in the
definition's scope. Only the object parameter and the two optional metric
selectors vary at a call. All bodies are checked before discovering keys. -/
namespace VastitasKernel.Indexed.FunctionSource.CanonicalTemplate

open Source (ResolveM resolveId)

private structure Context where
  index : Namespace.Indexed
  scope : Namespace.Scope
  declarations : Core.Declarations
  object : String
  domain : DeclId
  names : List String
  projection : Option (String × DeclId × DeclId)

private abbrev Locals := Std.HashMap String (Nat × TemplateType)
private abbrev Typed := TemplateType × TemplateExpr

private def oneIndex (env : Environment) (family domain : DeclId) (repr : FamilyRepresentation) : Bool :=
  match lookup env family with
  | some (.family f) => f.representation == repr && f.parameters == [.object domain]
  | _ => false

private def binders (index : Namespace.Indexed) (env : Core.Declarations) (scope : Namespace.Scope)
    (source : List StaticBinder) (span : Span) : ResolveM (Context × List IndexParam) := do
  let .canonical name domainPath _ :: rest := source
    | Namespace.problem span "E_TYPE" "expected a canonical object parameter"
  let mut names := []
  for b in source do
    let (n, loc) := b.nameSpan
    let _ ← Namespace.binder index scope n loc
    if names.contains n then Namespace.problem loc "E_DUPLICATE" "duplicate static parameter"
    names := n :: names
  let sourceDomain ← resolveId index scope domainPath
  let members := domain env.indexed sourceDomain
  unless !members.isEmpty && members.all (smoothImplementation env.indexed) do
    Namespace.problem domainPath.span "E_TYPE" "a canonical parameter requires a smooth affine domain"
  let ctx : Context := ⟨index, scope, env, name, sourceDomain, names, none⟩
  if rest.isEmpty then return (ctx, [.canonical sourceDomain])
  let [.metricOn metric object _, .nondegenerate evidence owner cotangent tangent _] := rest
    | Namespace.problem span "E_TYPE" "expected a metric and its nondegenerate evidence"
  unless object == name && owner == metric do
    Namespace.problem span "E_TYPE" "the metric and evidence must reference their preceding parameters"
  let c ← resolveId index scope cotangent
  let t ← resolveId index scope tangent
  unless oneIndex env.indexed c sourceDomain (.fiber .cotangent) do
    Namespace.problem cotangent.span "E_TYPE" "expected a cotangent family over the canonical object domain"
  unless oneIndex env.indexed t sourceDomain (.fiber .tangent) do
    Namespace.problem tangent.span "E_TYPE" "expected a tangent family over the canonical object domain"
  return ({ctx with projection := some (evidence, c, t)},
    [.canonical sourceDomain, .metric sourceDomain, .nondegenerate c t])

private def annotation (ctx : Context) (type : FnType) (span : Span) : ResolveM TemplateType := do
  let .data (.application path args) := type
    | Namespace.problem span "E_TYPE" "expected a smooth map or a tangent or cotangent fiber"
  let id ← resolveId ctx.index ctx.scope path
  let env := ctx.declarations.indexed
  let some (.family f) := lookup env id | Namespace.problem path.span "E_TYPE" "expected an indexed family"
  unless (f.representation matches .smooth | .fiber _) && args.length == f.parameters.length do
    Namespace.problem path.span "E_TYPE" "expected a smooth map or fiber with its declared object indices"
  let indices ← (f.parameters.zip args).mapM fun pair => do
    let (.object domain, .name arg) := pair
      | Namespace.problem path.span "E_TYPE" "expected a declared object or the canonical parameter"
    if arg.path == [ctx.object] then
      unless domain == ctx.domain do Namespace.problem arg.span "E_TYPE" "canonical object domain mismatch"
      return SmoothIndex.parameter
    let owner ← resolveId ctx.index ctx.scope arg
    unless FiniteTemplate.objectIn env domain owner do
      Namespace.problem arg.span "E_TYPE" "the fixed endpoint is outside the smooth object domain"
    return .fixed owner
  return .indexed id indices

private def bind (ctx : Context) (locals : Locals) (name : String) (span : Span) : ResolveM Unit := do
  let _ ← Namespace.binder ctx.index ctx.scope name span
  if ctx.names.contains name || locals.contains name then
    Namespace.problem span "E_DUPLICATE" "a binding cannot shadow a static parameter, argument or local"

private def expression : Nat → Context → Locals → Expr → ResolveM Typed
  | 0, _, _, e => Namespace.problem e.span "E_LIMIT" "canonical function exceeds the body checking limit"
  | fuel + 1, ctx, locals, e => do
    match e with
    | .variable name pos =>
      let some (slot, type) := locals[name]?
        | Namespace.problem pos "E_TYPE" "expected a value parameter or local"
      return (type, .variable slot)
    | .call path args pos =>
      if let some (evidence, c, t) := ctx.projection then
        if path.path == [evidence, "sharp"] then
          let [arg] := args | Namespace.problem pos "E_ARITY" "sharp takes one cotangent"
          let (input, value) ← expression fuel ctx locals arg
          unless input == .indexed c [.parameter] do
            Namespace.problem arg.span "E_ENDPOINT" "sharp needs a cotangent over the metric's object"
          return (.indexed t [.parameter], .sharp c t value)
      let id ← resolveId ctx.index ctx.scope path
      let some (.differential smooth cotangent line) := ctx.declarations.primitive? id
        | Namespace.problem path.span "E_TYPE" "expected a declared differential or the evidence's sharp projection"
      let [phi, point] := args | Namespace.problem pos "E_ARITY" "the differential takes a map and a point"
      let (mapType, h) ← expression fuel ctx locals phi
      let (pointType, x) ← expression fuel ctx locals point
      let .indexed family [.fixed pt, .parameter] := pointType
        | Namespace.problem point.span "E_ENDPOINT" "expected a point of the canonical object"
      unless family == smooth && smoothDimension? ctx.declarations.indexed pt == some 0 &&
          mapType == .indexed smooth [.parameter, .fixed line] &&
          oneIndex ctx.declarations.indexed cotangent ctx.domain (.fiber .cotangent) do
        Namespace.problem pos "E_ENDPOINT" "the differential requires a map to its line and a point of its source"
      let result := TemplateType.indexed cotangent [.parameter]
      return (result, .binaryPrimitive id result h x)
    | _ => Namespace.problem e.span "E_TYPE" "unsupported expression in a canonical object function"

private def body (ctx : Context) (params : Locals) (block : Block) : ResolveM Typed := do
  let .mk statements last span := block
  if statements.length + 1 > Limits.bodyChecking || statements.length > Limits.generatedLets then
    Namespace.problem span "E_LIMIT" "canonical function exceeds the body checking limit"
  let mut locals := params
  let mut values := []
  if let some place := (blockControl block).head? then
    Namespace.problem place "E_UNSUPPORTED"
      "loops, assignments and `let mut` are not supported in a function with finite binders"
  for (stmt, i) in statements.zipIdx do
    let .letE name type arg loc := stmt
      | Namespace.problem span "E_TYPE" "unpacking is unavailable in a canonical function"
    bind ctx locals name loc
    let (actual, value) ← expression (Limits.bodyChecking - i) ctx locals arg
    if let some expected := type then
      unless (← annotation ctx expected loc) == actual do Namespace.problem loc "E_TYPE" "wrong symbolic let annotation"
    values := value :: values
    locals := locals.insert name (locals.size, actual)
  let (result, term) ← expression (Limits.bodyChecking - statements.length) ctx locals last
  return (result, values.foldl (fun b a => .letE a b) term)

private def definition (index : Namespace.Indexed) (env : Core.Declarations) (owner : DeclId)
    (fn : Function) : ResolveM FiniteTemplate := do
  let (ctx, slots) ← binders index env owner.scope fn.finiteBinders fn.span
  let mut locals : Locals := {}
  let mut inputs := []
  for p in fn.params do
    bind ctx locals p.name p.span
    let type ← annotation ctx p.type p.span
    locals := locals.insert p.name (locals.size, type)
    inputs := type :: inputs
  unless inputs.any (fun t => match t with
    | .indexed _ indices => indices.contains .parameter
    | _ => false) do
    Namespace.problem fn.span "E_TYPE" "the input types must determine the canonical object"
  let result ← annotation ctx fn.result fn.span
  let (actual, term) ← body ctx locals fn.body
  unless actual == result do Namespace.problem fn.span "E_TYPE" "the symbolic result disagrees with the declaration"
  return ⟨slots, inputs.reverse, result, term, (← get).reverse, fn.span⟩

def check (index : Namespace.Indexed) (env : Core.Declarations) (owner : DeclId)
    (fn : Function) : Namespace.Result FiniteTemplate :=
  (definition index env owner fn).run' []

end VastitasKernel.Indexed.FunctionSource.CanonicalTemplate
