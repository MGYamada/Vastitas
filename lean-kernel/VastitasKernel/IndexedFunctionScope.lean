import VastitasKernel.IndexedFunctionSource
import VastitasKernel.NamespaceChecker
import VastitasKernel.JsonDecode

namespace VastitasKernel.Indexed.FunctionSource

private def unbound (names : List String) (path : Source.Path) : List Source.Path :=
  if let [name] := path.path then if names.contains name then [] else [path] else [path]

private def legacyIndexUses (bound : List String) : RawIndex → List Source.Path
  | .name name => unbound bound ⟨[name], {}⟩
  | .base name => unbound bound ⟨JsonDecode.splitPath name, {}⟩

def dataTypeUses (bound : List String) : Source.DataType → List Source.Path
  | .pure _ => []
  | .legacy (.point target source) | .legacy (.morphism source target) =>
      legacyIndexUses bound target ++ legacyIndexUses bound source
  | .legacy (.pointed _ name) => unbound bound ⟨JsonDecode.splitPath name, {}⟩
  | .legacy _ | .inferredPackage => []
  | .object type => unbound bound type.domain ++ unbound bound type.marker
  | .finiteHom category source target =>
    unbound bound category ++ [source, target].flatMap fun path =>
      (path.path.splitOn "T<>").flatMap fun parts => unbound bound ⟨parts, path.span⟩
  | .application family arguments => unbound bound family ++ arguments.flatMap fun argument =>
      match argument with | .natural _ => [] | .name path => unbound bound path

private def fnTypeUses (bound : List String) : Nat → SignatureSyntax → List Source.Path
  | 0, _ => []
  | _ + 1, .data type => dataTypeUses bound type
  | n + 1, .function params result => params.toList.flatMap (fnTypeUses bound n) ++ fnTypeUses bound n result

def typeUses (bound : List String) : FnType → List Source.Path
  | .data type => dataTypeUses bound type
  | .function s => fnTypeUses bound Limits.typeNesting s

def signatureUses : List String → List Param → FnType → List Source.Path
  | bound, [], result => typeUses bound result
  | bound, parameter :: rest, result =>
      typeUses bound parameter.type ++ signatureUses (parameter.name :: bound) rest result

/- Lexical free-name traversal includes indexed annotations and all package
fields. Nested independent lambdas are audited as separate scopes. -/
mutual
  def freeExpr : List String → Expr → List Source.Path
    | bound, .variable name span => unbound bound ⟨[name], span⟩
    | bound, .functionValue path _ => unbound bound path
    | bound, .finiteLookup _ arguments _ => arguments.flatMap (freeExpr bound)
    | bound, .call path arguments _ => unbound bound path ++ arguments.flatMap (freeExpr bound)
    | bound, .finiteCall path _ arguments _ =>
      -- Explicit category and endpoint indices never read an outer runtime binding.
      unbound bound path ++ arguments.flatMap (freeExpr bound)
    | bound, .invoke callee arguments _ => freeExpr bound callee ++ arguments.flatMap (freeExpr bound)
    | _, .lambda .. => []
    | bound, .unary _ value _ => freeExpr bound value
    | bound, .binary _ left right _ => freeExpr bound left ++ freeExpr bound right
    | bound, .branch condition yes no _ => freeExpr bound condition ++ freeBlock bound yes ++ freeBlock bound no
    | bound, .block body _ => freeBlock bound body
    | bound, .pack type witness fields _ => dataTypeUses bound type ++ freeExpr bound witness ++ fields.flatMap (freeExpr bound)
    | bound, .loopE body _ => freeBlock bound body
    | bound, .matchE scrutinee patterns values _ => freeExpr bound scrutinee ++ freeArms bound patterns values
    | bound, .vector _ operands _ => operands.flatMap (freeExpr bound)
    | bound, .text _ operands _ => operands.flatMap (freeExpr bound)
    | bound, .propagate value _ | bound, .expansion _ value _ => freeExpr bound value
    | _, .integer .. | _, .float .. | _, .boolean .. | _, .unit _ | _, .lifted .. | _, .macroCall .. => []
  termination_by _ expr => (sizeOf expr, 0)
  /-- The value of an arm reads the names of its pattern. -/
  def freeArms (bound : List String) : List Pattern → List Expr → List Source.Path
    | pattern :: patterns, value :: values =>
      freeExpr (pattern.names ++ bound) value ++ freeArms bound patterns values
    | _, _ => []
  termination_by _ values => (sizeOf values, 0)
  def freeBlock (bound : List String) : Block → List Source.Path
    | .mk statements result _ => freeStatements bound statements result
  termination_by block => (sizeOf block, 0)
  def freeStatements (bound : List String) : List Stmt → Expr → List Source.Path
    | [], result => freeExpr bound result
    | .letE name annotation value _ :: rest, result =>
      annotation.toList.flatMap (typeUses bound) ++ freeExpr bound value ++ freeStatements (name :: bound) rest result
    | .unpack value witness fields _ :: rest, result =>
      freeExpr bound value ++ freeStatements (fields ++ witness :: bound) rest result
    | .mutE name annotation value _ :: rest, result =>
      annotation.toList.flatMap (typeUses bound) ++ freeExpr bound value ++ freeStatements (name :: bound) rest result
    | .assign name value span :: rest, result =>
      -- An assignment uses the variable too: it cannot reach out of a lambda.
      unbound bound ⟨[name], span⟩ ++ freeExpr bound value ++ freeStatements bound rest result
    | .ifE condition yes no _ :: rest, result =>
      freeExpr bound condition ++ freeBlock bound yes ++
        (match no with | some body => freeBlock bound body | none => []) ++ freeStatements bound rest result
    | .forE name first last _ body _ :: rest, result =>
      freeExpr bound first ++ freeExpr bound last ++ freeBlock (name :: bound) body ++ freeStatements bound rest result
    | .whileE condition body _ :: rest, result =>
      freeExpr bound condition ++ freeBlock bound body ++ freeStatements bound rest result
    | .loopE body _ :: rest, result => freeBlock bound body ++ freeStatements bound rest result
    | .breakE (some value) _ :: rest, result => freeExpr bound value ++ freeStatements bound rest result
    | .breakE none _ :: rest, result | .continueE _ :: rest, result => freeStatements bound rest result
  termination_by statements result => (sizeOf statements + sizeOf result, 1)
end

structure LambdaScope where
  free : List Source.Path
  outer : List String
  bindings : List (String × Span)
  function : Function
  deriving Repr, Inhabited

/- All binders belonging to this lambda's own lexical blocks. Binders of
nested lambdas are checked against their own complete enclosing context. -/
mutual
  def exprBindings : Expr → List (String × Span)
    | .lambda .. => []
    | .call _ arguments _ | .finiteCall _ _ arguments _ | .finiteLookup _ arguments _ => arguments.flatMap exprBindings
    | .invoke callee arguments _ => exprBindings callee ++ arguments.flatMap exprBindings
    | .unary _ value _ => exprBindings value
    | .binary _ left right _ => exprBindings left ++ exprBindings right
    | .branch condition yes no _ => exprBindings condition ++ blockBindings yes ++ blockBindings no
    | .block body _ => blockBindings body
    | .pack _ witness fields _ => exprBindings witness ++ fields.flatMap exprBindings
    | .loopE body _ => blockBindings body
    | .matchE scrutinee patterns values _ =>
      exprBindings scrutinee ++ patterns.flatMap Pattern.bindings ++ values.flatMap exprBindings
    | .vector _ operands _ => operands.flatMap exprBindings
    | .text _ operands _ => operands.flatMap exprBindings
    | .propagate value _ | .expansion _ value _ => exprBindings value
    | .integer .. | .float .. | .boolean .. | .unit _ | .variable .. | .functionValue .. | .lifted ..
    | .macroCall .. => []
  def blockBindings : Block → List (String × Span)
    | .mk statements result _ => statements.flatMap stmtBindings ++ exprBindings result
  def stmtBindings : Stmt → List (String × Span)
    -- `_` binds nothing.
    | .letE name _ value span => (if name == "_" then [] else [(name, span)]) ++ exprBindings value
    | .mutE name _ value span => (name, span) :: exprBindings value
    | .unpack value witness fields span => ((witness :: fields).map (·, span)) ++ exprBindings value
    | .assign _ value _ | .breakE (some value) _ => exprBindings value
    | .ifE condition yes no _ => exprBindings condition ++ blockBindings yes ++
        (match no with | some body => blockBindings body | none => [])
    | .forE name first last _ body span => (if name == "_" then [] else [(name, span)]) ++
        exprBindings first ++ exprBindings last ++ blockBindings body
    | .whileE condition body _ => exprBindings condition ++ blockBindings body
    | .loopE body _ => blockBindings body
    | .breakE none _ | .continueE _ => []
end

mutual
  def lambdaScopes : List String → Expr → List LambdaScope
    | outer, .lambda params result body span =>
      { free := signatureUses [] params result ++ freeBlock (params.map (·.name)) body,
        outer, bindings := params.map (fun p => (p.name, p.span)) ++ blockBindings body,
        function := ⟨"", params, result, body, false, span, [], .direct, {}⟩ } :: blockScopes (params.map (·.name) ++ outer) body
    | outer, .call _ arguments _ | outer, .finiteCall _ _ arguments _ | outer, .finiteLookup _ arguments _ =>
      arguments.flatMap (lambdaScopes outer)
    | outer, .invoke callee arguments _ => lambdaScopes outer callee ++ arguments.flatMap (lambdaScopes outer)
    | outer, .unary _ value _ => lambdaScopes outer value
    | outer, .binary _ left right _ => lambdaScopes outer left ++ lambdaScopes outer right
    | outer, .branch condition yes no _ => lambdaScopes outer condition ++ blockScopes outer yes ++ blockScopes outer no
    | outer, .block body _ => blockScopes outer body
    | outer, .pack _ witness fields _ => lambdaScopes outer witness ++ fields.flatMap (lambdaScopes outer)
    | outer, .loopE body _ => blockScopes outer body
    | outer, .matchE scrutinee patterns values _ => lambdaScopes outer scrutinee ++ armScopes outer patterns values
    | outer, .vector _ operands _ => operands.flatMap (lambdaScopes outer)
    | outer, .text _ operands _ => operands.flatMap (lambdaScopes outer)
    | outer, .propagate value _ | outer, .expansion _ value _ => lambdaScopes outer value
    | _, .integer .. | _, .float .. | _, .boolean .. | _, .unit _ | _, .variable .. | _, .functionValue .. | _, .lifted ..
    | _, .macroCall .. => []
  termination_by _ expr => (sizeOf expr, 0)
  def armScopes (outer : List String) : List Pattern → List Expr → List LambdaScope
    | pattern :: patterns, value :: values =>
      lambdaScopes (pattern.names ++ outer) value ++ armScopes outer patterns values
    | _, _ => []
  termination_by _ values => (sizeOf values, 0)
  def blockScopes (outer : List String) : Block → List LambdaScope
    | .mk statements result _ => statementScopes outer statements result
  termination_by block => (sizeOf block, 0)
  def statementScopes (outer : List String) : List Stmt → Expr → List LambdaScope
    | [], result => lambdaScopes outer result
    | .letE name _ value _ :: rest, result => lambdaScopes outer value ++
        statementScopes (if name == "_" then outer else name :: outer) rest result
    | .unpack value witness fields _ :: rest, result =>
      lambdaScopes outer value ++ statementScopes (fields ++ witness :: outer) rest result
    | .mutE name _ value _ :: rest, result => lambdaScopes outer value ++ statementScopes (name :: outer) rest result
    | .assign _ value _ :: rest, result | .breakE (some value) _ :: rest, result =>
      lambdaScopes outer value ++ statementScopes outer rest result
    | .ifE condition yes no _ :: rest, result => lambdaScopes outer condition ++ blockScopes outer yes ++
        (match no with | some body => blockScopes outer body | none => []) ++ statementScopes outer rest result
    | .forE name first last _ body _ :: rest, result => lambdaScopes outer first ++ lambdaScopes outer last ++
        blockScopes (if name == "_" then outer else name :: outer) body ++ statementScopes outer rest result
    | .whileE condition body _ :: rest, result =>
      lambdaScopes outer condition ++ blockScopes outer body ++ statementScopes outer rest result
    | .loopE body _ :: rest, result => blockScopes outer body ++ statementScopes outer rest result
    | .breakE none _ :: rest, result | .continueE _ :: rest, result => statementScopes outer rest result
  termination_by statements result => (sizeOf statements + sizeOf result, 1)
end

/- The statements that only the functions without finite binders have: loops,
assignments, `if` without a value and mutable bindings, in source order. -/
mutual
  def exprControl : Expr → List Span
    | .loopE _ span => [span]
    | .lambda _ _ body _ | .block body _ => blockControl body
    | .call _ arguments _ | .finiteCall _ _ arguments _ | .finiteLookup _ arguments _ => arguments.flatMap exprControl
    | .invoke callee arguments _ => exprControl callee ++ arguments.flatMap exprControl
    | .unary _ value _ => exprControl value
    | .binary _ left right _ => exprControl left ++ exprControl right
    | .branch condition yes no _ => exprControl condition ++ blockControl yes ++ blockControl no
    | .pack _ witness fields _ => exprControl witness ++ fields.flatMap exprControl
    | .matchE scrutinee _ values _ => exprControl scrutinee ++ values.flatMap exprControl
    | .vector _ operands _ => operands.flatMap exprControl
    | .text _ operands _ => operands.flatMap exprControl
    | .propagate value _ | .expansion _ value _ => exprControl value
    | .integer .. | .float .. | .boolean .. | .unit _ | .variable .. | .functionValue .. | .lifted ..
    | .macroCall .. => []
  def blockControl : Block → List Span
    | .mk statements result _ => statements.flatMap stmtControl ++ exprControl result
  def stmtControl : Stmt → List Span
    | .letE _ _ value _ | .unpack value _ _ _ => exprControl value
    | .mutE _ _ _ span | .assign _ _ span | .ifE _ _ _ span | .forE _ _ _ _ _ span | .whileE _ _ span
    | .loopE _ span | .breakE _ span | .continueE span => [span]
end

def Program.lambdaScopes (program : Program) : List (Namespace.Scope × LambdaScope) :=
  program.functions.flatMap fun (owner, function) =>
    (blockScopes (function.params.map (·.name)) function.body).map (owner.scope, ·)

def available (index : Namespace.Indexed) (scope : Namespace.Scope) (path : Source.Path) : Bool :=
  if [["int"], ["pair"], ["pair_first"], ["pair_second"], ["Some"], ["None"], ["Ok"], ["Err"], ["len"], ["get"],
      ["f32_of_int"], ["f64_of_int"], ["floor_int"], ["complex"], ["real_part"], ["imag_part"],
      ["Affine"], ["Base"], ["origin"], ["id"], ["dim"], ["compose"], ["apply"],
      [BaseKind.cinfReal.ringName]].contains path.path then true
  else if index.byPackage.contains CompatibilityProfile.profileId.source &&
      path.path == [BaseKind.qq.ringName] then true
  else if (Namespace.resolve index scope path.path path.span).isOk then true
  -- `ErrorKind::Name` is the kind of an IO error where no declaration has
  -- the name `ErrorKind`, and `IOError::Name` a constructor of an IO error
  -- where none has the name `IOError`. The body checker reads the name.
  else if path.path.length == 2 &&
      (path.path.head? == some ErrorCode.errorKind.label || path.path.head? == some "IOError") then true
  -- A finite member uses the namespace of its carrier or category declaration.
  -- The body checker validates the tag and its nominal type.
  else
    let visible (base : List String) :=
      ((Namespace.resolve index scope base.reverse path.span).toOption).any
        (fun owner => owner.kind == .indexedDeclaration)
    match path.path.reverse with
    | _ :: head :: tail => visible (head :: tail) || match head :: tail with
      | "objects" :: "category" :: base => visible base
      | "objects" :: base => visible base
      | _ => false
    | _ => false

/-- A single-segment free occurrence names the lexical binder first, even
when a global spelling would be available after lambda lifting. Qualified
paths cannot capture a surrounding value. -/
private def captured (lambda : LambdaScope) (use : Source.Path) : Bool :=
  match use.path with | [name] => lambda.outer.contains name | _ => false

/-- These conditions are recomputed from the actual input, not accepted from
a frontend free-name or binding certificate. Body typing is a separate audit. -/
def ScopeSafe (index : Namespace.Indexed) (scope : Namespace.Scope) (lambda : LambdaScope) : Prop :=
  lambda.function.callable.isSome = true ∧
    (∀ use ∈ lambda.free, captured lambda use = false ∧ available index scope use = true) ∧
    ∀ binding ∈ lambda.bindings, binding.1 ∉ lambda.outer

instance (index : Namespace.Indexed) (scope : Namespace.Scope) (lambda : LambdaScope) :
    Decidable (ScopeSafe index scope lambda) := by
  unfold ScopeSafe
  infer_instance

def ScopesSafe (program : Program) : Prop :=
  ∀ entry ∈ program.lambdaScopes, ScopeSafe program.headers.indexed entry.1 entry.2

def scopesSafe (program : Program) : Bool :=
  let index := program.headers.indexed
  program.lambdaScopes.all fun entry => decide (ScopeSafe index entry.1 entry.2)

theorem scopesSafe_iff (program : Program) : scopesSafe program = true ↔ ScopesSafe program := by
  simp [scopesSafe, ScopesSafe, List.all_eq_true]

instance (program : Program) : Decidable (ScopesSafe program) :=
  decidable_of_iff (scopesSafe program = true) (scopesSafe_iff program)

/-- Diagnostic selection is not the acceptance test. -/
def scopeDiagnosticFor (index : Namespace.Indexed) (scopes : List (Namespace.Scope × LambdaScope)) : Diagnostic := Id.run do
  for (scope, lambda) in scopes do
    if lambda.function.callable.isNone then
      return { code := "E_TYPE", message := "lambda signatures require scalars, finite Hom or Fn", span := lambda.function.span }
    for (name, span) in lambda.bindings do
      if lambda.outer.contains name then
        return { code := "E_SHADOW", message := s!"lambda binding '{name}' shadows an enclosing binding", span }
    for use in lambda.free do
      if captured lambda use || !available index scope use then
        let name := String.intercalate "::" use.path
        return {
          code := if captured lambda use then "E_CAPTURE" else "E_NAME"
          span := use.span
          message := s!"independent lambda cannot access '{name}'; use an explicit parameter or a visible global declaration" }
  return { code := "E_SCOPE", message := "lambda scope audit failed" }

def scopeDiagnostic (program : Program) : Diagnostic := scopeDiagnosticFor program.headers.indexed program.lambdaScopes

end VastitasKernel.Indexed.FunctionSource
