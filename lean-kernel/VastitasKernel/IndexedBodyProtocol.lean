import VastitasKernel.IndexedDeclarationProtocol

/-! Strict decoding into the rich source AST. The decoded body is untrusted:
the authority/Fn/dispatch composition must still audit every returned Core body. -/
namespace VastitasKernel.Indexed.Wire
open Lean JsonDecode

def namedPath (name : String) (span : Span) : Except String Source.Path := do
  let parts := splitPath name
  if parts.any String.isEmpty then throw "empty component in indexed reference"
  return ⟨parts, span⟩

def pureType (j : Json) : Except String Core.PureType := do
  match ← str j "kind" with
  | "named" =>
    fields j ["kind", "name"]
    match ← str j "name" with
    | "Nat" => return .nat
    | "Int" => return .int
    | "Bool" => return .bool
    | "Unit" => return .unit
    | "IOError" => return .ioError
    | "String" => return .string
    | name => match FixedInt.ofLabel? name, ErrorCode.ofLabel? name with
      | some kind, _ => return .fixed kind
      | none, some kind => return .code kind
      | none, none => throw "expected a concrete scalar type"
  | "pair" =>
    fields j ["kind", "element"]
    match ← str j "element" with
    | "Nat" => return .pair .nat
    | "Int" => return .pair .int
    | _ => throw "Pair elements must be Nat or Int"
  | "representation" =>
    fields j ["kind", "format", "target"]
    let f ← match ← str j "format" with
      | "F32" => pure BinaryFloat.Format.binary32
      | "F64" => pure .binary64
      | _ => throw "expected the format F32 or F64"
    match ← str j "target" with
    | "RR" => return .real f
    | "CC" => return .complex f
    | _ => throw "expected the representation target RR or CC"
  | _ => throw "expected a scalar or homogeneous Pair type"

/-- The types of pure values. An option nests them, and a type is as deep as
its text is long, so the depth has the limit of every type. The items of a
vector are integers. -/
def valueType : Nat → Json → Except String Core.PureType
  | 0, _ => throw "IR type nesting exceeds the supported limit"
  | fuel + 1, j => do
    match ← str j "kind" with
    | "option" =>
      fields j ["kind", "payload"]
      return .option (← valueType fuel (← field j "payload"))
    | "vec" =>
      fields j ["kind", "element"]
      unless (← pureType (← field j "element")) == .int do throw "expected the item type Int"
      return .vec .int
    | "result" =>
      fields j ["kind", "value", "error"]
      return .result (← valueType fuel (← field j "value")) (← valueType fuel (← field j "error"))
    | _ => pureType j

def typeArgument (j : Json) : Except String Source.TypeArgument := do
  match ← str j "kind" with
  | "name" => fields j ["kind", "reference"]; return .name (← path (← field j "reference"))
  | "natural" => fields j ["kind", "value"]; return .natural (← natural j)
  | _ => throw "unknown indexed type argument"

def legacyIndex (j : Json) : Except String RawIndex := do
  match ← str j "kind" with
  | "name" => fields j ["kind", "name"]; return .name (← str j "name")
  | "base" => fields j ["kind", "ring"]; return .base (← str j "ring")
  | _ => throw "unknown legacy geometry index"

def dataType (j : Json) : Except String Source.DataType := do
  match ← str j "kind" with
  | "named" =>
    fields j ["kind", "name"]
    let name ← str j "name"
    if name == "Scheme" || name == "CInfScheme" then return .legacy (.named name)
    return .pure (← pureType j)
  | "pair" | "representation" => return .pure (← pureType j)
  | "option" | "vec" | "result" => return .pure (← valueType Limits.typeNesting j)
  | "point" =>
    fields j ["kind", "target", "source"]
    return .legacy (.point (← legacyIndex (← field j "target")) (← legacyIndex (← field j "source")))
  | "morphism" =>
    fields j ["kind", "source", "target"]
    return .legacy (.morphism (← legacyIndex (← field j "source")) (← legacyIndex (← field j "target")))
  | "pointed" =>
    fields j ["kind", "setting", "base"]
    return .legacy (.pointed (← str j "setting") (← str j "base"))
  | "indexed_object" =>
    fields j ["kind", "domain", "marker"]
    return .object ⟨← path (← field j "domain"), ← path (← field j "marker")⟩
  | "finite_hom" =>
    fields j ["kind", "category", "source", "target"]
    return .finiteHom (← path (← field j "category")) (← path (← field j "source"))
      (← path (← field j "target"))
  | "indexed_apply" =>
    fields j ["kind", "family", "arguments"]
    return .application (← path (← field j "family")) (← (← array j "arguments").mapM typeArgument)
  | _ => throw "expected an indexed object/application or pure data type"

/-- Decode source paths at every Hom leaf. Resolution needs the checked namespace
and the scope in which the signature was written. -/
def callableType : Nat → Json → Except String FunctionSource.SignatureSyntax
  | 0, _ => throw "IR type nesting exceeds the supported limit"
  | fuel + 1, j => do
    match ← str j "kind" with
    | "function" =>
      fields j ["kind", "params", "return_type"]
      return .function (← (← array j "params").mapM (callableType fuel))
        (← callableType fuel (← field j "return_type"))
    | "named" =>
      fields j ["kind", "name"]
      let name ← str j "name"
      if let .ok t := pureType j then return .data (.pure t)
      return .data (.legacy (.named name))
    | "finite_hom" | "pair" | "representation" | "option" | "vec" | "result" | "point" | "morphism" | "pointed" =>
      return .data (← dataType j)
    | _ => throw "Fn signatures support scalars, finite Hom and recursive Fn types"

def fnType (j : Json) : Except String FunctionSource.FnType := do
  if (← str j "kind") == "function" then
    return .function (← callableType Limits.typeNesting j)
  return .data (← dataType j)

def fnParam (j : Json) : Except String FunctionSource.Param := do
  fields j ["name", "ty", "span"]
  return ⟨← str j "name", ← fnType (← field j "ty"), ← decodeSpan j⟩

def staticBinder (j : Json) : Except String FunctionSource.StaticBinder := do
  match ← str j "kind" with
  | "category" =>
    fields j ["kind", "name", "schema", "span"]
    return .category (← str j "name") (← path (← field j "schema")) (← decodeSpan j)
  | "object" =>
    fields j ["kind", "name", "category", "span"]
    return .object (← str j "name") (← str j "category") (← decodeSpan j)
  | "canonical" =>
    fields j ["kind", "name", "domain", "span"]
    return .canonical (← str j "name") (← path (← field j "domain")) (← decodeSpan j)
  | "metric_on" =>
    fields j ["kind", "name", "object", "span"]
    return .metricOn (← str j "name") (← str j "object") (← decodeSpan j)
  | "nondegenerate" =>
    fields j ["kind", "name", "metric", "cotangent", "tangent", "span"]
    return .nondegenerate (← str j "name") (← str j "metric") (← path (← field j "cotangent"))
      (← path (← field j "tangent")) (← decodeSpan j)
  | "monad_object" =>
    fields j ["kind", "name", "monad", "span"]
    return .monadObject (← str j "name") (← str j "monad") (← decodeSpan j)
  | _ => throw "unknown finite function binder kind"

def staticArguments (j : Json) : Except String FunctionSource.StaticArguments := do
  match j with
  | .arr indices =>
    if indices.isEmpty then throw "an explicit finite call requires indices"
    return .ordered (← indices.toList.mapM path)
  | .obj _ =>
    fields j ["using", "evidence"]
    return .metric (← path (← field j "using")) (← path (← field j "evidence"))
  | _ => throw "expected static indices or a metric and evidence"

def pattern : Nat → Json → Except String FunctionSource.Pattern
  | 0, _ => throw "IR nesting exceeds the supported limit"
  | fuel + 1, j => do
    let span ← decodeSpan j
    match ← str j "kind" with
    | "bind" => fields j ["kind", "span", "name"]; return .bind (← str j "name") span
    | "boolean" => fields j ["kind", "span", "value"]; return .boolean (← j.getObjValAs? Bool "value") span
    | "none" => fields j ["kind", "span"]; return .absent span
    | "some" => fields j ["kind", "span", "payload"]; return .present (← pattern fuel (← field j "payload")) span
    | "ok" => fields j ["kind", "span", "payload"]; return .success (← pattern fuel (← field j "payload")) span
    | "err" => fields j ["kind", "span", "payload"]; return .failure (← pattern fuel (← field j "payload")) span
    | "fault" =>
      -- A constructor of `IOError` by its name, with the pattern of its part
      -- where the source has one.
      match j.getObjVal? "payload" with
      | .ok payload =>
        fields j ["kind", "span", "name", "payload"]
        return .fault (← str j "name") (← pattern fuel payload) span
      | .error _ =>
        fields j ["kind", "span", "name"]
        return .plainFault (← str j "name") span
    | _ => throw "unknown match pattern"

mutual
  def expression : Nat → Json → Except String FunctionSource.Expr
    | 0, _ => throw "IR nesting exceeds the supported limit"
    | fuel + 1, j => do
      let span ← decodeSpan j
      let common := ["kind", "span"]
      match ← str j "kind" with
      | "integer" => fields j (common ++ ["value"]); return .integer (← str j "value") span
      | "float" => fields j (common ++ ["value"]); return .float (← str j "value") span
      | "boolean" => fields j (common ++ ["value"]); return .boolean (← j.getObjValAs? Bool "value") span
      | "unit" => fields j common; return .unit span
      | "variable" =>
        fields j (common ++ ["name"])
        let name ← str j "name"
        let reference ← namedPath name span
        if reference.path.length == 1 then return .variable name span
        return .functionValue reference span
      | "call" =>
        fields j (common ++ ["callee", "args"])
        return .call (← namedPath (← str j "callee") span)
          (← (← array j "args").mapM (expression fuel)) span
      | "finite_lookup" =>
        fields j (common ++ ["table", "args"])
        let args ← array j "args"
        if args.length > FiniteTables.maxInputs then throw "finite lookup exceeds its arity limit"
        return .finiteLookup (← path (← field j "table")) (← args.mapM (expression fuel)) span
      | "finite_call" =>
        fields j (common ++ ["callee", "indices", "args"])
        return .finiteCall (← path (← field j "callee")) (← staticArguments (← field j "indices"))
          (← (← array j "args").mapM (expression fuel)) span
      | "invoke" =>
        fields j (common ++ ["callee", "args"])
        return .invoke (← expression fuel (← field j "callee"))
          (← (← array j "args").mapM (expression fuel)) span
      | "lambda" =>
        fields j (common ++ ["params", "return_type", "body"])
        return .lambda (← (← array j "params").mapM fnParam)
          (← fnType (← field j "return_type")) (← block fuel (← field j "body")) span
      | "unary" =>
        fields j (common ++ ["op", "operand"])
        return .unary (← str j "op") (← expression fuel (← field j "operand")) span
      | "binary" =>
        fields j (common ++ ["op", "left", "right"])
        return .binary (← str j "op") (← expression fuel (← field j "left"))
          (← expression fuel (← field j "right")) span
      | "if" =>
        fields j (common ++ ["condition", "then_branch", "else_branch"])
        return .branch (← expression fuel (← field j "condition"))
          (← block fuel (← field j "then_branch")) (← block fuel (← field j "else_branch")) span
      | "block" => fields j (common ++ ["body"]); return .block (← block fuel (← field j "body")) span
      | "indexed_pack" =>
        fields j (common ++ ["package", "witness", "fields"])
        return .pack (← dataType (← field j "package"))
          (← expression fuel (← field j "witness")) (← (← array j "fields").mapM (expression fuel)) span
      | "pack" =>
        fields j (common ++ ["scheme", "point"])
        return .pack .inferredPackage (← expression fuel (← field j "scheme"))
          [← expression fuel (← field j "point")] span
      | "loop" => fields j (common ++ ["body"]); return .loopE (← block fuel (← field j "body")) span
      | "match" =>
        fields j (common ++ ["scrutinee", "arms"])
        let arms ← (← array j "arms").mapM fun arm => do
          fields arm ["pattern", "value"]
          return (← pattern fuel (← field arm "pattern"), ← expression fuel (← field arm "value"))
        return .matchE (← expression fuel (← field j "scrutinee")) (arms.map (·.1)) (arms.map (·.2)) span
      | "vector" =>
        fields j (common ++ ["items"])
        return .vector .literal (← (← array j "items").mapM (expression fuel)) span
      | "index" =>
        fields j (common ++ ["value", "index"])
        return .vector .index [← expression fuel (← field j "value"), ← expression fuel (← field j "index")] span
      | "method" =>
        fields j (common ++ ["name", "receiver", "args"])
        let receiver ← expression fuel (← field j "receiver")
        let args ← (← array j "args").mapM (expression fuel)
        match ← str j "name", args with
        | "len", [] => return .vector .length [receiver] span
        | "get", [index] => return .vector .get [receiver, index] span
        | "byte_len", [] => return .text .byteLength [receiver] span
        | "scalar_len", [] => return .text .scalarLength [receiver] span
        | "is_boundary", [index] => return .text .boundary [receiver, index] span
        | _, _ => throw "unknown method of a vector or a string"
      | "text" =>
        fields j (common ++ ["spelling"])
        return .text (.literal (← str j "spelling")) [] span
      | "propagate" =>
        fields j (common ++ ["operand"])
        return .propagate (← expression fuel (← field j "operand")) span
      | "macro" =>
        -- A request names the macro and the place of the call. The kernel
        -- adds `value`, the expression of the expansion, before the ordinary
        -- checker reads the function.
        let callee ← namedPath (← str j "callee") span
        match j.getObjVal? "value" with
        | .ok value =>
          fields j (common ++ ["callee", "value"])
          return .expansion callee (← expression fuel value) span
        | .error _ =>
          fields j (common ++ ["callee"])
          return .macroCall callee span
      | _ => throw "unknown indexed expression kind"
  def statement : Nat → Json → Except String FunctionSource.Stmt
    | 0, _ => throw "IR nesting exceeds the supported limit"
    | fuel + 1, j => do
      let span ← decodeSpan j
      match ← str j "kind" with
      | "let" =>
        -- `mutable` is on the wire only when it is true.
        let mutable := (j.getObjVal? "mutable").toOption
        if mutable.any (!· matches .bool true) then throw "an immutable binding has no `mutable` field"
        fields j (["kind", "span", "name", "annotation", "value"] ++ mutable.toList.map fun _ => "mutable")
        let annotation ← field j "annotation"
        let annotation ← if annotation.isNull then pure none else some <$> fnType annotation
        let name ← str j "name"
        let value ← expression fuel (← field j "value")
        return if mutable.isSome then .mutE name annotation value span else .letE name annotation value span
      | "unpack_fields" =>
        fields j ["kind", "span", "value", "witness", "fields"]
        return .unpack (← expression fuel (← field j "value"))
          (← str j "witness") (← (← array j "fields").mapM Json.getStr?) span
      | "unpack" =>
        fields j ["kind", "span", "value", "scheme", "point"]
        return .unpack (← expression fuel (← field j "value"))
          (← str j "scheme") [← str j "point"] span
      | "assign" =>
        fields j ["kind", "span", "name", "value"]
        return .assign (← str j "name") (← expression fuel (← field j "value")) span
      | "if" =>
        fields j ["kind", "span", "condition", "then_branch", "else_branch"]
        let no ← field j "else_branch"
        return .ifE (← expression fuel (← field j "condition")) (← block fuel (← field j "then_branch"))
          (← if no.isNull then pure none else some <$> block fuel no) span
      | "for" =>
        fields j ["kind", "span", "name", "first", "last", "inclusive", "body"]
        return .forE (← str j "name") (← expression fuel (← field j "first")) (← expression fuel (← field j "last"))
          (← j.getObjValAs? Bool "inclusive") (← block fuel (← field j "body")) span
      | "while" =>
        fields j ["kind", "span", "condition", "body"]
        return .whileE (← expression fuel (← field j "condition")) (← block fuel (← field j "body")) span
      | "loop" => fields j ["kind", "span", "body"]; return .loopE (← block fuel (← field j "body")) span
      | "break" =>
        fields j ["kind", "span", "value"]
        let value ← field j "value"
        return .breakE (← if value.isNull then pure none else some <$> expression fuel value) span
      | "continue" => fields j ["kind", "span"]; return .continueE span
      | _ => throw "unknown indexed statement kind"
  def block : Nat → Json → Except String FunctionSource.Block
    | 0, _ => throw "IR nesting exceeds the supported limit"
    | fuel + 1, j => do
      fields j ["statements", "result", "span"]
      return .mk (← (← array j "statements").mapM (statement fuel))
        (← expression fuel (← field j "result")) (← decodeSpan j)
end

private def streams (j : Json) : Except String (Option String × Option String) := do
  let out ← j.getObjValAs? (Option String) "stdout"
  let err ← j.getObjValAs? (Option String) "stderr"
  if out.isSome && out == err then throw "duplicate StdIO parameter"
  for name in [out, err].filterMap id do
    unless name != "_" && (Namespace.sourceName name {}).isOk do
      throw "invalid StdIO parameter"
  return (out, err)

private def actionPlan (j : Json) : Except String FunctionSource.ActionPlan := do
  let mut groups := []
  let mut names : Std.HashSet String := {}
  let mut count := 0
  if let .ok raw := j.getObjVal? "groups" then
    let items ← raw.getArr?
    if items.isEmpty then throw "empty StdIO groups"
    for g in items, i in [:items.size] do
      fields g ["save", "bind"]
      let save ← g.getObjValAs? (Option String) "save"
      unless save.isNone == (i+1 == items.size) do throw "a StdIO action must be returned exactly once"
      if let some name := save then
        if name == "_" || names.contains name || !(Namespace.sourceName name {}).isOk then
          throw "invalid or duplicate StdIO binding"
        names := names.insert name
      let links ← (← array g "bind").mapM path
      if links.isEmpty && items.size == 1 then throw "empty StdIO group"
      count := count + 1 + links.length
      if count > Limits.bodyChecking || links.length > Limits.sourceNesting then
        throw "StdIO composition exceeds the checking budget"
      groups := FunctionSource.ActionGroup.mk save links :: groups
  let effects ← match j.getObjVal? "effects" with
    | .error _ => pure none
    | .ok raw => do
      let streamsUsed ← (← raw.getArr?).toList.mapM Json.getStr?
      unless streamsUsed.length ≤ 2 && streamsUsed.all (["stdout", "stderr"].contains ·) &&
          streamsUsed.eraseDups == streamsUsed do throw "invalid StdIO effect contract"
      pure (some streamsUsed)
  return { groups := groups.reverse, effects }

/-- The data type of a stage never grants access to its computation.
Only declarations have these wrappers. Fn slots and local types cannot. -/
private def entryResult (j : Json) :
    Except String (FunctionSource.FnType × FunctionSource.Entry × FunctionSource.ActionPlan) := do
  let kind ← str j "kind"
  if kind != "stdio" && kind != "stream_callback" then return (← fnType j, .direct, {})
  let t := FunctionSource.FnType.data (.pure (← pureType (← field j "result")))
  unless t.ioData do throw "expected a StdIO data result"
  if kind == "stream_callback" then
    fields j ["kind", "result", "stdout", "stderr"]
    let (out, err) ← streams j
    if out.isNone && err.isNone then throw "a named stream callback requires a borrow"
    return (t, .callback out err, {})
  let action ← str j "action"
  fields j (["kind", "result", "action", "groups", "effects"] ++
    if action == "from_fn" then ["stdout", "stderr", "callback_result"] else [])
  let plan ← actionPlan j
  match action with
  | "pure" => return (t, .pure, plan)
  | "from_named" => return (t, .named, plan)
  | "call" => return (t, .factory, plan)
  | "from_fn" =>
    let (out, err) ← streams j
    let callbackResult ← match j.getObjVal? "callback_result" with
      | .error _ => pure none
      | .ok raw => do
        let r ← pureType raw
        if r == .int || !(FunctionSource.FnType.data (.pure r)).ioData then
          throw "invalid inline callback result"
        pure (some r)
    return (t, .fromFn out err, { plan with callbackResult })
  | _ => throw "unknown StdIO constructor"

def function (j : Json) : Except String FunctionSource.Function := do
  fields j ["name", "finite_binders", "params", "return_type", "body", "span", "public"]
  let (result, entry, plan) ← entryResult (← field j "return_type")
  let name ← str j "name"
  let params ← (← array j "params").mapM fnParam
  let finiteBinders ← (← optionalArray j "finite_binders").mapM staticBinder
  if entry != .direct then
    unless finiteBinders.isEmpty && params.length ≤ 1 && params.all (·.type.ioData) do
      throw "StdIO requires a concrete function with at most one data parameter"
    if name == "main" && (!entry.computation || !params.isEmpty || !(result matches .data (.pure .int))) then
      throw "the StdIO entry must have signature fn main() -> StdIO<Int>"
  return {
    name, params, result, entry, plan, finiteBinders, body := ← block Limits.sourceNesting (← field j "body"),
    isPublic := ← j.getObjValAs? Bool "public", span := ← decodeSpan j }

def methodParam (j : Json) : Except String Surface.Param := do
  fields j ["name", "ty", "span"]
  let type ← field j "ty"
  fields type ["kind", "name"]
  if (← str type "kind") != "named" then throw "method selectors require finite scalar/abstract names"
  return ⟨← str j "name", .data (.named (← str type "name")), ← decodeSpan j⟩

def method (j : Json) : Except String DispatchSource.Method := do
  fields j ["name", "params", "return_type", "body", "span", "requires"]
  let span ← decodeSpan j
  return {
    target := ← namedPath (← str j "name") span,
    params := ← (← array j "params").mapM methodParam,
    result := ← pureType (← field j "return_type"),
    requirements := ← (← array j "requires").mapM Json.getStr?,
    body := ← block Limits.sourceNesting (← field j "body"), span }

def contribution (j : Json) : Except String DispatchSource.Contribution := do
  fields j ["name", "target", "methods", "span", "public"]
  let target ← segments j "target"
  let span ← decodeSpan j
  if target.isEmpty || target.any String.isEmpty then throw "empty contribution target"
  return {
    name := ← str j "name", target := ⟨target, span⟩,
    methods := ← (← array j "methods").mapM method,
    isPublic := ← j.getObjValAs? Bool "public", span }

end VastitasKernel.Indexed.Wire
