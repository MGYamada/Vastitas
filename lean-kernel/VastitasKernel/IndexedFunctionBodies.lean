import VastitasKernel.FiniteFunctionCall
import VastitasKernel.IndexedLoopRanks
import VastitasKernel.IndexedEarlyReturn
import VastitasKernel.IndexedObservation
import VastitasKernel.FloatLiteral
import VastitasKernel.IndexedComplex
import VastitasKernel.SourceText

namespace VastitasKernel.Indexed.FunctionSource.Compiler

/-- Classify only canonical arithmetic in contextual literal trees. A
local function called `sub` (or a Fn parameter shadowing a use) is an
ordinary call. Qualified and imported operators have the same literal rules
as their glyphs, including inside a comparison or branch. -/
private abbrev OperatorLookup := Source.Path → M (Option String)

/-- The text of a floating-point literal. A function of its own: a pattern
below `-` makes a proof that evaluates the compiler unfold the digits of each
integer literal there. -/
private def floatText? : Expr → Option String
  | .float value _ => some value
  | _ => none

/-- The digits of an integer literal. A function of its own, as `floatText?`. -/
private def integerText? : Expr → Option String
  | .integer value _ => some value
  | _ => none

/-- A tree of floating-point literals takes its width from its context. -/
private def floatLike : Expr → Bool
  | .float .. => true
  | .unary "-" value _ => floatLike value
  | .binary op left right _ => ["+", "-", "*", "/"].contains op && floatLike left && floatLike right
  | _ => false

private def literalLike (lookup : OperatorLookup) : Expr → M Bool
  | .integer .. | .float .. => pure true
  | .unary "-" value _ => literalLike lookup value
  | .binary op left right _ => do
    if op == "/" then return floatLike left && floatLike right
    unless ["+", "-", "*"].contains op do return false
    unless ← literalLike lookup left do return false
    literalLike lookup right
  | .call path [a] _ => do
    unless ← literalLike lookup a do return false
    return (← lookup path) == some "neg"
  | .call path [a,b] _ => do
    unless ← literalLike lookup a do return false
    unless ← literalLike lookup b do return false
    return (← lookup path).any (["add","sub","mul"].contains ·)
  | _ => pure false

private def literalOperator (input : Input) (scope : Namespace.Scope) (ctx : Context)
    (path : Source.Path) : M (Option String) := do
  if let [name] := path.path then
    if let some binding := ctx.find? (·.source.name == name) then
      return binding.family.bind fun ref =>
        if ref.target.owner.scope == Namespace.operatorScope then some ref.target.owner.name else none
    if !Namespace.operatorName name && !(Namespace.moduleLookupAt input.body.index scope).any (·.imports.contains name) then return none
  -- Price both classification and the actual call using the same cache and
  -- program-wide work limit. Leave missing/invalid paths to call diagnostics.
  body do
    let before ← get
    let session := before.queries.getD {index := input.body.index}
    match session.query scope path.path path.span with
    | .error d => if d.code == "E_LIMIT" then throw d else pure none
    | .ok (target, after) =>
      set {before with queries := some after}
      return if target.owner.scope == Namespace.operatorScope && target.kind == .generic then some target.owner.name else none

private def inferFromRight (lookup : OperatorLookup) (left right : Expr) (hint : Option Core.DataType) : M Bool := do
  if hint.isSome then return false
  unless ← literalLike lookup left do return false
  return !(← literalLike lookup right)

/-- Follow unannotated aliases in declaration order, collapsing chains as we
go. An annotation fixes a function's signature. Only look up paths used by
the result, with the same namespace session and budget as other operators. -/
private def blockLiteralLike (lookup : OperatorLookup) : Block → M Bool
  | .mk statements value _ => do
    let mut locals : Std.HashMap String (Option Source.Path) := {}
    for statement in statements do
      match statement with
      | .letE name none (.variable n span) _ =>
        locals := locals.insert name (locals.getD n (some ⟨[n], span⟩))
      | .letE name none (.functionValue path _) _ =>
        locals := locals.insert name (some path)
      | .letE name .. | .mutE name .. => locals := locals.insert name none
      | .unpack _ witness fields _ =>
        locals := locals.insert witness none
        for field in fields do locals := locals.insert field none
      | .assign .. | .ifE .. | .forE .. | .whileE .. | .loopE .. | .breakE .. | .continueE _ => pure ()
    literalLike (fun p => do
      if let [name] := p.path then
        if let some target := locals[name]? then
          match target with
          | some path => return ← lookup path
          | none => return none
      lookup p) value

private def inferFromElse (lookup : OperatorLookup) (yes no : Block) (expected : Option Core.DataType) : M Bool := do
  if expected.isSome then return false
  unless ← blockLiteralLike lookup yes do return false
  return !(← blockLiteralLike lookup no)

/-- Whether a path names a declaration of the program. A program may declare
`Some` and `None`. Where it declares neither, the names are the constructors
of an option. The lookup has the cache and the budget of every other one. -/
private def declares (input : Input) (scope : Namespace.Scope) (path : Source.Path) : M Bool :=
  body do
    let before ← get
    let session := before.queries.getD {index := input.body.index}
    match session.query scope path.path path.span with
    | .error d => if d.code == "E_LIMIT" then throw d else pure false
    | .ok (_, after) =>
      set {before with queries := some after}
      return true

/-- Whether a name stands for a constructor of an option or a read of a
vector here: no declaration has it. A local binding is looked up before. -/
private def constructorAt (input : Input) (scope : Namespace.Scope) (name : String) (path : Source.Path) : M Bool := do
  unless path.path == [name] do return false
  return !(← declares input scope path)

/-- The number of a value of an error type of one number. -/
private def decoded (kind : ErrorCode) (value : Core.Term) : Core.Term :=
  .unary (.decode kind) value ⟨.pure .nat, none⟩

/-- `String::new` makes the empty string in a function with macros or IO,
whatever the module declares, and the driver sends every function with the
path to that checker. The ordinary checker reads the path in no module. So a
request that gives it such a function is refused, and a module with a
declaration `new` under the name `String` has one reading of the path. -/
private def refuseTextPath (path : Source.Path) : M Unit := do
  if path.path == ["String", "new"] then
    error path.span "E_UNSUPPORTED" ("`String::new` makes a string in a function with macros or IO alone; " ++
      "help: write the literal `\"\"` for the empty string")

/-- `ErrorKind::Name`: the kind of an IO error by its name, where no
declaration, import or dependency of the module has the name `ErrorKind`, no
binding has it and the path names no declaration. The type of the name
follows the same rule, so a source has one reading. -/
private def kindConstant? (input : Input) (scope : Namespace.Scope) (ctx : Context) (path : Source.Path) :
    M (Option Core.Term) := do
  let [owner, name] := path.path | return none
  unless owner == ErrorCode.errorKind.label do return none
  if ctx.any (·.source.name == owner) || Source.Bodies.taken input.body.index scope owner then return none
  if (← declares input scope ⟨[owner], path.span⟩) || (← declares input scope path) then return none
  let some tag := ErrorCode.kindTag? name
    | error path.span "E_NAME" s!"`{owner}::{name}` is no kind of an IO error"
  return some (.unary (.encode .errorKind) (.natural tag) ⟨.pure (.code .errorKind), none⟩)

/-- Whether `IOError` names the type of an IO error here: no declaration,
import or dependency of the module has the name and no binding has it. The
type of the name follows the same rule, so a source has one reading. -/
private def faultOwner (input : Input) (scope : Namespace.Scope) (ctx : Context) (span : Span) : M Bool := do
  if ctx.any (·.source.name == "IOError") || Source.Bodies.taken input.body.index scope "IOError" then return false
  return !(← declares input scope ⟨["IOError"], span⟩)

/-- The name after `IOError::`, where `IOError` names the type of an IO error
and the path names no declaration. -/
private def faultName? (input : Input) (scope : Namespace.Scope) (ctx : Context) (path : Source.Path) :
    M (Option String) := do
  let [owner, name] := path.path | return none
  unless owner == "IOError" do return none
  unless ← faultOwner input scope ctx path.span do return none
  if ← declares input scope path then return none
  return some name

/-- The constructor of an IO error with a name of the source.
`from_raw_os_error` is the constructor `Os`. -/
private def faultOf (name : String) (span : Span) : M IOFault := do
  if name == "from_raw_os_error" then return .os
  let some tag := IOFault.ofLabel? name
    | error span "E_NAME" s!"`IOError::{name}` is no constructor of an IO error"
  return tag

private def truth : Core.Result := ⟨.pure .bool, none⟩

namespace Arms

def catches : Pattern → Bool
  | .bind .. => true
  | _ => false

def reads (value : Bool) : Pattern → Bool
  | .boolean found _ => found == value
  | _ => false

def absent : Pattern → Bool
  | .absent _ => true
  | _ => false

def payloads (patterns : List Pattern) : List Pattern :=
  patterns.filterMap fun
    | .present payload _ => some payload
    | _ => none

/-- The patterns under `Ok`. -/
def successes (patterns : List Pattern) : List Pattern :=
  patterns.filterMap fun
    | .success payload _ => some payload
    | _ => none

/-- The patterns under `Err`. -/
def failures (patterns : List Pattern) : List Pattern :=
  patterns.filterMap fun
    | .failure payload _ => some payload
    | _ => none

/-- Whether a pattern is the constructor of an IO error without a part that
has this name. -/
def plain (name : String) : Pattern → Bool
  | .plainFault found _ => found == name
  | _ => false

/-- The patterns under the constructor of an IO error with this name. -/
def parts (name : String) (patterns : List Pattern) : List Pattern :=
  patterns.filterMap fun
    | .fault found payload _ => if found == name then some payload else none
    | _ => none

/-- Whether the patterns leave no value of the type without an arm. -/
def covers : Core.PureType → List Pattern → Bool
  | .bool, patterns => patterns.any catches || (patterns.any (reads true) && patterns.any (reads false))
  | .option payload, patterns =>
    patterns.any catches || (patterns.any absent && covers payload (payloads patterns))
  | .result value error, patterns =>
    patterns.any catches || (covers value (successes patterns) && covers error (failures patterns))
  -- The part of a constructor of an IO error has a type without a
  -- constructor of its own, so a name or `_` alone reads every value of it.
  | .ioError, patterns =>
    patterns.any catches || IOFault.all.all fun tag =>
      match tag.part? with
      | none => patterns.any (plain tag.label)
      | some _ => (parts tag.label patterns).any catches
  | _, patterns => patterns.any catches

private def payloadType : Core.PureType → Option Core.PureType
  | .option payload => some payload
  | _ => none

private def valueType : Core.PureType → Option Core.PureType
  | .result value _ => some value
  | _ => none

private def errorType : Core.PureType → Option Core.PureType
  | .result _ error => some error
  | _ => none

/-- Whether the earlier patterns take every value of a pattern. -/
def shadowed : Option Core.PureType → List Pattern → Pattern → Bool
  | type, earlier, .bind .. => earlier.any catches || type.any (covers · earlier)
  | _, earlier, .boolean value _ => earlier.any catches || earlier.any (reads value)
  | _, earlier, .absent _ => earlier.any catches || earlier.any absent
  | type, earlier, .present payload _ =>
    earlier.any catches || shadowed (type.bind payloadType) (payloads earlier) payload
  | type, earlier, .success payload _ =>
    earlier.any catches || shadowed (type.bind valueType) (successes earlier) payload
  | type, earlier, .failure payload _ =>
    earlier.any catches || shadowed (type.bind errorType) (failures earlier) payload
  | _, earlier, .plainFault name _ => earlier.any catches || earlier.any (plain name)
  | _, earlier, .fault name payload _ =>
    earlier.any catches ||
      shadowed (((IOFault.ofLabel? name).bind (·.part?)).map (·.type)) (parts name earlier) payload

/-- The type of a value that a pattern cannot read, as a diagnostic names it. -/
private def label : Core.DataType → String
  | .pure type => s!"the type `{type.label}`"
  | _ => "another type"

/-- The plan of a pattern with one payload, from the plan of the payload.
`holds` tests the constructor and `read` gives the payload of a value. The
test names the payload `probe` and the arm names it `symbol`. -/
private def under (holds : Core.Term) (read : Core.Term → Core.Term) (probe symbol : Nat) (tested subject : Core.Term)
    (inner : Option Core.Term × List (Nat × Core.Term) × Context) :
    Option Core.Term × List (Nat × Core.Term) × Context :=
  let (test, values, added) := inner
  let test := match test with
    | none => holds
    | some inner => .branch holds (.letE probe (read tested) inner) (.boolean false) truth
  (some test, if values.isEmpty then [] else (symbol, read subject) :: values, added)

/-- Whether an IO error has this constructor: the tag of the value is the tag
of the constructor. -/
private def holdsFault (tag : IOFault) (tested : Core.Term) : Core.Term :=
  .binary .eq (.unary .faultTag tested ⟨.pure .nat, none⟩) (.natural tag.tag) truth

/-- The constructor of an IO error that a pattern names, for a value of the
type. -/
private def faultPattern (input : Input) (scope : Namespace.Scope) (ctx : Context) (name : String) (span : Span)
    (tested : Core.Term) : M IOFault := do
  unless ← faultOwner input scope ctx span do
    error span "E_TYPE" ("`IOError` is a declaration, an import, a dependency or a binding here, " ++
      s!"so `IOError::{name}` is no pattern of an IO error")
  let some tag := IOFault.ofLabel? name
    | error span "E_NAME" s!"`IOError::{name}` is no constructor of an IO error"
  unless tested.result.type == .pure .ioError do
    error span "E_TYPE" s!"the pattern `IOError::{name}` reads an IO error; the value has {label tested.result.type}"
  return tag

/-- What an arm does with the value that it reads: the test that selects it,
or none when it takes every value, then the values of its names and the
bindings of those names. The test and the arm name each payload with a symbol
of their own. -/
def plan (input : Input) (scope : Namespace.Scope) (ctx : Context) :
    Core.Term → Core.Term → Pattern → M (Option Core.Term × List (Nat × Core.Term) × Context)
  | tested, subject, .bind name span => do
    if name == "_" then return (none, [], [])
    -- The checker of macros and IO reads such a name as the constructor, so
    -- the name binds no IO error in either checker.
    if tested.result.type == .pure .ioError && (IOFault.ofLabel? name).isSome then
      error span "E_MATCH" (s!"`{name}` would bind the whole IO error here; " ++
        s!"write `IOError::{name}` for the constructor")
    -- The checker of macros and IO reads the name of a kind as that kind, and
    -- this checker has no pattern for one, so the name binds no kind in
    -- either checker.
    if tested.result.type == .pure (.code .errorKind) && (ErrorCode.kindTag? name).isSome then
      error span "E_MATCH" (s!"`{name}` would bind every kind of an IO error here, and this `match` has no " ++
        s!"pattern for a kind; compare the value with `==`, as in `kind == ErrorKind::{name}`")
    body (Source.Bodies.bindName input.body scope ctx.data name span)
    let symbol ← fresh
    return (none, [(symbol, subject)], [⟨⟨name, ⟨symbol, subject.result⟩, span⟩, none, none, .fixed⟩])
  | tested, _, .boolean value span => do
    unless tested.result.type == .pure .bool do
      error span "E_TYPE" s!"the pattern `{value}` reads a `Bool`; the value has {label tested.result.type}"
    return (some (if value then tested else .unary .not tested truth), [], [])
  | tested, _, .absent span => do
    unless tested.result.type.payload?.isSome do
      error span "E_TYPE" s!"the pattern `None` reads an option; the value has {label tested.result.type}"
    return (some (.unary .not (.unary .isPresent tested truth) truth), [], [])
  | tested, subject, .present payload span => do
    let some (.pure type) := tested.result.type.payload?
      | error span "E_TYPE" s!"the pattern `Some(…)` reads an option; the value has {label tested.result.type}"
    let result : Core.Result := ⟨.pure type, none⟩
    let probe ← fresh
    let symbol ← fresh
    let inner ← plan input scope ctx (.variable probe result) (.variable symbol result) payload
    return under (.unary .isPresent tested truth) (.unary (.payload type) · result) probe symbol tested subject inner
  | tested, subject, .success payload span => do
    let some (valueT, errorT) := tested.result.type.parts?
      | error span "E_TYPE" s!"the pattern `Ok(…)` reads a result; the value has {label tested.result.type}"
    let result : Core.Result := ⟨.pure valueT, none⟩
    let probe ← fresh
    let symbol ← fresh
    let inner ← plan input scope ctx (.variable probe result) (.variable symbol result) payload
    return under (.unary .isSuccess tested truth) (.unary (.successValue valueT errorT) · result) probe symbol tested
      subject inner
  | tested, subject, .failure payload span => do
    let some (valueT, errorT) := tested.result.type.parts?
      | error span "E_TYPE" s!"the pattern `Err(…)` reads a result; the value has {label tested.result.type}"
    let result : Core.Result := ⟨.pure errorT, none⟩
    let probe ← fresh
    let symbol ← fresh
    let inner ← plan input scope ctx (.variable probe result) (.variable symbol result) payload
    return under (.unary .not (.unary .isSuccess tested truth) truth) (.unary (.failureValue valueT errorT) · result)
      probe symbol tested subject inner
  | tested, _, .plainFault name span => do
    let tag ← faultPattern input scope ctx name span tested
    if tag.part?.isSome then
      error span "E_ARITY" s!"`IOError::{name}` holds a value; write its pattern, as in `IOError::{name}(value)`"
    return (some (holdsFault tag tested), [], [])
  | tested, subject, .fault name payload span => do
    let tag ← faultPattern input scope ctx name span tested
    let some part := tag.part?
      | error span "E_ARITY" s!"`IOError::{name}` holds no value; write `IOError::{name}`"
    let result : Core.Result := ⟨.pure part.type, none⟩
    let probe ← fresh
    let symbol ← fresh
    let inner ← plan input scope ctx (.variable probe result) (.variable symbol result) payload
    return under (holdsFault tag tested) (.unary (.faultPart part) · result) probe symbol tested subject inner

end Arms

/-- The number of the items of a vector. -/
private def vectorLength (value : Core.Term) (span : Span) : M Value := do
  unless value.result.type.element?.isSome do
    error span "E_TYPE" s!"`len` reads a vector; the value has {Arms.label value.result.type}"
  return ⟨.unary .length value ⟨.pure .nat, none⟩, none, none⟩

/-- The item of a vector at an index, as an option. The index is an `Int`,
or a `Nat` that becomes one. -/
private def vectorItem (value index : Core.Term) (span : Span) : M Value := do
  let some result := value.result.type.element?.bind Core.DataType.option?
    | error span "E_TYPE" s!"an index reads a vector; the value has {Arms.label value.result.type}"
  let index ← match index.result.type with
    | .pure .int => pure index
    | .pure .nat => pure (Core.Term.natToInt index)
    | type => error span "E_TYPE" s!"the index of a vector is a `Nat` or an `Int`; the value has {Arms.label type}"
  return ⟨.binary .item value index ⟨result, none⟩, none, none⟩

/-- The value of a string literal from its text with the two quotes. -/
private def textLiteral (spelling : String) (span : Span) : M Value := do
  match VastitasKernel.SourceText.stringValue spelling with
  | .ok value => return ⟨.unary (.text value) .unit ⟨.pure .string, none⟩, none, none⟩
  | .error message => error span "E_LEX" message

/-- The number of the bytes or of the scalars of a string, as a `Nat`. -/
private def textLength (step : UnaryOp) (name : String) (value : Core.Term) (span : Span) : M Value := do
  unless value.result.type == .pure .string do
    error span "E_TYPE" s!"`{name}` reads a string; the value has {Arms.label value.result.type}"
  return ⟨.unary step value ⟨.pure .nat, none⟩, none, none⟩

/-- Whether a byte offset of a string is the start of a scalar or the end of
the string. The offset is an `Int`, or a `Nat` that becomes one. -/
private def textBoundary (value index : Core.Term) (span : Span) : M Value := do
  unless value.result.type == .pure .string do
    error span "E_TYPE" s!"`is_boundary` reads a string; the value has {Arms.label value.result.type}"
  let index ← match index.result.type with
    | .pure .int => pure index
    | .pure .nat => pure (Core.Term.natToInt index)
    | type => error span "E_TYPE" s!"the byte offset of a string is a `Nat` or an `Int`; the value has {Arms.label type}"
  return ⟨.binary .boundary value index ⟨.pure .bool, none⟩, none, none⟩

/-- The levels of a pure type: an option has one more than its payload, and a
result one more than the deeper of its two parts. -/
private def levels : Core.PureType → Nat
  | .option payload => levels payload + 1
  | .result value error => max (levels value) (levels error) + 1
  | _ => 1

/-- `Ok(x)` or `Err(e)`: the result of these two types with `value` as the
part that `step` names. `Ok` and `Err` build a type without a text, so the
limit of the nesting is checked here. -/
private def resultValue (valueT errorT : Core.PureType) (step : UnaryOp) (part : Core.Term) (span : Span) :
    M Value := do
  let type := Core.PureType.result valueT errorT
  unless type.admitted do error span "E_UNSUPPORTED" (Core.unsupportedOption type)
  unless levels type ≤ Limits.typeNesting do
    error span "E_LIMIT" s!"type nesting exceeds the supported limit of {Limits.typeNesting}"
  return ⟨.unary step part ⟨.pure type, none⟩, none, none⟩

/-- Every argument is evaluated once and in source order, including erased Fn
arguments. This also keeps nominal allocation nodes out of duplicate uses. -/
def freeze (values : List Value) : M (List (Nat × Core.Term) × List Value) := do
  let mut bindings := []
  let mut frozen := []
  for value in values do
    let symbol ← fresh
    bindings := bindings ++ [(symbol, value.term)]
    frozen := frozen ++ [{ value with term := .variable symbol value.term.result }]
  return (bindings, frozen)

def wrap (bindings : List (Nat × Core.Term)) (value : Value) : Value :=
  { value with term := bindings.foldr (fun (symbol, term) rest => .letE symbol term rest) value.term }

/-- Select an associated slot through its visible category owner. A direct path
must resolve to a table. A composability-restricted table is only callable via
the projection, which also supplies the nominal category of the Hom fibers. -/
private def lookupTable (input : Input) (scope : Namespace.Scope) (path : Source.Path) :
    M (DeclId × Option DeclId) := do
  let index := input.body.index
  let env := input.body.declarations.indexed
  let record (p : Source.Path) := do
    let hit ← body (Source.Bodies.lookupPath index scope p)
    modify fun state => { state with body := {state.body with references := ⟨scope, p, hit⟩ :: state.body.references} }
    return hit
  if let field :: head :: rest := path.path.reverse then
    let base : Source.Path := ⟨(head :: rest).reverse, path.span⟩
    let authority? := do
      if let some (view, target, cat) := Source.projectedMonadCategory? index scope env base then
        return (view, target, cat)
      let target ← (Namespace.resolve index scope base.path base.span).toOption
      return (base, target, target.owner)
    if let some (visible, target, owner) := authority? then
      if target.kind == .indexedDeclaration then
        match Indexed.lookup env owner with
        | some (.finiteCategory ..) | some (.finiteOpposite ..) =>
          let some (_, fields, reverse) := FiniteCategories.describe (FiniteCategories.view env) (Limits.namespaceResolution + 1) owner
            | error path.span "E_CATEGORY" "expected a selected finite category"
          let graph := FiniteCategories.orientedFields fields reverse
          let _ ← record visible
          match field with
          | "source" => return (graph.src, none)
          | "target" => return (graph.dst, none)
          | "identities" => return (graph.ids, none)
          | "composition" => return (graph.comp, some owner)
          | _ => error path.span "E_CATEGORY" "expected a finite category table projection"
        | some (.finiteMonad ..) | some (.finiteKleisli ..) =>
          let _ ← record visible
          let some monad := FiniteSort.monadOwner? env owner
            | error path.span "E_MONAD" "expected the selected finite Monad"
          let some (.finiteMonad _ m) := Indexed.lookup env monad
            | error path.span "E_MONAD" "expected a finite Monad instance"
          if field == "arrows" then
            let some (.finiteFunctor _ maps) := Indexed.lookup env m.functor
              | error path.span "E_MONAD" "expected the selected finite endofunctor"
            return (maps.arrows, some monad)
          let transformation ← match field with
            | "unit" => pure m.unit
            | "multiplication" => pure m.multiplication
            | _ => error path.span "E_MONAD" "expected the unit or multiplication projection"
          let some (.finiteNatTrans _ n) := Indexed.lookup env transformation
            | error path.span "E_MONAD" "expected a finite natural transformation"
          return (n.components, none)
        | some (.finiteIso _ i) =>
          let _ ← record base
          match field with
          | "forward" => return (i.forward, some owner)
          | "inverse" => return (i.inverse, some owner)
          | "source" => return (i.source, none)
          | "target" => return (i.target, none)
          | _ => error path.span "E_ISO" "expected a finite isomorphism projection"
        | some (.finiteNatTrans _ n) =>
          let _ ← record base
          unless field == "components" do error path.span "E_NAT_TRANS" "expected the components projection"
          return (n.components, none)
        | some (.finiteFunctor _ maps) =>
          let _ ← record base
          match field with
          | "objects" => return (maps.objects, none)
          | "arrows" => return (maps.arrows, some owner)
          | _ => error path.span "E_FUNCTOR" "expected a finite functor map projection"
        | _ => pure ()
  let hit ← record path
  unless hit.kind == .indexedDeclaration do error path.span "E_FINITE_TABLE" "expected a total finite table"
  return (hit.owner, none)

/-- Presentation only: why `FiniteLookup.signature` has no row set for these
arguments. -/
private def tableMismatch (env : Indexed.Environment) (table : Indexed.DeclId)
    (category : Option Indexed.DeclId) (inputs : List Indexed.FiniteSort) : String := Id.run do
  let shown : Indexed.FiniteSort → String
    | .carrier id => s!"`{id.qualified}`"
    | .hom owner x y => s!"`Hom<{owner.qualified}, {x}, {y}>`"
  match category, inputs with
  | none, _ =>
    if let some (.finiteTable domain _ _) := Indexed.lookup env table then
      for actual in inputs, needed in domain, i in [1:inputs.length + 1] do
        if actual != .carrier needed then
          return s!"argument {i} has type {shown actual}, but the table `{table.qualified}` takes {shown (.carrier needed)}"
  | some owner, [after, before] =>
    for actual in inputs, i in [1:3] do
      let fits := match actual with
        | .hom category _ _ => category == owner
        | .carrier _ => false
      unless fits do
        return s!"argument {i} has type {shown actual}, but the composition of `{owner.qualified}` takes `Hom<{owner.qualified}, x, y>`"
    if let (.hom _ y _, .hom _ _ y') := (after, before) then
      if y != y' then
        return s!"the arrows of `{owner.qualified}` do not compose: argument 1 starts at `{y}`, but argument 2 ends at `{y'}`"
  | some owner, [actual] =>
    return s!"argument 1 has type {shown actual}, which the map of `{owner.qualified}` does not take"
  | _, _ => pure ()
  return "table arguments do not match the declared carriers or Hom endpoints"

private def finiteCall (input : Input) (scope : Namespace.Scope) (path : Source.Path)
    (args : List Expr) (visit : Expr → M Value) : M Value := do
  let (table, category) ← lookupTable input scope path
  let env := input.body.declarations.indexed
  let arity ← match category, Indexed.lookup env table with
    | none, some (.finiteTable inputs _ _) => pure inputs.length
    | some _, some (.composableTable ..) => pure 2
    | some _, some (.finiteTable [] _ _) => pure 0
    | some _, some (.finiteTable [_] _ _) => pure 1
    | _, _ => error path.span "E_FINITE_TABLE" "expected a total finite table or a checked instance projection"
  unless args.length == arity do error path.span "E_ARITY" "wrong number of finite table arguments"
  let values ← args.mapM fun arg => do return Value.mk (← data (← visit arg) arg.span) none none
  let inputs ← (values.zip args).mapM fun (v, arg) => do
    let .finite sort := v.term.result.type | error arg.span "E_TYPE" "table argument requires a nominal finite value"
    return sort
  -- A raw carrier projection keeps its original total-table lookup. A Hom
  -- projection retains the visible functor and its source and target categories.
  let category := match category, inputs with
    | some owner, [.carrier _] =>
      if let some (.finiteFunctor ..) := Indexed.lookup env owner then none else some owner
    | owner, _ => owner
  let some (output, _) := FiniteLookup.signature env table category inputs
    | error path.span "E_TYPE" (tableMismatch env table category inputs)
  let (bindings, _) ← freeze values
  return wrap bindings {term := .finiteLookup ⟨table, category, inputs, output⟩ (bindings.map Prod.fst)}

private def producerType (value : Value) (span : Span) : M Core.DataType := do
  if let some selected := value.target then
    let .function .nil (.data ty@(.finite (.hom ..))) := selected.signature
      | error span "E_TYPE" "finite forwarding requires a nullary Fn returning the selected Hom"
    return ty
  return (← data value span).result.type

private def forceProducer (input : Input) (value : Value) (span : Span) : M Value := do
  let some selected := value.target | return value
  recordTarget selected selected.signature
  match selected.name with
  | .concrete id => emitCall input id [] [] [] span selected.selected
  | .probe _ =>
    unless (← get).audit do error span "E_INTERNAL_FUNCTION" "executable finite forwarding contains a probe"
    return ⟨← probeVariable input (← producerType value span) span, none, none⟩

/-- Charge a part of the program-wide elaboration budget. -/
private def charge (units : Nat) (span : Span) : M Unit := do
  let work ← result (WorkBudget.charge (← get).elaborationWork units span)
  modify fun state => { state with elaborationWork := work }

private def invokeFinite (input : Input) (scope : Namespace.Scope) (path : Source.Path)
    (target : Namespace.Target) (template : FiniteTemplate) (indices : Option StaticArguments)
    (args : List Expr) (visit : Expr → M Value) : M Value := do
  unless target.kind == .function do error path.span "E_TYPE" "expected a named finite function"
  charge (1 + template.binders.length + template.inputs.length) path.span
  let values ← args.mapM visit
  let targets := values.map (·.target)
  let mask := targets.map Option.isSome
  let method ← if mask.contains true then do
    let some method := input.forwardMethods[(target.owner,mask)]?
      | error path.span "E_TYPE" "this finite family has no callable method for these arguments"
    pure (some method)
  else pure none
  let types ← (values.zip args).mapM fun (v,a) => producerType v a.span
  let key ← finiteCallKey input scope template indices types path.span
  -- Evaluate *all* call-site expressions first, including values erased to
  -- Unit. Inside the checked forwarder, invoke each producer in body order.
  let (outer,values) ← if method.isSome then do
    let (bindings,frozen) ← freeze values
    let forced ← (frozen.zip args).mapM fun (v,a) => forceProducer input v a.span
    pure (bindings,forced)
  else pure ([],values)
  let site := (target.owner,key)
  if input.discovering then
    -- Provisional calls use the checked template's concrete signature. Keeping
    -- a call here gives nested callers the same let cost as final lowering.
    let id ← match (← get).discoveryIds[site]? with
      | some id => pure id
      | none => do
        let n := (← get).finiteCalls.size
        if n ≥ Limits.specializations then error path.span "E_LIMIT" "finite fn specialization limit exceeded"
        let id := input.prepared.size + Limits.specializations + n
        modify fun s => {s with discoveryIds := s.discoveryIds.insert site id, finiteCalls := s.finiteCalls.push site}
        pure id
    let (bindings,frozen) ← freeze values
    let some (params,output) := template.signature key (bindings.map Prod.fst) input.body.declarations.indexed
      | error path.span "E_TYPE" "finite key has no concrete signature"
    unless params.map (·.result) == frozen.map (·.term.result) do
      error path.span "E_TYPE" "finite arguments do not realize the selected signature"
    return wrap outer (wrap bindings {term := .call id (frozen.map (·.term)) [] ⟨output,none⟩})
  let some id := input.finiteInstances[site]? | error path.span "E_INTERNAL_FUNCTION" "unprepared finite function instance"
  modify fun s => { s with calls := ⟨scope,path,target,id⟩ :: s.calls }
  if let some method := method then
    let some caller := (← get).active.head? | error path.span "E_INTERNAL_FUNCTION" "missing finite call origin"
    let some (first,_) := outer.head? | error path.span "E_INTERNAL_FUNCTION" "missing finite forwarding arguments"
    modify fun s => {s with
      calls := ⟨target.owner.scope,method.callee,target,id⟩ :: s.calls
      forwardUses := ⟨caller,target.owner,key,id,method.span,path.span,first,targets⟩ :: s.forwardUses}
  return wrap outer (← emitCall input id [] values [] path.span)

private def probeResult (input : Input) (type : Signature) (span : Span) : M Value := do
  match type with
  | .function .. => return ⟨.unit, some (← probe type), none⟩
  | .data (.pure .nat) => return ⟨.natural 0, none, none⟩
  | .data (.pure .int) => return ⟨.integer 0, none, none⟩
  | .data (.pure (.complex f)) => return ⟨Complex.pack f (.real f 0) (.real f 0), none, none⟩
  | .data (.pure (.real format)) => return ⟨.real format 0, none, none⟩
  | .data (.pure .bool) => return ⟨.boolean false, none, none⟩
  | .data (.pure .unit) => return ⟨.unit, none, none⟩
  | .data ty@(.finite (.hom ..)) => return ⟨← probeVariable input ty span, none, none⟩
  | _ => error span "E_INTERNAL_FUNCTION" "invalid signature probe result"

private def representedHelp : String :=
  "an operator on `F32<RR>` or `F64<RR>` belongs to `monad::float`; with `use monad::float;`, write `float NativeFast { … }` around the expression"

/-- An operand of the wrong type may be a represented scalar without its block. -/
private def outsideBlock (native : Bool) (failure : Diagnostic) : Diagnostic :=
  if native || !failure.message.endsWith "<RR>" || !failure.notes.isEmpty then failure
  else { failure with notes := [{ span := failure.span, message := "help: " ++ representedHelp }] }

private def mixedOperands (expr : Expr) (type : Core.DataType) (failure : Diagnostic) : Diagnostic :=
  if failure.code != "E_TYPE" || !Source.Bodies.integerType type ||
      !failure.message.endsWith "<RR>" || !failure.notes.isEmpty then failure
  else
    let message := if expr matches .integer .. then
      "help: a floating-point literal has a point or an exponent, as in 1.0"
    else "help: an integer is never converted implicitly to a represented scalar"
    { failure with notes := [{ span := expr.span, message }] }

private def explained (explain : Diagnostic → Diagnostic) : Work α → Work α
  | .done value state => .done value state
  | .failed diagnostic => .failed (explain diagnostic)
  | .request definition targets span state resume =>
    .request definition targets span state fun compiled state => explained explain (resume compiled state)

private def mixedDivision : String :=
  "a `newmath` block and a `float` block do not nest: each selects its own division by zero"

/-- A literal of the context's width, or of `F64<RR>`. A sign belongs to the
literal, so `-0.0` is the negative zero. -/
private def realLiteral (value : String) (negative : Bool) (span : Span) (expected : Option Core.DataType) :
    M Core.Term := do
  let format := match expected with | some (.pure (.real format)) => format | _ => .binary64
  match FloatLiteral.round format value with
  | .error message => error span "E_LITERAL" message
  | .ok bits => return .real format (if negative then bits + BinaryFloat.signBit format else bits)

/-- Resolve the profile that a block names. Its value has one element, so the
call itself never reaches Core. -/
private def enterNative (input : Input) (scope : Namespace.Scope) (ctx : Context) (callee : Source.Path) : M Input := do
  if ctx.any (·.source.name.startsWith "$newmath_") then error callee.span "E_UNSUPPORTED" mixedDivision
  let target ← body (Source.Bodies.lookupPath input.body.index scope callee)
  -- Resolve aliases first. A local module named float has no profile authority.
  unless target.owner.scope.package.name == "vastitas_monad" && target.owner.scope.path == ["float"] &&
      target.owner.name == "native_fast" && target.kind == .function do
    error callee.span "E_TYPE" "the NativeFast profile requires `monad::float::native_fast`; import `monad::float`"
  let some id := input.named[target.owner]? | error callee.span "E_NAME" "`float::native_fast` is not a function"
  let profile ← prepared input id callee.span
  unless !profile.definition.function.stdio && profile.paramTypes.isEmpty && profile.result == .pure .unit do
    error callee.span "E_TYPE" "`float::native_fast` is not the profile of a `float` block"
  return { input with native := true }

/-- Packing and projection preserve bits. Only explicit rounded conversions
need the arithmetic profile. No operand acquires the type of a different
representation or of an integer by conversion. -/
private def scalarCall (input : Input) (name : String) (args : List Expr) (span : Span)
    (expected : Option Core.DataType) (visit : Expr → Option Core.DataType → M Value) : M Value := do
  if name == "complex" then
    let [a,b] := args | error span "E_ARITY" "complex expects real and imaginary components"
    let hint := match expected with
      | some (.pure (.complex f)) => some (Core.DataType.pure (.real f))
      | _ => none
    let (re, im) ← if hint.isNone && floatLike a && !floatLike b then do
      let im ← data (← visit b none) span
      pure (← data (← visit a (some im.result.type)) span, im)
    else do
      let re ← data (← visit a hint) span
      pure (re, ← data (← visit b (some re.result.type)) span)
    let .pure (.real f) := re.result.type | error span "E_TYPE" "complex needs two reals of one width"
    return ⟨Complex.pack f re im, none, none⟩
  let [arg] := args | error span "E_ARITY" s!"{name} expects one argument"
  if name == "real_part" || name == "imag_part" then
    let hint := match expected with
      | some (.pure (.real f)) => some (Core.DataType.pure (.complex f))
      | _ => none
    let z ← data (← visit arg hint) span
    let .pure (.complex f) := z.result.type | error span "E_TYPE" s!"{name} needs a complex scalar"
    return ⟨Complex.project f (name == "imag_part") z, none, none⟩
  unless input.native do
    error span "E_OPERATOR"
      s!"`{name}` belongs to `monad::float`; with `use monad::float;`, write a `float NativeFast \{ … }` block around the call"
  if name == "floor_int" then
    let x ← data (← visit arg none) span
    let .pure (.real f) := x.result.type | error span "E_TYPE" "floor_int needs a represented real"
    return ⟨.unary (.scalar f .floor) x ⟨.pure .int, none⟩, none, none⟩
  let x ← data (← visit arg (some (.pure .int))) span
  let f := if name == "f32_of_int" then BinaryFloat.Format.binary32 else .binary64
  return ⟨.unary (.scalar f .ofInt) x ⟨.pure (.real f), none⟩, none, none⟩

private def operands (lookup : OperatorLookup) (op : BinaryOp) (a b : Expr) (span : Span)
    (expected : Option Core.DataType) (visit : Expr → Option Core.DataType → M Value) :
    M (Core.Term × Core.Term) :=
  SourceTyping.operands (m := M) (β := Core.Term) op expected (·.scalar) (some ·.result.type)
    (fun division => do
      if division && !(floatLike a && !floatLike b) then return false
      inferFromRight lookup a b none)
    (fun hint => do data (← visit a hint) span)
    (fun hint => do
      if let some ty := hint then
        if [BinaryOp.add, .sub, .mul].contains op then
          return ← data (← fun state => explained (mixedOperands a ty) (visit b hint state)) span
      data (← visit b hint) span)

/-- Exact scalar methods are closed, pure and keyed by the operands. The
shared elaborator is used by the glyph, its qualified name and import aliases.
Only division embeds a Nat operand when a pair has mixed integer types. -/
private def exactOperator (input : Input) (lookup : OperatorLookup) (op : String) (args : List Expr) (span : Span)
    (expected : Option Core.DataType) (visit : Expr → Option Core.DataType → M Value) (glyph := false) :
    M Value := do
  let native := input.native && glyph
  let expected := expected.filter fun type => Source.Bodies.integerType type || type.scalar
  if op == "neg" then
    let [arg] := args | error span "E_ARITY" "std::operator::neg expects one argument"
    let real := native && (floatLike arg || !(← literalLike lookup arg))
    let hint := if real then expected.filter (·.scalar) else some (.pure .int)
    let v ← data (← fun state => explained (outsideBlock native) (visit arg hint state)) span
    let ty ← match SourceTyping.unary? .neg v.result.type with
      | some ty => pure ty
      | none => do
        let checked ← body (Source.Bodies.expect input.body (some (.pure .int)) v span)
        pure checked.result.type
    if let .pure (.complex f) := ty then
      unless native do error span "E_OPERATOR" representedHelp
      return ← Complex.neg f v
    return ⟨.unary .neg v ⟨ty, none⟩, none, none⟩
  let [a, b] := args | error span "E_ARITY" s!"std::operator::{op} expects two arguments"
  let operator ← match op with
    | "add" => pure BinaryOp.add | "sub" => pure .sub | "mul" => pure .mul | "div" => pure .div
    | _ => error span "E_OPERATOR" "unknown exact operator family"
  let (l, r) ← operands lookup operator a b span expected visit
  if (l.result.type.scalar || r.result.type.scalar) && !native then
    error span "E_OPERATOR" (if glyph then representedHelp else
      s!"`std::operator::{op}` is an operator of `Nat` and `Int`; on `F32<RR>` and `F64<RR>` write the operator itself inside `float NativeFast \{ … }`")
  checkedBinary operator l r span

/-- A minus sign where the context expects an integer type of a fixed width.
In front of a literal it gives the literal with a sign, which the range of
the type admits or not. A type without a sign has no such literal, not even
`-0`: the minus sign is the negation of an `Int` there, as in the checker of
macros and IO. In front of anything else it is the negation of an `Int`,
which the context refuses. -/
private def fixedNegation (input : Input) (lookup : OperatorLookup) (kind : FixedInt) (operand : Expr) (span : Span)
    (expected : Option Core.DataType) (visit : Expr → Option Core.DataType → M Value) : M Value :=
  match integerText? operand with
  | some digits => do
      unless kind.signed do error span "E_TYPE" s!"expected Int, found {kind.label}"
      let term ← body (do
        Source.Bodies.fixedLiteral kind (-Int.ofNat (← Source.Bodies.literalDigits digits operand.span)) span)
      pure ⟨term, none, none⟩
  | none => exactOperator input lookup "neg" [operand] span expected visit true

/-- The path, the arguments and the place of a call. -/
private def callParts? : Expr → Option (Source.Path × List Expr × Span)
  | .call path arguments span => some (path, arguments, span)
  | _ => none

/-- A variable that holds a value of an integer type of a fixed width. -/
private def fixedVariable (ctx : Context) : Expr → Bool
  | .variable name _ => (ctx.find? (·.source.name == name)).any fun binding =>
      binding.target.isNone && binding.family.isNone && binding.source.parameter.result.type.fixed
  | _ => false

/-- The name that a pattern gives a part of the subject that is such a
value: the payload of an option with `Some(name)`, and the value or the error
of a result with `Ok(name)` or `Err(name)`. The subject is a variable. -/
private def fixedPart? (ctx : Context) (subject : Expr) (pattern : Pattern) : Option String :=
  match subject with
  | .variable name _ => (ctx.find? (·.source.name == name)).bind fun binding =>
      if binding.target.isSome || binding.family.isSome then none else
        match binding.source.parameter.result.type, pattern with
        | .pure (.option (.fixed _)), .present (.bind bound _) _ => some bound
        | .pure (.result (.fixed _) _), .success (.bind bound _) _ => some bound
        | .pure (.result _ (.fixed _)), .failure (.bind bound _) _ => some bound
        | .pure .ioError, .fault "Os" (.bind bound _) _ => some bound
        | _, _ => none
  | _ => none

private def variableName? : Expr → Option String
  | .variable name _ => some name
  | _ => none

/-- An expression with a value of an integer type of a fixed width as one of
its results: a variable that holds one, a block that ends with it, a
conditional or a `match` with it in a branch, or a `match` on an option or a
result with such a part whose arm gives that part. The expression has its type without
the context, so `int` reads it without the type that it gives a literal.
`depth` bounds the nesting that the function follows. -/
private def fixedResult (ctx : Context) : Nat → Expr → Bool
  | 0, _ => false
  | depth + 1, expr => match expr with
    | .variable .. => fixedVariable ctx expr
    | .block (.mk _ result _) _ => fixedResult ctx depth result
    | .branch _ (.mk _ yes _) (.mk _ no _) _ => fixedResult ctx depth yes || fixedResult ctx depth no
    | .matchE scrutinee patterns values _ =>
        values.any (fixedResult ctx depth) ||
          (patterns.zip values).any fun (pattern, value) =>
            (fixedPart? ctx scrutinee pattern).isSome && fixedPart? ctx scrutinee pattern == variableName? value
    | _ => false

/-- An expression whose results are variables and calls alone, through blocks,
conditionals and `match`. No literal is among its results, so the type that
a context gives a literal changes nothing in it: the expression has its type
without one. A call of an exact operator by name, such as `add(2, 3)`, has
literals as operands and is left out. `depth` bounds the nesting that the
function follows. -/
private def ownType : Nat → Expr → Bool
  | 0, _ => false
  | depth + 1, expr => match expr with
    | .variable .. => true
    | .call path .. => !(path.path.getLast?.any (["add", "sub", "mul", "neg", "div"].contains ·))
    | .block (.mk _ result _) _ => ownType depth result
    | .branch _ (.mk _ yes _) (.mk _ no _) _ => ownType depth yes && ownType depth no
    | .matchE _ _ values _ => values.all (ownType depth)
    | .propagate operand _ => ownType depth operand
    | _ => false

/-- Whether the operand of a `?` takes its type from its context: a call of `Ok`
or `Err`, or an expression whose first result is one. Another operand has the
type of its own error, which the function must return. -/
private def untypedResult : Nat → Expr → Bool
  | 0, _ => false
  | depth + 1, expr => match expr with
    | .call ⟨[name], _⟩ .. => name == "Ok" || name == "Err"
    | .block (.mk _ result _) _ | .branch _ (.mk _ result _) _ _ => untypedResult depth result
    | .matchE _ _ (first :: _) _ | .expansion _ first _ => untypedResult depth first
    | _ => false

/-- `operand?`: the value of `Ok`. The `let` of the operand has a mark, and the
early return with the error is the work of `EarlyReturn`, which makes control
flow from the marks. -/
private def propagate (input : Input) (operand : Core.Term) (span : Span) : M Value := do
  let .pure (.result value failure) := operand.result.type
    | error span "E_TYPE" "the operand of ? must be a Result"
  unless input.returns.any (·.failure == failure) do
    let label ← body (Source.Bodies.typeLabel input.body (.pure failure))
    error span "E_RESULT" s!"? needs a Result return with error type {label}"
  let symbol ← fresh
  modify fun state => { state with propagated := state.propagated.insert symbol span }
  return ⟨.letE symbol operand
    (.unary (.successValue value failure) (.variable symbol operand.result) ⟨.pure value, none⟩), none, none⟩

/-- A value of an integer type of a fixed width. -/
private def Value.fixedData (value : Value) : Bool :=
  value.target.isNone && value.family.isNone && value.term.result.type.fixed

/-- Where control goes from a sequence of statements inside a loop or an `if`. -/
private structure Exits where
  /-- After the last statement, whose place is the end of the sequence. -/
  after : Span → Context → M Core.Flow
  /-- `break`, with its value. -/
  leave : Option (Input → Option Expr → Span → Context → M Core.Flow) := none
  /-- `continue` -/
  next : Option (Span → Context → M Core.Flow) := none

/-- What one statement adds in front of the rest of its block. -/
private inductive Piece where
  | binding (symbol : Nat) (value : Core.Term)
  | region (label : Nat) (parameters : List Core.Parameter) (flow : Core.Flow)

private def Piece.term : Piece → Core.Term → Core.Term
  | .binding symbol value, rest => .letE symbol value rest
  | .region label parameters flow, rest => .region label parameters flow rest

private def Piece.flow : Piece → Core.Flow → Core.Flow
  | .binding symbol value, rest => .letE symbol value rest
  | .region label parameters flow, rest => .join label parameters rest flow

/-- The current values of variables, in the order of the context. -/
private def Context.current : Context → Context → List Core.Term
  | binding :: ctx, changed :: rest =>
    if binding.source.name == changed.source.name then
      .variable binding.source.parameter.symbol binding.source.parameter.result :: current ctx rest
    else current ctx (changed :: rest)
  | _, _ => []

/-- Every jump carries all its variables, so each one costs their number. -/
private def jump (label : Nat) (values : List Core.Term) (span : Span) : M Core.Flow := do
  charge (1 + values.length) span
  return .jump label values

/-- New symbols for variables whose values meet or repeat. -/
private def renewed (variables : Context) : M (List (String × Core.Parameter)) :=
  variables.mapM fun binding => do
    return (binding.source.name, ⟨← fresh, binding.source.parameter.result⟩)

/-- Loops and `if` statements carry plain values only, and may run again. An
object of the geometry has one identity for each place that creates it. -/
private def confined (input : Input) (term : Core.Term) (span : Span) : M Core.Term := do
  unless (Core.Typing.allocatedSerials input.body.declarations term).isEmpty do
    error span "E_UNSUPPORTED" "a loop or an `if` statement cannot create geometric objects; create them before it"
  return term

private def mutableType (type : Core.DataType) : Bool :=
  match type with
  | .pure .unit => false
  | .pure _ => true
  | _ => false

/-- A variable that a statement here can assign. -/
private def assignable (ctx : Context) (name : String) (span : Span) : M Binding := do
  let span := { span with «end» := span.start + name.utf8ByteSize }
  let some binding := ctx.find? (·.source.name == name)
    | error span "E_NAME" s!"unknown variable '{name}'; declare it with `let mut {name} = …;`"
  match binding.access with
  | .mutable => return binding
  | .outer =>
    error span "E_UNSUPPORTED"
      s!"an assignment inside an expression cannot change '{name}'; write the assignment as a statement"
  | .parameter =>
    let copy := if name == "m" then "k" else "m"
    error span "E_TYPE"
      s!"cannot assign to '{name}'; a parameter does not change; copy it to a variable of another name, such as `let mut {copy} = {name};`"
  | .fixed | .literal _ =>
    error span "E_TYPE"
      s!"cannot assign to '{name}'; only a variable that `let mut` declares can change"

/-- What a diagnostic can say about the binding of a `let`. -/
private def bound (annotation : Option FnType) (value : Expr) : Access :=
  match annotation, value with
  | none, .integer text _ => .literal text
  | _, _ => .fixed

/-- A binding whose literal would be a `Nat` with an annotation. No conversion
from `Int` to `Nat` exists, so another expression gets no advice. -/
private def annotationNote (ctx : Context) (expr : Expr) (expected : Option Core.DataType)
    (value : Core.Term) : List DiagnosticNote :=
  match expr, expected with
  | .binary "/" _ (.integer digits span) _, some (.pure .nat) =>
    match value with
    | .binary .div l (.integer _) _ =>
      if l.result.type != .pure .nat then [] else
        let literal := if digits.length ≤ 24 then digits else "the divisor"
        let sample := if digits.length ≤ 24 then digits else "2"
        [{ span, message := s!"help: `{literal}` is an `Int` in a division, so the quotient is an `Int`; bind a `Nat` first, as in `let divisor: Nat = {sample};`" }]
    | _ => []
  | .variable name _, some (.pure .nat) => match ctx.find? (·.source.name == name) with
    | some { source, access := .literal value, .. } =>
      [{ span := source.span, message := s!"help: annotate the binding: `let {name}: Nat = {value};`" }]
    | _ => []
  | _, _ => []

/-- Where a `write_line_or_exit` can stand. -/
private def misplacedPrint : String :=
  "`write_line_or_exit` is allowed only as a statement of a stream callback, at its top level or in a statement loop or conditional"

/-- Record that the program writes the value of `symbol` each time that it
binds it. -/
private def print (input : Input) (value : Value) (symbol : Nat) (span : Span) : M Unit := do
  let label := Source.Diagnostics.typeLabel input.body.declarations input.body.geometry {}
  let refused := match value.target, value.family with
    | some selected, _ => some (selected.signature.formatAt label Limits.typeNesting)
    | _, some ref => some s!"fn family {ref.target.owner.qualified}"
    | _, _ => if Core.Observation.displayable value.term.result.type then none else some (label value.term.result.type)
  if let some label := refused then
    error span "E_TYPE" s!"`write_line_or_exit` cannot display a value of type {label}; it displays Int, Nat, Bool, Unit, Pair and represented real values"
  if (← get).active.head?.any (fun k => input.entry == some k.definition) then
    modify fun state => { state with printed := symbol :: state.printed }

private def misplaced (word : String) (span : Span) : M α :=
  error span "E_UNSUPPORTED"
    s!"`{word}` is allowed only among the statements of a loop body, not inside an expression or outside a loop"

/-- Charge the check that a loop ends, for the paths that it reads at `width`. -/
private def loopPaths (width : Nat) (labels : Std.HashSet Nat) (parameters : List Core.Parameter)
    (start : Core.Termination.State) (body : Core.Flow) (span : Span) : M (List Loops.Path) := do
  charge (width * (parameters.length + Loops.reading body)) span
  let paths := Loops.paths width labels start body
  charge (Loops.comparing paths) span
  return paths

/-- The proposal for the measures of a loop, or the first repeat path without
evidence. Nothing here is trusted: the type audit checks the finished loop. -/
private def rankOf (ctx variables : Context) (parameters : List Core.Parameter)
    (repeats : List (Nat × Span)) (body : Core.Flow) (span : Span) : M (List Core.Measure) := do
  if repeats.isEmpty then return []
  let labels := Std.HashSet.ofList (repeats.map Prod.fst)
  let start := Core.Termination.header (Core.Termination.variables ctx.parameters parameters body)
  let mut failure : Option ((Loops.Path × Loops.Lack) × Bool) := none
  for (width, focus) in Core.Termination.searches (repeats.map Prod.fst) parameters body do
    let paths ← loopPaths width labels parameters { start with focus } body span
    let candidates := Loops.candidates Limits.loopProposals start parameters paths
    let mut table := []
    for measure in candidates.take Limits.loopProposals do
      charge (Loops.comparing paths) span
      let effects := paths.map (Loops.effect parameters · measure)
      if effects.all (· == .less) then return [measure]
      table := table ++ [(measure, effects)]
    let rank := Loops.cover Loops.measures table
    let some lack := Loops.lack start parameters paths rank table | return rank
    failure := some (lack, decide (candidates.length > Limits.loopProposals))
  let some ((path, lack), limited) := failure | return []
  if limited then
    error span "E_LIMIT" (s!"the compiler tries at most {Limits.loopProposals} bounds from the conditions of a loop " ++
      "to show that it ends; make the comparison that ends the loop its first one")
  let place := ((repeats.find? (·.1 == path.exit.label)).map Prod.snd).getD span
  let name (symbol : Nat) : Option String :=
    (((variables.zip parameters).find? (·.2.symbol == symbol)).map (·.1.source.name)) <|>
      ((ctx.find? (·.source.parameter.symbol == symbol)).map (·.source.name))
  let fail (place : Span) (message : String) (help : Bool) : M (List Core.Measure) :=
    Compiler.body <| Source.Bodies.fail place "E_TERMINATION" ("termination could not be established: " ++ message)
      (if help then [{ span, message := "help: when you know an upper bound for the number of steps, " ++
        "write `for _ in 0..bound { if done { break; } … }`" }] else [])
  if path.exit.state.merged then
    return ← fail place (s!"the check combined paths at its limit of {Core.Termination.limit} paths; " ++
      "move unrelated statements after the update or into a function") true
  let atoms := parameters.map fun p => Core.Termination.Atom.header p.symbol
  if path.exit.state.size > Core.Termination.premises &&
      (Core.Termination.near 3 path.index atoms []).length == Core.Termination.premises then
    return ← fail place (s!"one proof reads at most {Core.Termination.premises} relations; " ++
      "move other computations after the update or into a function") true
  match lack with
  | .check measure =>
    let check := (Loops.comparison name measure).getD "a bound"
    fail place s!"the next iteration starts here without the check `{check}`; every path must make it" false
  | .zero symbol =>
    let counter := (name symbol).getD "the variable"
    fail place (s!"a `Nat` stays at zero, so this path can repeat forever when `{counter}` is 0; " ++
      s!"it must continue only while `{counter} > 0`") false
  | .step measure elsewhere =>
    let expression := (Loops.expression name measure).getD "the bound"
    fail place (s!"the next iteration starts here without evidence that `{expression}` got smaller; " ++
      "every path must make it smaller") !elsewhere
  | .counter =>
    fail span ("this loop has no condition that bounds a number that it changes; compare a `let mut` " ++
      "variable of type `Nat` or `Int` with a number or with a variable that the loop does not assign") true

mutual
  def expression : Nat → Input → Namespace.Scope → Context → Expr → Option Core.DataType → M Value
    | 0, _, _, _, expr, _ => checkingBudgetExceeded expr.span
    | fuel + 1, whole, scope, ctx, expr, expected => do
      -- The expansion of a macro call stands where the call stands, like an
      -- expression in parentheses.
      if let .expansion _ inner _ := expr then
        return ← expression fuel whole scope ctx inner expected
      -- Only the arms and blocks of an expression at the end of a block are
      -- still a part of that block.
      let input := whole.operand
      let span := expr.span
      let value ← match expr with
      | .integer value _ => do
          let term ← body (do
            let term ← Source.Bodies.integerLiteral value span expected
            Source.Bodies.expect input.body expected term span)
          pure ⟨term, none, none⟩
      | .float value _ => pure ⟨← realLiteral value false span expected, none, none⟩
      | .boolean value _ => pure ⟨.boolean value, none, none⟩
      | .unit _ => pure ⟨.unit, none, none⟩
      | .variable name _ => do
          if let some binding := ctx.find? (fun binding => binding.source.name == name) then
            checkOperatorOwner ⟨[name], span⟩ binding.operatorOwner?
            if binding.target.isSome || binding.family.isSome then pure ⟨.unit, binding.target, binding.family⟩
            else pure ⟨.variable binding.source.parameter.symbol binding.source.parameter.result, none, none⟩
          else if (← constructorAt input scope "None" ⟨[name], span⟩) then
            let some (.pure (.option payload)) := expected
              | error span "E_TYPE" "`None` takes its type from its context; help: give the type, as in `let value: Option<Int> = None;`"
            pure ⟨.unary (.absent payload) .unit ⟨.pure (.option payload), none⟩, none, none⟩
          else resolveValue input scope ⟨[name], span⟩
      | .functionValue path _ => do
          refuseTextPath path
          if let some kind ← kindConstant? input scope ctx path then pure ⟨kind, none, none⟩
          else if let some name ← faultName? input scope ctx path then
            if name == "from" then error span "E_ARITY" "IOError::from expects 1 argument, found 0"
            let tag ← faultOf name span
            if tag.part?.isSome then error span "E_ARITY" s!"IOError::{name} expects 1 argument, found 0"
            pure ⟨.unary (.fault tag) .unit ⟨.pure .ioError, none⟩, none, none⟩
          else resolveValue input scope path
      | .lifted id _ => do
          let definition ← prepared input id span
          unless definition.definition.isLambda do error span "E_INTERNAL_FUNCTION" "lifted reference does not name a lambda"
          pure ⟨.unit, some (← concrete input id span), none⟩
      | .lambda .. => error span "E_INTERNAL_FUNCTION" "lambda was not lifted"
      | .finiteLookup table args _ => finiteCall input scope table args (fun arg => expression fuel input scope ctx arg none)
      | .finiteCall path indices args _ => do
          if let [name] := path.path then
            if ctx.any (·.source.name == name) then error path.span "E_TYPE" "local values take no finite static indices"
          let target ← body (Source.Bodies.lookupPath input.body.index scope path)
          checkOperatorOwner path target.owner
          let some (_, template) := input.templates[target.owner]? | error path.span "E_TYPE" "function has no static finite binders"
          invokeFinite input scope path target template (some indices) args (fun arg => expression fuel input scope ctx arg none)
      | .call path arguments _ => call fuel input scope ctx path arguments span expected
      | .invoke callee arguments _ => do
          let callee ← expression fuel input scope ctx callee none
          let value ← match callee.family with
            | some ref => invokeFamily fuel input scope ctx ref arguments span expected
            | none => do invokeTarget fuel input scope ctx (← target callee span) arguments span
          let symbol ← fresh
          pure (wrap [(symbol, callee.term)] value)
      | .unary "-" operand _ => match floatText? operand with
          | some value => pure ⟨← realLiteral value true span expected, none, none⟩
          | none => match Source.Bodies.fixedType? expected with
            | some kind => fixedNegation input (literalOperator input scope ctx) kind operand span expected (expression fuel input scope ctx)
            | none => exactOperator input (literalOperator input scope ctx) "neg" [operand] span expected (expression fuel input scope ctx) true
      | .unary "!" operand _ => do
          let value ← data (← expression fuel input scope ctx operand (some (.pure .bool))) span
          pure ⟨.unary .not value ⟨.pure .bool, none⟩, none, none⟩
      | .unary _ _ _ => error span "E_OPERATOR" "unsupported unary operator"
      | .binary "+" l r _ => exactOperator input (literalOperator input scope ctx) "add" [l,r] span expected (expression fuel input scope ctx) true
      | .binary "-" l r _ => exactOperator input (literalOperator input scope ctx) "sub" [l,r] span expected (expression fuel input scope ctx) true
      | .binary "*" l r _ => exactOperator input (literalOperator input scope ctx) "mul" [l,r] span expected (expression fuel input scope ctx) true
      | .binary "/" l r _ => exactOperator input (literalOperator input scope ctx) "div" [l,r] span expected (expression fuel input scope ctx) true
      | .binary operator left right _ => do
          let some operator := BinaryOp.ofString? operator | error span "E_OPERATOR" "unsupported binary operator"
          let boolean := operator == .and || operator == .or
          let hint := if boolean then some (Core.DataType.pure .bool) else none
          let (left, right) ← operands (literalOperator input scope ctx) operator left right span hint
            (expression fuel input scope ctx)
          if (left.result.type.scalar || right.result.type.scalar) && !input.native then
            error span "E_OPERATOR" representedHelp
          -- Two kinds of an IO error are equal where their tags are.
          if (operator == .eq || operator == .ne) && left.result.type == .pure (.code .errorKind) &&
              right.result.type == .pure (.code .errorKind) then
            checkedBinary operator (decoded .errorKind left) (decoded .errorKind right) span
          else checkedBinary operator left right span
      | .branch condition yes no _ => do
          let condition ← data (← expression fuel input scope ctx condition (some (.pure .bool))) span
          let (yes, no) ← if ← inferFromElse (literalOperator input scope ctx) yes no expected then do
            let no ← block fuel whole scope ctx no none
            let yes ← block fuel whole scope ctx yes (if no.target.isSome || no.family.isSome then none else some no.term.result.type)
            pure (yes, no)
          else do
            let yes ← block fuel whole scope ctx yes expected
            let no ← block fuel whole scope ctx no (if yes.target.isSome || yes.family.isSome then none else expected.or (some yes.term.result.type))
            pure (yes, no)
          let family ← match yes.family, no.family with
            | none, none => pure none
            | some left, some right => do
                unless left.target == right.target do
                  error span "E_STATIC_CALL" "function-valued branches must resolve to the same static family"
                pure (some left)
            | _, _ => error span "E_TYPE" "branches require the same static function family"
          let selected ← match yes.target, no.target with
            | none, none => pure none
            | some a, some b => do
                sameSignature a.signature b.signature span
                if a.name == b.name then pure (some a)
                else if (← get).audit && (match a.name, b.name with | .probe _, _ | _, .probe _ => true | _, _ => false) then
                  some <$> probe a.signature
                else error span "E_STATIC_CALL" "function-valued branches must resolve to the same static target"
            | _, _ => error span "E_TYPE" "branches must both return data or the same Fn type"
          let yes := match expected with | some type => Core.Term.ascribe type yes.term | none => yes.term
          let no := match expected with | some type => Core.Term.ascribe type no.term | none => no.term
          unless yes.result.type == no.result.type do error span "E_TYPE" "branches require the same data type"
          let reference ← match yes.result.type with
            | .object type =>
              if yes.result.reference == no.result.reference then pure yes.result.reference
              else some <$> body (Source.Bodies.freshObject type span "if merge of distinct objects")
            | _ => pure none
          pure ⟨.branch condition yes no ⟨yes.result.type, reference⟩, selected, family⟩
      | .block value _ => block fuel whole scope ctx value expected
      | .loopE body _ => do
          unless whole.tail do
            error span "E_UNSUPPORTED" "a `loop` with a value is allowed only as the whole value of a `let` or an assignment, or at the end of a block"
          let label ← fresh
          let (flow, type) ← valued fuel input scope ctx body span [] expected label
          let parameter : Core.Parameter := ⟨← fresh, ⟨type, none⟩⟩
          pure ⟨.region label [parameter] flow (.variable parameter.symbol parameter.result), none, none⟩
      | .matchE scrutinee patterns values _ => do
          let read ← data (← expression fuel input scope ctx scrutinee none) scrutinee.span
          let some type := (match read.result.type with
              | .pure .bool => some Core.PureType.bool
              | .pure (.option payload) => some (.option payload)
              | .pure (.result value error) => some (.result value error)
              | .pure .ioError => some .ioError
              | _ => none)
            | error scrutinee.span "E_TYPE"
                s!"`match` reads a `Bool`, an `Option`, a `Result` or an `IOError`; the value has {Arms.label read.result.type}"
          if patterns.isEmpty then error span "E_MATCH" "empty match"
          let symbol ← fresh
          let subject := Core.Term.variable symbol read.result
          let mut earlier : List Pattern := []
          let mut hint := expected
          let mut arms : List (Option Core.Term × Core.Term) := []
          for (pattern, value) in patterns.zip values do
            let (test, bound, added) ← Arms.plan input scope ctx subject subject pattern
            if Arms.shadowed (some type) earlier pattern then error pattern.span "E_MATCH" "unreachable match arm"
            earlier := earlier ++ [pattern]
            let arm ← data (← expression fuel input scope (ctx ++ added) value hint) value.span
            let arm := match expected with | some type => Core.Term.ascribe type arm | none => arm
            body (Source.Bodies.checkEscape input.body ctx.data arm.result.type value.span)
            if hint.isNone then hint := some arm.result.type
            arms := arms ++ [(test, .scope (bound.foldr (fun (symbol, term) rest => .letE symbol term rest) arm))]
          unless Arms.covers type patterns do error span "E_MATCH" "nonexhaustive match"
          let some (_, last) := arms.getLast? | error span "E_MATCH" "empty match"
          unless arms.all (·.2.result.type == last.result.type) do
            error span "E_TYPE" "the arms of a `match` require the same data type"
          let reference ← match last.result.type with
            | .object type =>
              if arms.all (·.2.result.reference == last.result.reference) then pure last.result.reference
              else some <$> body (Source.Bodies.freshObject type span "match merge of distinct objects")
            | _ => pure none
          let result : Core.Result := ⟨last.result.type, reference⟩
          -- The patterns cover the type, so the last arm needs no test.
          let chosen := arms.dropLast.foldr (fun (test, arm) rest => match test with
            | some test => .branch test arm rest result
            | none => arm) last
          pure ⟨.letE symbol read chosen, none, none⟩
      | .pack annotation witness fields _ => do
          let (application, witness) ← match annotation with
            | .inferredPackage => do
              let witness ← data (← expression fuel input scope ctx witness none) span
              pure (← body (Source.Bodies.legacyPackage input.body witness span), witness)
            | _ => do
              let .package application ← body (Source.Bodies.type input.body scope ctx.data annotation span)
                | error span "E_TYPE" "pack annotation must name an existential package"
              let some shape := input.body.declarations.package? application | error span "E_TYPE" "unknown package case"
              pure (application, ← data (← expression fuel input scope ctx witness (some (.object shape.witnessType))) span)
          let fields ← fields.mapM fun field => do data (← expression fuel input scope ctx field none) span
          unless Core.Typing.PackageTyping input.body.declarations application witness.result (fields.map Core.Term.result) do
            body (Source.Bodies.endpointFailure input.body (witness.result :: fields.map Core.Term.result) span
              "package fields do not match the exact witness and ordered field contract")
          pure ⟨.pack application witness fields, none, none⟩
      | .vector .literal items _ => do
          -- The vector without an item, then one step for each item in order.
          unless items.length ≤ Limits.sourceNesting do
            error span "E_LIMIT" s!"a vector literal has at most {Limits.sourceNesting} items"
          let type : Core.Result := ⟨.pure (.vec .int), none⟩
          let mut term : Core.Term := .unary (.emptyVec .int) .unit type
          for item in items do
            let value ← data (← expression fuel input scope ctx item (some (.pure .int))) item.span
            unless value.result.type == .pure .int do
              error item.span "E_TYPE" s!"an item of a vector is an `Int`; the value has {Arms.label value.result.type}"
            term := .binary .push term value type
          pure ⟨term, none, none⟩
      | .vector .length [subject] _ => do
          vectorLength (← data (← expression fuel input scope ctx subject none) subject.span) span
      | .vector .index [subject, index] _ | .vector .get [subject, index] _ => do
          let subject ← data (← expression fuel input scope ctx subject none) subject.span
          vectorItem subject (← data (← expression fuel input scope ctx index none) index.span) span
      | .vector .. => error span "E_INTERNAL_FUNCTION" "a vector form has one or two operands"
      | .text (.literal spelling) [] _ => textLiteral spelling span
      | .text .byteLength [subject] _ => do
          textLength .byteLength "byte_len" (← data (← expression fuel input scope ctx subject none) subject.span) span
      | .text .scalarLength [subject] _ => do
          textLength .scalarLength "scalar_len" (← data (← expression fuel input scope ctx subject none) subject.span) span
      | .text .boundary [subject, index] _ => do
          let subject ← data (← expression fuel input scope ctx subject none) subject.span
          textBoundary subject (← data (← expression fuel input scope ctx index none) index.span) span
      | .text .. => error span "E_INTERNAL_FUNCTION" "a string form has no operand, one or two"
      | .propagate operand _ => do
          let hint := if untypedResult fuel operand then do
              let .pure value ← expected | none
              some (Core.DataType.pure (.result value (← input.returns).failure))
            else none
          propagate input (← data (← expression fuel input scope ctx operand hint) operand.span) span
      | .macroCall callee _ =>
          -- The kernel expands the calls of a file with tokens before this
          -- checker reads its functions. A request without the tokens of the
          -- file holds the call as the source has it, and no driver makes one.
          error span "E_PROTOCOL" s!"the macro call `{callee.name}!` has no expansion: the request has no tokens of its file"
      | .expansion .. => error span "E_INTERNAL_FUNCTION" "the expansion of a macro call was not read"
      expect input expected value span fun _ => annotationNote ctx expr expected value.term

  def call : Nat → Input → Namespace.Scope → Context → Source.Path → List Expr → Span → Option Core.DataType → M Value
    | 0, _, _, _, _, _, span, _ => checkingBudgetExceeded span
    | fuel + 1, input, scope, ctx, path, arguments, span, expected => do
      refuseTextPath path
      if let [name] := path.path then
        if ["f32_of_int", "f64_of_int", "floor_int", "complex", "real_part", "imag_part"].contains name then
          return ← scalarCall input name arguments span expected (expression fuel input scope ctx)
      if path.path == ["int"] then
        let [argument] := arguments | error span "E_ARITY" s!"int expects 1 argument, found {arguments.length}"
        -- A `Nat` is the type that the context gives a literal. A call has
        -- its own type, and so has an expression with a variable of an
        -- integer type of a fixed width as a result, and an expression
        -- without a literal among its results. A value of such a type
        -- converts as well. A call takes the steps of `expression`.
        let hint : Option Core.DataType := some (.pure .nat)
        let operand ← match callParts? argument with
          | some (inner, innerArguments, place) => do
              let value ← call fuel input.operand scope ctx inner innerArguments place hint
              if value.fixedData then pure value
              else expect input.operand hint value place fun _ => annotationNote ctx argument hint value.term
          | none =>
              if fixedResult ctx 8 argument || ownType 8 argument then do
                let value ← expression fuel input scope ctx argument none
                if value.fixedData then pure value
                else expect input.operand hint value argument.span fun _ => annotationNote ctx argument hint value.term
              else expression fuel input scope ctx argument hint
        let value ← data operand span
        if let .pure (.fixed kind) := value.result.type then
          return ⟨.unary (.widen kind) value ⟨.pure .int, none⟩, none, none⟩
        return ⟨.natToInt value, none, none⟩
      -- A constructor of an IO error with its part.
      if let some name ← faultName? input scope ctx path then
        -- `IOError::from` keeps an IO error and makes one of a kind.
        if name == "from" then
          let [argument] := arguments
            | error span "E_ARITY" s!"IOError::from expects 1 argument, found {arguments.length}"
          let value ← data (← expression fuel input scope ctx argument none) argument.span
          match value.result.type with
          | .pure .ioError => return ⟨value, none, none⟩
          | .pure (.code .errorKind) => return ⟨.unary (.fault .kind) value ⟨.pure .ioError, none⟩, none, none⟩
          | type =>
            error argument.span "E_TYPE"
              s!"`IOError::from` takes an `ErrorKind` or an `IOError`; the value has {Arms.label type}"
        let tag ← faultOf name span
        let some part := tag.part?
          | error span "E_ARITY" s!"IOError::{name} holds no value; write `IOError::{name}`"
        let [argument] := arguments
          | error span "E_ARITY" s!"IOError::{name} expects 1 argument, found {arguments.length}"
        let value ← data (← expression fuel input scope ctx argument (some (.pure part.type))) argument.span
        unless value.result.type == .pure part.type do
          error argument.span "E_TYPE"
            s!"`IOError::{name}` holds a value of type `{part.type.label}`; the value has {Arms.label value.result.type}"
        return ⟨.unary (.fault tag) value ⟨.pure .ioError, none⟩, none, none⟩
      if path.path == ["pair"] then
        let [first, second] := arguments | error span "E_ARITY" "pair expects two arguments"
        let first ← data (← expression fuel input scope ctx first none) span
        let second ← data (← expression fuel input scope ctx second none) span
        let some element := SourceTyping.pairElement? first.result.type second.result.type
          | error span "E_TYPE" "pair operands must independently infer the same Nat or Int type"
        return ⟨.pair element first second, none, none⟩
      if path.path == ["pair_first"] || path.path == ["pair_second"] then
        let [argument] := arguments | error span "E_ARITY" "pair projection expects one argument"
        let value ← data (← expression fuel input scope ctx argument none) span
        let .pure (.pair element) := value.result.type | error span "E_TYPE" "pair projection requires a homogeneous Pair"
        return ⟨.project element (path.path == ["pair_first"]) value, none, none⟩
      -- `len` and `get` read a vector where nothing else has the name.
      if !(ctx.any (·.source.name == "len")) && (← constructorAt input scope "len" path) then
        let [argument] := arguments | error span "E_ARITY" s!"len expects 1 argument, found {arguments.length}"
        return ← vectorLength (← data (← expression fuel input scope ctx argument none) argument.span) span
      if !(ctx.any (·.source.name == "get")) && (← constructorAt input scope "get" path) then
        let [subject, index] := arguments | error span "E_ARITY" s!"get expects 2 arguments, found {arguments.length}"
        let subject ← data (← expression fuel input scope ctx subject none) subject.span
        return ← vectorItem subject (← data (← expression fuel input scope ctx index none) index.span) span
      if !(ctx.any (·.source.name == "Some")) && (← constructorAt input scope "Some" path) then
        let [argument] := arguments | error span "E_ARITY" s!"Some expects 1 argument, found {arguments.length}"
        let value ← data (← expression fuel input scope ctx argument (expected.bind Core.DataType.payload?)) span
        let .pure payload := value.result.type
          | error span "E_UNSUPPORTED" s!"the payload of an option is {Core.heldTypes}"
        unless (Core.PureType.option payload).admitted do
          error span "E_UNSUPPORTED" (Core.unsupportedOption (.option payload))
        -- A type of the source has this limit in its text. `Some` builds a
        -- type without a text, and each `Some` adds one level.
        unless levels (.option payload) ≤ Limits.typeNesting do
          error span "E_LIMIT" s!"type nesting exceeds the supported limit of {Limits.typeNesting}"
        return ⟨.unary .present value ⟨.pure (.option payload), none⟩, none, none⟩
      if !(ctx.any (·.source.name == "Ok")) && (← constructorAt input scope "Ok" path) then
        let [argument] := arguments | error span "E_ARITY" s!"Ok expects 1 argument, found {arguments.length}"
        let some (valueT, errorT) := expected.bind Core.DataType.parts?
          | error span "E_TYPE" ("`Ok` takes the type of its error from its context; " ++
              "help: give the type, as in `let value: Result<Int, Int> = Ok(1);`")
        let value ← data (← expression fuel input scope ctx argument (some (.pure valueT))) span
        let .pure valueT := value.result.type
          | error span "E_UNSUPPORTED" s!"the value and the error of a result are {Core.heldTypes}"
        return ← resultValue valueT errorT (.success errorT) value span
      if !(ctx.any (·.source.name == "Err")) && (← constructorAt input scope "Err" path) then
        let [argument] := arguments | error span "E_ARITY" s!"Err expects 1 argument, found {arguments.length}"
        let some (valueT, errorT) := expected.bind Core.DataType.parts?
          | error span "E_TYPE" ("`Err` takes the type of its value from its context; " ++
              "help: give the type, as in `let value: Result<Int, Int> = Err(1);`")
        let value ← data (← expression fuel input scope ctx argument (some (.pure errorT))) span
        let .pure errorT := value.result.type
          | error span "E_UNSUPPORTED" s!"the value and the error of a result are {Core.heldTypes}"
        return ← resultValue valueT errorT (.failure valueT) value span
      if let [name] := path.path then
        if let some binding := ctx.find? (fun binding => binding.source.name == name) then
          checkOperatorOwner path binding.operatorOwner?
          if let some ref := binding.family then return ← invokeFamily fuel input scope ctx ref arguments span expected
          let some selected := binding.target | error span "E_TYPE" "a data value is not callable"
          return ← invokeTarget fuel input scope ctx selected arguments span
      if Source.Bodies.legacyFallback input.body scope path then
        let name := path.path.head!
        let (base, arguments) ← if name == "Affine" || name == "Base" then do
          let (marker, rest) ← match arguments with
            | .variable id place :: rest => pure ((⟨[id], place⟩ : Source.Path), rest)
            | .functionValue path _ :: rest => pure (path, rest)
            | _ => error span "E_RING" "Affine/Base requires a coefficient marker or module path"
          pure (some (← body (Source.Bodies.legacyMarker input.body scope ctx.data marker)), rest)
        else pure (none, arguments)
        let hint := if name == "Affine" then some (Core.DataType.pure .nat) else none
        let values ← arguments.mapM fun argument => do data (← expression fuel input scope ctx argument hint) span
        return ⟨← body (Source.Bodies.emitLegacy input.body ctx.data name base values span), none, none⟩
      let resolved ← body (Source.Bodies.lookupPath input.body.index scope path
        (Source.Bodies.retiredCall path ∘ Source.Bodies.arithmeticNote path))
      checkOperatorOwner path resolved.owner
      if let some (_, template) := input.templates[resolved.owner]? then
        return ← invokeFinite input scope path resolved template none arguments (fun arg => expression fuel input scope ctx arg none)
      if resolved.owner.scope == Namespace.operatorScope && resolved.kind == .generic then
        return ← exactOperator input (literalOperator input scope ctx) resolved.owner.name arguments span expected (expression fuel input scope ctx)
      if resolved.kind == .generic then
        return ← invokeFamily fuel input scope ctx (← familyRef scope path resolved) arguments span expected
      if resolved.kind == .indexedDeclaration then
        let some binding := input.body.declarations.primitive? resolved.owner | error span "E_TYPE" "declaration is not a primitive"
        let arity := binding.arity input.body.declarations.indexed
        unless arguments.length == arity do error span "E_ARITY" "wrong primitive argument count"
        let values ← arguments.zipIdx.mapM fun (argument, position) => do
          data (← expression fuel input scope ctx argument (binding.argumentHint position)) span
        modify fun state => { state with body := { state.body with references := ⟨scope, path, resolved⟩ :: state.body.references } }
        return ⟨← body (Source.Bodies.emitPrimitive input.body ctx.data resolved.owner values span), none, none⟩
      -- Charge the named-call lookup separately from path classification, as
      -- the program-wide namespace work contract requires.
      let named ← body (Source.Bodies.lookupPath input.body.index scope path)
      let id ← resolveOrdinary input scope path named
      invokeDefinition fuel input scope ctx id arguments span none

  def invokeFamily : Nat → Input → Namespace.Scope → Context → FamilyRef → List Expr → Span → Option Core.DataType → M Value
    | 0, _, _, _, _, _, span, _ => checkingBudgetExceeded span
    | fuel + 1, input, scope, ctx, ref, arguments, span, expected => do
      let some family := input.dispatch.families[ref.target.owner]?
        | error span "E_STAGE" "function has no checked finite dispatch environment"
      unless arguments.length == family.raw.params.length do error span "E_ARITY" "wrong generic argument count"
      let values ← if ref.target.owner.scope == Namespace.operatorScope then do
        let op ← exactOperator input (literalOperator input scope ctx) ref.target.owner.name arguments span expected
          (expression fuel input scope ctx)
        match op.term with
        | .unary _ a _ => pure [Value.mk a none none]
        | .binary _ a b _ => pure [Value.mk a none none, Value.mk b none none]
        | _ => error span "E_INTERNAL_FUNCTION" "invalid exact operator application"
      else arguments.mapM fun argument => expression fuel input scope ctx argument none
      let key ← values.mapM fun value => do
        match (← data value span).result.type with
        | .pure .nat => pure 0 | .pure .int => pure 1
        | .pure .bool => pure 2 | .pure .unit => pure 3
        | _ => error span "E_TYPE" "dispatch keys require Nat, Int, Bool or Unit"
      let selected ← selectFamily input ref key span
      let caller ← prepared input ref.caller.definition span
      if caller.definition.function.stdio && caller.definition.bodyScope != scope && ref.scope == scope then
        -- The call is emitted in a different module from its source
        -- callback. Select from the actual arguments first, then carry
        -- that exact method through the usual typed Fn transport check.
        let method ← prepared input selected.definition span
        let some signature := method.callable
          | error span "E_TYPE" "the selected callback method requires a scalar signature"
        let fixed ← coerceAnnotation input signature { term := .unit, family := some ref } span
        unless (fixed.target.bind (·.selected)) == some selected do
          error span "E_INTERNAL_DISPATCH" "callback transfer changed the selected method"
      emitCall input selected.definition [] values [] span (some selected)

  def invokeDefinition : Nat → Input → Namespace.Scope → Context → Nat → List Expr → Span → Option DispatchSelection → M Value
    | 0, _, _, _, _, _, span, _ => error span "E_LIMIT"
        s!"too many function arguments for the remaining checking budget of {Limits.bodyChecking} units along one checking path"
    | fuel + 1, input, scope, ctx, id, arguments, span, selection => do
      let definition ← prepared input id span
      let parameters := definition.paramTypes.zip definition.context
      unless parameters.length == arguments.length do error span "E_ARITY" "wrong function argument count"
      let (values, targets, substitution) ← argumentsFor fuel input scope ctx parameters arguments [] span
      emitCall input id targets values substitution span selection

  def argumentsFor : Nat → Input → Namespace.Scope → Context → List (Signature × Source.Binding) → List Expr →
      List (ObjectRef × ObjectRef) → Span → M (List Value × List Target × List (ObjectRef × ObjectRef))
    | 0, _, _, _, _, _, _, span => checkingBudgetExceeded span
    | _ + 1, _, _, _, [], [], substitution, _ => pure ([], [], substitution)
    | fuel + 1, input, scope, ctx, (parameter, formal) :: parameters, argument :: arguments, substitution, span => do
        let expected := (Signature.dataHint parameter).map (·.rename substitution)
        let value ← expression fuel input scope ctx argument expected
        let value ← coerceAnnotation input parameter value span
        let selected ← match parameter with
          | .data _ => pure []
          | .function .. => do
              let selected ← target value span
              recordTarget selected parameter
              pure [selected]
        let substitution ← match formal.parameter.result.reference, value.term.result.reference with
          | none, _ => pure substitution
          | some formal, some actual => pure ((formal, actual) :: substitution)
          | _, _ => error span "E_TYPE" "dependent object argument has no nominal reference"
        let (values, targets, final) ← argumentsFor fuel input scope ctx parameters arguments substitution span
        return (value :: values, selected ++ targets, final)
    | _, _, _, _, _, _, _, span => error span "E_ARITY" "wrong function argument count"

  def invokeTarget : Nat → Input → Namespace.Scope → Context → Target → List Expr → Span → M Value
    | 0, _, _, _, _, _, span => checkingBudgetExceeded span
    | fuel + 1, input, scope, ctx, selected, arguments, span => do
      recordTarget selected selected.signature
      match selected.name with
      | .concrete id => invokeDefinition fuel input scope ctx id arguments span selected.selected
      | .probe _ => do
          unless (← get).audit do error span "E_INTERNAL_FUNCTION" "signature probe escaped into executable specialization"
          let .function parameters resultType := selected.signature | error span "E_TYPE" "invalid Fn target"
          unless parameters.toList.length == arguments.length do error span "E_ARITY" "wrong Fn argument count"
          let values ← (parameters.toList.zip arguments).mapM fun (parameter, argument) => do
            let raw ← expression fuel input scope ctx argument (Signature.dataHint parameter)
            let value ← if parameter.isFunction then do
              let value ← coerceAnnotation input parameter raw span
              let actual ← target value span
              sameSignature parameter actual.signature span
              recordTarget actual parameter
              pure value
            else pure raw
            return value
          let (bindings, _) ← freeze values
          return wrap bindings (← probeResult input resultType span)

  def block : Nat → Input → Namespace.Scope → Context → Block → Option Core.DataType → M Value
    | 0, _, _, _, .mk _ _ span, _ => checkingBudgetExceeded span
    | fuel + 1, input, scope, ctx, .mk statements result span, expected => do
        let ctx := if input.tail then ctx else ctx.closed
        let input := if input.tail || !input.prints then input else { input with prints := false }
        let value ← statementsThen fuel input.last scope ctx statements result expected span
        body (Source.Bodies.checkEscape input.body ctx.data value.term.result.type span)
        return { value with term := .scope value.term }

  def statementsThen : Nat → Input → Namespace.Scope → Context → List Stmt → Expr → Option Core.DataType → Span → M Value
    | 0, _, _, _, _, _, _, span => checkingBudgetExceeded span
    | fuel + 1, input, scope, ctx, [], result, expected, _ => expression fuel input scope ctx result expected
    | fuel + 1, input, scope, ctx, .letE name type (.loopE body place) span :: rest, output, expected, blockSpan => do
        let (piece, inner) ← statement fuel input.operand scope ctx none (.letE name type (.loopE body place) span)
        let value ← statementsThen fuel input scope inner rest output expected blockSpan
        return { value with term := piece.term value.term }
    | fuel + 1, input, scope, ctx, .letE name type source span :: rest, output, expected, blockSpan => do
        if let some callee := nativeFloat name type source span then
          return ← statementsThen fuel (← enterNative input scope ctx callee) scope ctx rest output expected blockSpan
        -- MethodBodyText independently replays the header and each slash.
        -- A print uses a synthetic binding that never enters the lexical context.
        let printing := printBinding name type span
        if printing then
          unless input.prints do error span "E_UNSUPPORTED" misplacedPrint
        else if (divisionPolicyKey? name type source span).isSome then
          if input.native then error span "E_UNSUPPORTED" mixedDivision
          if ctx.any (·.source.name == name) then error span "E_DUPLICATE" "duplicate division policy"
        else if name != "_" then body (Source.Bodies.bindName input.body scope ctx.data name span)
        let resolved ← type.mapM fun t => body (resolveType input.body scope ctx.data t span)
        let hint := resolved.bind Signature.dataHint
        let value ← expression fuel input.operand scope ctx source hint
        let value ← match resolved with | some t => coerceAnnotation input t value span | none => pure value
        let term := match hint with | some type => Core.Term.ascribe type value.term | none => value.term
        let symbol ← fresh
        if let some selected := value.target then
          let label := selected.signature.formatAt (Source.Diagnostics.typeLabel input.body.declarations input.body.geometry {}) Limits.typeNesting
          modify fun state => { state with functionLets := (symbol, label) :: state.functionLets }
        if let some ref := value.family then
          modify fun state => { state with functionLets := (symbol, s!"fn family {ref.target.owner.qualified}") :: state.functionLets }
        if printing then print input ⟨term, value.target, value.family⟩ symbol span
        body (Source.Bodies.nameObject term.result.reference name)
        let inner := if printing || name == "_" then ctx else ctx ++
          [⟨⟨name, ⟨symbol, term.result⟩, span⟩, value.target, value.family, bound type source⟩]
        let value ← statementsThen fuel input scope inner rest output expected blockSpan
        return { value with term := .letE symbol term value.term }
    | fuel + 1, input, scope, ctx, .unpack value witness fields span :: rest, output, expected, blockSpan => do
        let value ← data (← expression fuel input.operand scope ctx value none) span
        let .package application := value.result.type | error span "E_TYPE" "unpack requires an existential package"
        let some shape := input.body.declarations.package? application | error span "E_TYPE" "unknown package case"
        unless fields.length == shape.fields.length do error span "E_ARITY" "unpack field count does not match its declaration"
        body (Source.Bodies.bindName input.body scope ctx.data witness span)
        let symbol ← fresh
        let reference := ObjectRef.local shape.witnessType symbol
        body (Source.Bodies.rememberObject reference span "unpack" (some witness))
        let mut inner : Context := ctx ++ [⟨⟨witness, ⟨symbol, ⟨.object shape.witnessType, some reference⟩⟩, span⟩, none, none, .fixed⟩]
        let mut symbols := []
        for (name, application) in fields.zip (shape.instantiate reference) do
          body (Source.Bodies.bindName input.body scope inner.data name span)
          let field ← fresh
          symbols := symbols ++ [field]
          inner := inner ++ [⟨⟨name, ⟨field, ⟨.indexed application, none⟩⟩, span⟩, none, none, .fixed⟩]
        let valueBody ← statementsThen fuel input scope inner rest output expected blockSpan
        body (Source.Bodies.checkEscape input.body ctx.data valueBody.term.result.type span)
        return { valueBody with term := .unpack symbol symbols value valueBody.term }
    | fuel + 1, input, scope, ctx, first :: rest, output, expected, blockSpan => do
        let (piece, inner) ← statement fuel input.operand scope ctx none first
        let value ← statementsThen fuel input scope inner rest output expected blockSpan
        return { value with term := piece.term value.term }

  /-- A statement after which control always continues: a binding, an
  assignment, a loop, or an `if` whose two paths meet. `exits` is present
  inside a loop or an `if` statement. -/
  def statement : Nat → Input → Namespace.Scope → Context → Option Exits → Stmt → M (Piece × Context)
    | 0, _, _, _, _, stmt => checkingBudgetExceeded stmt.span
    | fuel + 1, input, scope, ctx, exits, stmt => do
      let span := stmt.span
      let declared (name : String) (type : Option FnType) : M (Option Signature) := do
        -- `let _` binds nothing.
        if name != "_" || stmt matches .mutE .. then body (Source.Bodies.bindName input.body scope ctx.data name span)
        type.mapM fun type => body (resolveType input.body scope ctx.data type span)
      let kept (term : Core.Term) : M Core.Term :=
        if exits.isSome then confined input term span else pure term
      -- The values of the changed variables meet after the statement.
      let meeting (variables : Context) (flow : Nat → M Core.Flow) : M (Piece × Context) := do
        let label ← fresh
        let flow ← flow label
        let state ← renewed variables
        return (.region label (state.map Prod.snd) flow, ctx.assign state)
      -- The value of a `loop` follows the variables that the loop changes.
      let valuedLoop (inner : Block) (place : Span) (hint : Option Core.DataType) :
          M (Piece × Context × Core.Parameter) := do
        let variables := ctx.variables (Loops.assignedBlock inner)
        let label ← fresh
        let (flow, type) ← valued fuel input scope ctx inner place variables hint label
        let state ← renewed variables
        let result : Core.Parameter := ⟨← fresh, ⟨type, none⟩⟩
        return (.region label (state.map Prod.snd ++ [result]) flow, ctx.assign state, result)
      let changing (name : String) (type : Core.DataType) : M Unit := do
        unless mutableType type do
          let label ← body (Source.Bodies.typeLabel input.body type)
          error span "E_TYPE" s!"a mutable variable holds a Bool, Nat, Int, F32<RR>, F64<RR>, F32<CC>, F64<CC>, Pair<Nat> or Pair<Int>; '{name}' has the type {label}"
      match stmt with
      | .letE name type (.loopE inner place) _ | .mutE name type (.loopE inner place) _ => do
          let hint ← match ← declared name type with
            | some (.data type) => pure (some type)
            | some _ => error span "E_TYPE" "a loop gives a Bool, Nat, Int, Unit or Pair value, not a function"
            | none => pure none
          let (piece, after, result) ← valuedLoop inner place hint
          let access := if stmt matches .mutE .. then Access.mutable else .fixed
          if access == .mutable then changing name result.result.type
          else if name == "_" then return (piece, after)
          return (piece, after ++ [⟨⟨name, result, span⟩, none, none, access⟩])
      | .letE name type source _ => do
          let printing := printBinding name type span
          if printing then
            unless input.prints do error span "E_UNSUPPORTED" misplacedPrint
          let resolved ← if printing then pure none else declared name type
          let hint := resolved.bind Signature.dataHint
          let value ← expression fuel input scope ctx source hint
          let value ← match resolved with | some t => coerceAnnotation input t value span | none => pure value
          let term ← kept (match hint with | some type => Core.Term.ascribe type value.term | none => value.term)
          let symbol ← fresh
          if printing then
            print input ⟨term, value.target, value.family⟩ symbol span
          if printing || name == "_" then
            return (.binding symbol term, ctx)
          return (.binding symbol term, ctx ++
            [⟨⟨name, ⟨symbol, term.result⟩, span⟩, value.target, value.family, bound type source⟩])
      | .mutE name type value _ => do
          let resolved ← declared name type
          let hint := resolved.bind Signature.dataHint
          let value ← data (← expression fuel input scope ctx value hint) value.span
          if let some type := resolved then discard <| coerceAnnotation input type ⟨value, none, none⟩ span
          changing name value.result.type
          let symbol ← fresh
          return (.binding symbol (← kept value), ctx ++ [⟨⟨name, ⟨symbol, value.result⟩, span⟩, none, none, .mutable⟩])
      | .assign name (.loopE inner place) _ => do
          let binding ← assignable ctx name span
          let (piece, after, result) ← valuedLoop inner place (some binding.source.parameter.result.type)
          return (piece, after.assign [(name, result)])
      | .assign name value _ => do
          let binding ← assignable ctx name span
          let result := binding.source.parameter.result
          let value ← data (← expression fuel input scope ctx value (some result.type)) value.span
          unless value.result == result do error span "E_TYPE" s!"the new value of '{name}' has another type"
          let symbol ← fresh
          return (.binding symbol (← kept value), ctx.assign [(name, ⟨symbol, result⟩)])
      | .ifE condition yes no _ => do
          let isScope := floatStatement condition yes no
          let no := no.getD (.mk [] (.unit span) span)
          let variables := ctx.variables (Loops.assignedBlock yes ++ Loops.assignedBlock no)
          meeting variables fun label => do
            let condition ← confined input
              (← data (← expression fuel input scope ctx condition (some (.pure .bool))) condition.span) condition.span
            let arms : Exits := { exits.getD { after := fun _ _ => misplaced "if" span } with
              after := fun place inner => jump label (inner.current variables) place }
            if isScope then return ← flow fuel input scope ctx arms yes
            return .branch condition (← flow fuel input scope ctx arms yes) (← flow fuel input scope ctx arms no)
      | .forE .. | .whileE .. | .loopE .. => do
          let variables := ctx.variables (Loops.assignedStatement stmt)
          meeting variables fun label => looping fuel input scope ctx stmt variables variables false label
      | .breakE _ _ => misplaced "break" span
      | .continueE _ => misplaced "continue" span
      | .unpack .. => error span "E_UNSUPPORTED" "`unpack` is not available inside a loop or an `if` statement; open the package before it"

  /-- A block inside a loop or an `if` statement, up to its jumps. -/
  def flow : Nat → Input → Namespace.Scope → Context → Exits → Block → M Core.Flow
    | 0, _, _, _, _, .mk _ _ span => checkingBudgetExceeded span
    | fuel + 1, input, scope, ctx, exits, .mk statements result _ =>
        flowThen fuel input scope ctx exits statements result

  def flowThen : Nat → Input → Namespace.Scope → Context → Exits → List Stmt → Expr → M Core.Flow
    | 0, _, _, _, _, _, result => checkingBudgetExceeded result.span
    | fuel + 1, input, scope, ctx, exits, [], result => match result with
      | .unit place => exits.after place ctx
      | .branch condition yes no place =>
          flowThen fuel input scope ctx exits [.ifE condition yes (some no) place] (.unit place)
      | .loopE inner place => flowThen fuel input scope ctx exits [.loopE inner place] (.unit place)
      | .block inner _ => flow fuel input scope ctx exits inner
      | _ => do
          let value ← confined input (← data (← expression fuel input scope ctx result none) result.span) result.span
          unless value.result.type == .pure .unit do
            error result.span "E_TYPE" "a loop body and an `if` statement have no value; assign it to a `let mut` variable, or leave a `loop` with `break value;`"
          return .letE (← fresh) value (← exits.after result.span ctx)
    | fuel + 1, input, scope, ctx, exits, first :: rest, result => do
      unless Loops.fallsStatement first || (rest.isEmpty && (result matches .unit _)) do
        let place := match rest with | next :: _ => next.span | [] => result.span
        error place "E_UNSUPPORTED" "control never reaches this statement: every path before it ends in `break` or `continue`"
      match first with
      | .letE name type value span => do
          if let some callee := nativeFloat name type value span then
            return ← flowThen fuel (← enterNative input scope ctx callee) scope ctx exits rest result
          let (piece, inner) ← statement fuel input scope ctx (some exits) first
          return piece.flow (← flowThen fuel input scope inner exits rest result)
      | .breakE value span =>
          let some leave := exits.leave | misplaced "break" span
          leave input value span ctx
      | .continueE span =>
          let some next := exits.next | misplaced "continue" span
          next span ctx
      | .ifE condition yes no span =>
          let isScope := floatStatement condition yes no
          let no := no.getD (.mk [] (.unit span) span)
          if Loops.falls yes && Loops.falls no then do
            let (piece, inner) ← statement fuel input scope ctx (some exits) first
            return piece.flow (← flowThen fuel input scope inner exits rest result)
          else do
            -- One path at most continues here, with the rest of this block.
            let condition ← confined input
              (← data (← expression fuel input scope ctx condition (some (.pure .bool))) condition.span) condition.span
            let depth := ctx.length
            let arms : Exits := { exits with
              after := fun _ inner => flowThen fuel input scope (inner.take depth) exits rest result }
            if isScope then return ← flow fuel input scope ctx arms yes
            return .branch condition (← flow fuel input scope ctx arms yes) (← flow fuel input scope ctx arms no)
      | _ => do
          let (piece, inner) ← statement fuel input scope ctx (some exits) first
          return piece.flow (← flowThen fuel input scope inner exits rest result)

  /-- One source loop. It ends by a jump to `label` with the values of `kept`.
  Only a loop with a value adds the value of its `break`. -/
  def looping : Nat → Input → Namespace.Scope → Context → Stmt → Context → Context → Bool → Nat → M Core.Flow
    | 0, _, _, _, stmt, _, _, _, _ => checkingBudgetExceeded stmt.span
    | fuel + 1, input, scope, ctx, stmt, variables, kept, value, label => do
      let span := stmt.span
      let state ← renewed variables
      let inner := ctx.assign state
      let parameters := state.map Prod.snd
      let initial := ctx.current variables
      let header ← fresh
      let leave (site : Input) (given : Option Expr) (place : Span) (ctx : Context) : M Core.Flow := do
        if !value then
          if let some given := given then
            error given.span "E_TYPE" "only a `loop` whose value is used takes `break value;`"
          return ← jump label (ctx.current kept) place
        let hint := (← get).breakType
        let given ← match given with
          | none => pure .unit
          | some given => confined site (← data (← expression fuel site scope ctx given hint) given.span) given.span
        let ⟨.pure type, none⟩ := given.result
          | error place "E_TYPE" "a loop gives a Bool, Nat, Int, Unit, represented scalar or integer pair value"
        if hint.any (· != .pure type) then
          error place "E_TYPE" "every `break` of a loop gives a value of the same type"
        modify fun state => { state with breakType := some (.pure type) }
        jump label (ctx.current kept ++ [given]) place
      match stmt with
      | .forE name first last inclusive body_ _ => do
          let lookup := literalOperator input scope ctx
          let (first, last) ← if ← inferFromRight lookup first last none then do
              let last ← data (← expression fuel input scope ctx last none) last.span
              pure (← data (← expression fuel input scope ctx first (some last.result.type)) first.span, last)
            else do
              let first ← data (← expression fuel input scope ctx first none) first.span
              pure (first, ← data (← expression fuel input scope ctx last (some first.result.type)) last.span)
          let first ← confined input first span
          let last ← confined input last span
          let type := first.result.type
          unless Source.Bodies.integerType type && last.result.type == type do
            error span "E_TYPE" "the bounds of a range must both be Nat or both be Int"
          let plain : Core.Result := ⟨type, none⟩
          let low ← fresh
          let high ← fresh
          let counter ← fresh
          let index := Core.Term.variable counter plain
          let one := if type == .pure .nat then Core.Term.natural 1 else .integer 1
          let mut inner := inner
          if name != "_" then
            body (Source.Bodies.bindName input.body scope ctx.data name span)
            inner := inner ++ [⟨⟨name, ⟨counter, plain⟩, span⟩, none, none, .fixed⟩]
          let again (place : Span) (ctx : Context) : M Core.Flow :=
            jump header (.binary .add index one plain :: ctx.current variables) place
          let steps ← flow fuel input scope inner { after := again, next := some again, leave := some leave } body_
          let guard := Core.Term.binary (if inclusive then .le else .lt) index (.variable high plain) ⟨.pure .bool, none⟩
          let steps ← EarlyReturn.flow input (.branch guard steps (← jump label (inner.current kept) span))
          let parameters := ⟨counter, plain⟩ :: parameters
          let start := Core.Termination.header (Core.Termination.variables
            (⟨high, plain⟩ :: ctx.parameters) parameters steps)
          discard <| loopPaths 1 (.ofList [header]) parameters start steps span
          return .letE low first (.letE high last (.loop header parameters
            (.variable low plain :: initial) [⟨0, [(high, 1), (counter, -1)]⟩] steps))
      | .whileE _ body_ _ | .loopE body_ _ => do
          let outer := (← get).repeats
          modify fun state => { state with repeats := [] }
          let again (place : Span) (ctx : Context) : M Core.Flow := do
            let path ← fresh
            modify fun state => { state with repeats := (path, place) :: state.repeats }
            jump path (ctx.current variables) place
          let exits : Exits := { after := again, next := some again, leave := some leave }
          let steps ← match stmt with
            | .whileE condition _ _ => do
                let condition ← confined input
                  (← data (← expression fuel input scope inner condition (some (.pure .bool))) condition.span) condition.span
                let steps ← flow fuel input scope inner exits body_
                pure (.branch condition steps (← jump label (inner.current kept) span))
            | _ => flow fuel input scope inner exits body_
          let steps ← EarlyReturn.flow input steps
          let repeats := (← get).repeats.reverse
          modify fun state => { state with repeats := outer }
          let rank ← rankOf ctx variables parameters repeats steps span
          return .loop header parameters initial rank
            (Loops.relabel (Std.HashSet.ofList (repeats.map Prod.fst)) header steps)
      | _ => error span "E_INTERNAL_FUNCTION" "expected a loop"

  /-- A `loop` with a value, and the type that its `break`s agree on. -/
  def valued : Nat → Input → Namespace.Scope → Context → Block → Span → Context → Option Core.DataType → Nat →
      M (Core.Flow × Core.DataType)
    | 0, _, _, _, _, span, _, _, _ => checkingBudgetExceeded span
    | fuel + 1, input, scope, ctx, inner, span, kept, hint, label => do
      let outer := (← get).breakType
      modify fun state => { state with breakType := hint }
      let variables := ctx.variables (Loops.assignedBlock inner)
      let steps ← looping fuel input scope ctx (.loopE inner span) variables kept true label
      let type := (← get).breakType
      modify fun state => { state with breakType := outer }
      let some type := type | error span "E_TERMINATION" "termination could not be established: this loop has no `break`"
      return (steps, type)
end

end VastitasKernel.Indexed.FunctionSource.Compiler
