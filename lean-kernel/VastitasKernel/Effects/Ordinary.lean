import VastitasKernel.Effects.Expand

set_option autoImplicit false

/-! The expansion of a macro call in a function that the ordinary checker
reads. The call expands as it does in a function with macros or IO: the same
declaration wins, the tokens of the quote get the same marks, and the same
parser reads the tokens of the expansion. This file turns the expression of
that parser into a tree of the ordinary wire, which the ordinary checker reads
in the place of the call.

A name of the quote that the quote binds gets a spelling that no source has,
so it meets no name of the caller. A name of the quote that it does not bind
is a declaration of the module of the macro or a name of the language. It
stays a name of the tree, and the tree is made only where the module of the
function gives the name the same meaning and the function binds no such name.
The head of a call of a quote is never a binding, as in a function with macros
or IO. A token of an argument keeps its spelling and its place.

An expansion with a form that the ordinary checker does not have is no error
here. The function is then a function with macros or IO, and the checker of
macros and IO reports what it cannot read. -/
namespace VastitasKernel.Effects.Ordinary
open Lean (Json)

private structure Env where
  idx : Index
  /-- The scope of the function with the call. -/
  scope : Scope
  /-- The place of the call. -/
  site : Span

/-- The names of the quotes that are bound at a place, each with its mark. -/
private abbrev Bound := List (String × Nat)

/-- A reason that the ordinary checker cannot read the expansion is a string.
The state holds the names that the tree takes from the module of the macro. -/
private abbrev T := StateT (List String) (ExceptT String Check)

private def refuse {α : Type} (d : Diagnostic) : T α := throwThe Diagnostic d

private def outside {α : Type} (reason : String) : T α := throwThe String reason

/-- A token of a quote has the place of the macro name of its call. A string
of a quote keeps the place of its bytes, which can be in another file, so it
takes the place of the call here. -/
private def place (env : Env) (t : Tok) : Span :=
  let s := t.span
  if (t.mark != 0 && t.string) || s.line == 0 || s.column == 0 || s.start > s.end then env.site else s

private def node (kind : String) (span : Span) (parts : List (String × Json)) : Json :=
  Json.mkObj ([("kind", Json.str kind), ("span", spanJson span)] ++ parts)

/-- The spelling of a bound name of a quote. No source identifier has `$`,
and the mark ends at the first `_`, so two names differ when their marks or
their spellings do. -/
private def quoted (t : Tok) : String := s!"{Indexed.Source.Bodies.quotePrefix}{t.mark}_{t.text}"

/-- The name that a binder of an expansion binds. -/
private def binder (t : Tok) : String := if t.mark == 0 || t.text == "_" then t.text else quoted t

private def bind (bound : Bound) (t : Tok) : Bound :=
  if t.mark == 0 || t.text == "_" then bound else (t.text, t.mark) :: bound

private def same : Target → Target → Bool
  | .function i, .function j => i == j
  | .builtin a, .builtin b => a == b
  | _, _ => false

/-- A path from the module of the function to the function `f`, by the place
of its declaration: from the root of the package, or from a dependency of the
package of the function. Of several aliases of one package the first in the
order of their spellings is the path. -/
private def absolute (env : Env) (f : Function) : Option String := do
  let home := f.name.scope
  let head ← if home.owner == env.scope.owner then some "package" else
    env.idx.project.dependencies.fold (init := none) fun best (owner, alias) target =>
      if owner == env.scope.owner && target == home.owner && best.all (alias < ·) then some alias else best
  return "::".intercalate (head :: home.path ++ [f.name.text])

/-- Whether the module of the function gives `name` a meaning of its own: a
declaration, an import, a module or a dependency of its package. The ordinary
checker reads such a name before a name of the language. An import of the
library under the name that it has there gives the name no other meaning: its
entry is that name of the language. An import without an entry is still open,
and it counts. -/
private def taken (env : Env) (name : String) : Bool :=
  let key := env.scope.key name
  let declared := match env.idx.entries[key]? with
    | some (_, .builtin found) => found != name
    | some _ => true
    | none => env.idx.imports.contains key
  declared || env.idx.project.unavailable.contains key ||
    env.idx.project.publicModules.contains { env.scope with path := env.scope.path ++ [name] } ||
    env.idx.project.dependencies.contains (env.scope.owner, name)

/-- The tree takes `name` from the module of the macro or from the language:
no binding of the function can have its first part. A path from `package`,
`self` or `super` begins with no name. -/
private def record (name : String) : T Unit := do
  let head := (name.splitOn "::").headD name
  unless ["package", "self", "super"].contains head do modify (head :: ·)

/-- The functions of the language that both checkers have. -/
private def shared : List String :=
  ["int", "pair", "pair_first", "pair_second", "Ok", "Err", "Some", "None", "f32_of_int", "f64_of_int",
   "floor_int", "complex", "real_part", "imag_part", "get", "len"]

/-- The name of the tree for the name `name` of the language that the token
`t` of a quote stands for. A function with macros or IO reads such a name
before every declaration. The ordinary checker reads it after the
declarations, the imports and the dependencies of the module of the function,
so the tree has the name only where that module has none of them. -/
private def builtin (env : Env) (t : Tok) (name : String) : T String := do
  let head := (name.splitOn "::").headD name
  unless shared.contains name || (name != head && ["IOError", "ErrorKind"].contains head) do
    outside s!"names `{t.text}`, which a function with macros or IO alone has"
  if taken env head then
    outside s!"names `{name}` of the language, and the module of the function has its own `{head}`"
  record name
  return name

/-- The name of the tree for a name of an expansion that is no binder. With
`call` the name is the head of a call. A function with macros or IO reads the
head of a call as a declaration, also where a binding has the spelling, and so
does the tree for a head of a quote. In every other place it reads a name as a
binding, a constructor without a part or the kind of an IO error, so a
function is no value of a quote. -/
private def reference (env : Env) (bound : Bound) (t : Tok) (call := false) : T String := do
  if t.mark == 0 then return t.text
  if !call && bound.contains (t.text, t.mark) then return quoted t
  -- A function with macros or IO reads the kind of an IO error by its text.
  if !call && t.text.startsWith "ErrorKind::" then return ← builtin env t t.text
  let quote : DiagnosticNote :=
    ⟨s!"a quote has the names of a function with macros or IO, and the expansion of this call names `{t.text}`",
      env.site⟩
  -- A declaration of the module of the macro. A local of the caller with the
  -- spelling is no such declaration, so the lookup fails as it does in a
  -- function with macros or IO.
  let target ← match env.idx.resolve t with
    | .ok target => pure target
    | .error d => refuse { d with notes := d.notes ++ [quote] }
  let value := match target with
    | .builtin name => name == "None" || name.startsWith "IOError::"
    | _ => false
  unless call || value do
    refuse { problem "E_NAME" s!"unknown binding '{t.text}'" t.span with notes := [quote] }
  match target with
  | .builtin name => builtin env t name
  | .function i =>
    if env.idx.main == some i then refuse (problem "E_MAIN" "the entry cannot be called or captured" t.span)
    -- The module of the function gives the spelling the same declaration.
    let here := fun (text : String) =>
      match env.idx.resolve { t with text, scope := env.scope, mark := 0 } with
      | .ok seen => same target seen
      | .error _ => false
    -- The ordinary checker reads the short name of an operator family as
    -- that family, so a function with such a name has its path.
    if here t.text && (Namespace.operatorShort? [t.text]).isNone then
      record t.text
      return t.text
    -- The function can name the declaration by the place of its module.
    if let some path := env.idx.functions[i]?.bind (absolute env) then
      if here path then
        record path
        return path
    outside s!"names `{t.text}` of the module of the macro, which the function cannot name"
  | _ => refuse { problem "E_NAME" "expected a function" t.span with notes := [quote] }

private def named (name : String) : Json := Json.mkObj [("kind", "named"), ("name", name)]

/-- The type of a binding, for the types that both checkers have. -/
private def type : Ty → Option Json
  | .int => named "Int" | .nat => named "Nat" | .bool => named "Bool" | .unit => named "Unit"
  | .string => named "String" | .i64 => named "I64" | .i32 => named "I32" | .u8 => named "U8"
  | .usize => named "USize" | .u64 => named "U64" | .ioError => named "IOError"
  | .utf8Error => named "UTF8Error" | .errorKind => named "ErrorKind"
  | .pair .int => some (Json.mkObj [("kind", "pair"), ("element", "Int")])
  | .pair .nat => some (Json.mkObj [("kind", "pair"), ("element", "Nat")])
  | .real f => some (Json.mkObj [("kind", "representation"), ("format", f.label), ("target", "RR")])
  | .complex f => some (Json.mkObj [("kind", "representation"), ("format", f.label), ("target", "CC")])
  | .vec .int => some (Json.mkObj [("kind", "vec"), ("element", named "Int")])
  | .option t => (type t).map fun payload => Json.mkObj [("kind", "option"), ("payload", payload)]
  | .result a b => do
    return Json.mkObj [("kind", "result"), ("value", ← type a), ("error", ← type b)]
  | _ => none

/-- The names of a type that the ordinary checker reads as types of the
language only in a module without a declaration, an import or a dependency of
the name. -/
private def typeNames : Ty → List String
  | .string => ["String"] | .ioError => ["IOError"] | .utf8Error => ["UTF8Error"] | .errorKind => ["ErrorKind"]
  | .i64 => ["I64"] | .i32 => ["I32"] | .u8 => ["U8"] | .usize => ["USize"] | .u64 => ["U64"]
  | .option t => typeNames t
  | .result a b => typeNames a ++ typeNames b
  | _ => []

/-- A string literal with the value `value`: the six escapes, and every other
character as it is. -/
private def literal (value : String) : String :=
  "\"" ++ value.foldl (init := "") (fun out ch => out ++ match ch with
    | '\\' => "\\\\" | '"' => "\\\"" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
    | '\x00' => "\\0"
    | ch => String.singleton ch) ++ "\""

private def atom (env : Env) (bound : Bound) (t : Tok) : T Json := do
  let span := place env t
  if t.text == "()" then return node "unit" span []
  if t.string then
    -- `stringify!` gives a value without a spelling.
    let spelling := match t.decoded with
      | some value => literal value
      | none => t.text
    return node "text" span [("spelling", spelling)]
  if t.number then return node "integer" span [("value", t.text)]
  if t.floating then return node "float" span [("value", t.text)]
  if t.text == "true" || t.text == "false" then return node "boolean" span [("value", t.text == "true")]
  return node "variable" span [("name", ← reference env bound t)]

private def operators : List String := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "/"]

/-- The methods of a vector and of a string, each with its operands. -/
private def methods : List (String × Nat) :=
  [(".len", 1), (".get", 2), (".byte_len", 1), (".scalar_len", 1), (".is_boundary", 2)]

private def unit (span : Span) : Json := node "unit" span []

private def blockOf (statements : Array Json) (result : Json) (span : Span) : Json :=
  Json.mkObj [("statements", Json.arr statements), ("result", result), ("span", spanJson span)]

/-- A statement that is a value. Its type is `Unit`, as in a function with
macros or IO: the binding has the annotation, and no name. -/
private def discarded (span : Span) (value : Json) : Json :=
  node "let" span [("name", "_"), ("annotation", named "Unit"), ("value", value)]

private def tooDeep {α : Type} (span : Span) : T α :=
  refuse (problem "E_LIMIT" "expression nesting limit exceeded" span)

private def pattern (env : Env) : Nat → Pattern → T (Json × Bound)
  | 0, _ => tooDeep env.site
  | _+1, .var t => return (node "bind" (place env t) [("name", binder t)], bind [] t)
  | fuel+1, .alt name inner => do
    let span := place env name
    let payload ← match inner with
      | some p => some <$> pattern env fuel p
      | none => pure none
    match name.text, payload with
    | "true", none => return (node "boolean" span [("value", true)], [])
    | "false", none => return (node "boolean" span [("value", false)], [])
    | "None", none | "Option::None", none => return (node "none" span [], [])
    | "Some", some (p, names) | "Option::Some", some (p, names) =>
      return (node "some" span [("payload", p)], names)
    | "Ok", some (p, names) | "Result::Ok", some (p, names) => return (node "ok" span [("payload", p)], names)
    | "Err", some (p, names) | "Result::Err", some (p, names) => return (node "err" span [("payload", p)], names)
    | text, payload =>
      unless text.startsWith "IOError::" do outside s!"has the pattern `{text}`"
      if name.mark != 0 then
        if taken env "IOError" then
          outside s!"has the pattern `{text}`, and the module of the function has its own `IOError`"
        record "IOError"
      let constructor := (text.drop "IOError::".length).copy
      match payload with
      | some (p, names) => return (node "fault" span [("name", constructor), ("payload", p)], names)
      | none => return (node "fault" span [("name", constructor)], [])

mutual
  private def expr (env : Env) : Nat → Bound → Expr → T Json
    | 0, _, e => tooDeep (place env e.head)
    | fuel+1, bound, e => do
      match e with
      | .atom t => atom env bound t
      | .invoke name _ => refuse (problem "E_MACRO" "expected an expanded macro call" name.span)
      | .callback .. => outside "has an inline function"
      | .line .. => outside "writes to a stream"
      | .cases start value arms =>
        let subject ← expr env fuel bound value
        let mut out := #[]
        for (p, rhs) in arms do
          let (shape, names) ← pattern env fuel p
          out := out.push (Json.mkObj [("pattern", shape), ("value", ← expr env fuel (names ++ bound) rhs)])
        return node "match" (place env start) [("scrutinee", subject), ("arms", Json.arr out)]
      | .block first items tail =>
        return node "block" (place env first) [("body", ← block env fuel bound first items tail)]
      | .call t args types =>
        let span := place env t
        unless types.isEmpty do outside "has explicit type arguments"
        let op := t.text
        if operators.contains op && args.size == 2 then
          return node "binary" span [("op", op), ("left", ← expr env fuel bound args[0]!),
            ("right", ← expr env fuel bound args[1]!)]
        if (op == "@negate" || op == "!") && args.size == 1 then
          return node "unary" span [("op", if op == "!" then "!" else "-"),
            ("operand", ← expr env fuel bound args[0]!)]
        if op == "if" && args.size == 3 then
          return node "if" span [("condition", ← expr env fuel bound args[0]!),
            ("then_branch", ← arm env fuel bound args[1]!), ("else_branch", ← arm env fuel bound args[2]!)]
        if op == "@range" || op == "@rangeClosed" || op == "@set" then
          -- A statement in the place of a value, which is the unit value.
          return node "block" span [("body", blockOf #[← statement env fuel bound e] (unit span) span)]
        if op == "@vec" then
          return node "vector" span [("items", Json.arr (← args.mapM (expr env fuel bound)))]
        if methods.contains (op, args.size) then
          return node "method" span [("name", (op.drop 1).copy), ("receiver", ← expr env fuel bound args[0]!),
            ("args", Json.arr (← (args.extract 1).mapM (expr env fuel bound)))]
        if op.startsWith "." then outside s!"has the method `{op.drop 1}`"
        if op == "@break" || op == "@continue" then outside s!"has `{op.drop 1}`"
        if op == "@float" then outside "has a `float` block"
        if op == "@filled" then outside "has a vector of one repeated item"
        if op == "@subBytes" then outside "has a range of bytes"
        if op == "?" && args.size == 1 then
          return node "propagate" span [("operand", ← expr env fuel bound args[0]!)]
        if op == "&" || op == "&mut" then outside s!"has `{op}`"
        if op.startsWith "@" then outside "has a form of macros and IO"
        return node "call" span [("callee", ← reference env bound t (call := true)),
          ("args", Json.arr (← args.mapM (expr env fuel bound)))]

  /-- An arm of a conditional or the body of a loop, as a block. A conditional
  without `else` has the unit value there. -/
  private def arm (env : Env) : Nat → Bound → Expr → T Json
    | 0, _, e => tooDeep (place env e.head)
    | fuel+1, bound, e => do
      match e with
      | .block first items tail => block env fuel bound first items tail
      | e => return blockOf #[] (← expr env fuel bound e) (place env e.head)

  private def statement (env : Env) : Nat → Bound → Expr → T Json
    | 0, _, e => tooDeep (place env e.head)
    | fuel+1, bound, e => do
      let span := place env e.head
      match e with
      | .call t args _ =>
        if t.text == "@set" then
          let #[.atom name, value] := args
            | refuse (problem "E_PARSE" "expected an assignment to a name" span)
          -- A name of the quote that it does not bind is no variable.
          unless name.mark == 0 || bound.contains (name.text, name.mark) do
            refuse (problem "E_NAME" s!"unknown name '{name.text}'" name.span)
          return node "assign" span [("name", binder name), ("value", ← expr env fuel bound value)]
        if t.text == "@range" || t.text == "@rangeClosed" then
          let #[.atom index, low, high, body] := args
            | refuse (problem "E_PARSE" "expected a bounded range" span)
          return node "for" span [("name", binder index), ("first", ← expr env fuel bound low),
            ("last", ← expr env fuel bound high), ("inclusive", t.text == "@rangeClosed"),
            ("body", ← arm env fuel (bind bound index) body)]
        if t.text == "if" && args.size == 3 then
          -- The parser gives a conditional without `else` the unit value of
          -- its own token.
          let absent := match args[2]! with
            | .atom no => no.text == "()"
            | _ => false
          return node "if" span [("condition", ← expr env fuel bound args[0]!),
            ("then_branch", ← arm env fuel bound args[1]!),
            ("else_branch", ← if absent then pure Json.null else arm env fuel bound args[2]!)]
        return discarded span (← expr env fuel bound e)
      | e => return discarded span (← expr env fuel bound e)

  private def block (env : Env) : Nat → Bound → Tok → Array (Option Binder × Expr) → Expr → T Json
    | 0, _, first, _, _ => tooDeep (place env first)
    | fuel+1, bound, first, items, tail => do
      let mut bound := bound
      let mut statements := #[]
      for (name, value) in items do
        match name with
        | none => statements := statements.push (← statement env fuel bound value)
        | some b =>
          let annotation ← match b.annotation with
            | none => pure Json.null
            | some ty => match type ty with
              | some j =>
                for name in typeNames ty do
                  if taken env name then
                    outside (s!"has a binding of the type `{ty.display}`, and the module of the function " ++
                      s!"has its own `{name}`")
                  record name
                pure j
              | none => outside s!"has a binding of the type `{ty.display}`"
          let parts := [("name", Json.str (binder b.name)), ("annotation", annotation),
            ("value", ← expr env fuel bound value)] ++ (if b.mutable then [("mutable", Json.bool true)] else [])
          statements := statements.push (node "let" (place env b.name) parts)
          bound := bind bound b.name
      return blockOf statements (← expr env fuel bound tail) (place env first)
end

/-- The tree for the macro call `name!(raw)` at `site` in a function of
`scope`, with the names that it takes from the module of the macro; or the
reason that the ordinary checker cannot read the expansion. `mark` and `work`
are those before the call, and the result has those after it. -/
def expansion (idx : Index) (scope : Scope) (name : Tok) (raw : Tokens) (site : Span) (mark work : Nat) :
    Check (Reading × Nat × Nat) := do
  let (e, mark, work) ← Expand.call idx name raw mark work
  match (expr { idx, scope, site } maxDepth [] e).run [] with
  | .error d => throw d
  | .ok (.error reason) => return (.outside reason, mark, work)
  | .ok (.ok (value, names)) => return (.tree value names, mark, work)

end VastitasKernel.Effects.Ordinary

namespace VastitasKernel.ResourceSource.Wire

/-- The token files of a request and what the ordinary checker reads of
them, with the index of the declarations for the choice of each function and
for the expansion of the macro calls of the functions that the ordinary
checker reads. -/
def surface (j : Lean.Json) : Effects.Check SurfaceInput :=
  surfaceWith (fun project => do
    let index ← Effects.Index.build project
    return ⟨index.named, index.bound, Effects.Ordinary.expansion index⟩) j

end VastitasKernel.ResourceSource.Wire
