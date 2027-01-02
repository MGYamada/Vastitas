import VastitasKernel.Effects.Format
import VastitasKernel.Effects.Resolve

set_option autoImplicit false

/-! Resolve the macro before inspecting its arguments. Only the two
output helpers carry an implicit receiver, which is selected by the
enclosing function's contract during elaboration. All other calls are
resolved by definition identity, independently of the expected type. -/
namespace VastitasKernel.Effects

structure Body where
  decl : Function
  /-- False for a function of a dependency that no body of the program calls.
  The ordinary checker has accepted its body, and no code is made from it. -/
  used : Bool := true
  calls : Array Nat
  work : Nat
  fsPath : Bool
  deriving Inhabited

structure Program where
  bodies : Array Body
  order : Array Nat
  main : Option Nat

namespace Expand

private structure State where
  mark : Nat := 0
  work : Nat := 0
  calls : Array Nat := #[]
  callbacks : Array Function := #[]
  stderr : Option Tok := none

private abbrev M := StateT State Check

private def charge (n : Nat) (site : Span) : M Unit := do
  let work := (← get).work + n
  if work > Limits.elaborationWork then throw (problem "E_LIMIT" "macro expansion work exceeded" site)
  modify fun st => { st with work }

private def target (idx : Index) (name : Tok) : M Tok := do
  match ← idx.resolve name with
  | .function i =>
    if idx.main == some i then throw (problem "E_MAIN" "the entry cannot be called or captured" name.span)
    modify fun st => { st with calls := st.calls.push i }
    return { name with callee := some i }
  | .builtin s => return { name with text := s }
  | _ => throw (problem "E_NAME" "expected a function" name.span)

/-- Names that the parser gives to syntax. They skip name resolution, so no
source identifier may be among them. -/
private def syntaxNames : List String :=
  ["if", "&&", "||", "==", "!=", "<=", ">=", "<", ">", "+", "-", "*", "/", "@negate", "!", "?",
   "&", "&mut", "@vec", "@filled", "@subBytes", "@show", "@float", "@set", "@range", "@rangeClosed", "@break", "@continue"]

#guard syntaxNames.all (!binding ·)

private def special (op : String) : Bool := syntaxNames.contains op || op.startsWith "."

private def invocation (idx : Index) (name : Tok) (raw : Tokens) : M Expr := do
  charge raw.size name.span
  let string := fun (tokens : Tokens) =>
    let value := tokens.stringify
    Expr.atom { name with text := "\"\"", decoded := some value }
  if name.text == "stringify" then return string raw
  match ← idx.resolve name with
  | .macros ds =>
    let (decl, args) ← match Macro.select ds raw name.span with
      | .ok chosen => pure chosen
      | .error d =>
        if d.code == "E_MACRO" && ds[0]?.any (fun defn =>
            defn.name.text == "println" && defn.name.scope.path == ["io"] &&
            idx.project.packages[defn.name.scope.owner]? == some "vastitas_monad") then
          let first := raw.val 0
          -- The format is there, so the error belongs to an argument.
          if (raw.token 0).string then
            let parts ← raw.comma
            if parts[0]!.size == 1 then
              for part in parts.extract 1 do
                unless part.isEmpty do discard <| Parse.expr maxDepth part
          let suggestion := if raw.size == 1 && first.utf8ByteSize ≤ 96 && binding first then
              "println!(\"{" ++ first ++ "}\")"
            else
              let simple := raw.size ≤ 32 && raw.all (fun t => t.text.utf8ByteSize ≤ 96) &&
                !raw.top.any (fun i => raw.val i == ",")
              let text := if simple then raw.stringify else ""
              let value := if text.isEmpty || text.utf8ByteSize > 96 then "value" else text
              "println!(\"{}\", " ++ value ++ ")"
          throw (problem "E_FORMAT" ("expected a format literal, use " ++ suggestion) name.span)
        throw d
    charge (ds.size * (raw.size+1)) name.span
    let mark := (← get).mark + 1
    modify fun s => {s with mark}
    let out ← Macro.expand decl args mark
    charge (out.bytes + out.work) name.span
    -- Keep splice locations and the physical bytes used for format
    -- diagnostics. Implicit calls and propagation belong to the invocation.
    let tokens := out.tokens.map (fun t =>
      if t.mark == mark && !t.string then { t with span := name.span } else t)
    Parse.expr maxDepth tokens
  | .builtin "@println" => Format.line name raw
  | _ => throw (problem "E_MACRO" "expected a macro" name.span)

private def localName (idx : Index) (t : Tok) : Check Unit := do
  if t.mark != 0 || t.text == "_" then return ()
  if idx.entries.contains (t.scope.key t.text) || idx.project.unavailable.contains (t.scope.key t.text) ||
      idx.project.publicModules.contains {t.scope with path := t.scope.path ++ [t.text]} ||
      idx.project.dependencies.contains (t.scope.owner, t.text) then
    throw (problem "E_DUPLICATE" s!"binding '{t.text}' shadows a visible name" t.span)

private def checkPattern (idx : Index) : Pattern → Check Unit
  | .var t => localName idx t
  | .alt _ (some p) => checkPattern idx p
  | _ => pure ()

/-- Inline functions are lifted once, with a fresh parameter context.
Like named callbacks they are ordered, checked and compiled even when the
enclosing action is never run. They cannot capture the caller's locals. -/
private def callback (idx : Index) : Nat → Expr → M Tok
  | 0, e => throw (problem "E_LIMIT" "callback nesting limit exceeded" e.head.span)
  | _+1, .atom t => target idx t
  | fuel+1, .invoke t raw => do callback idx fuel (← invocation idx t raw)
  | _+1, .callback t signature body => do
    charge (signature.size + body.head.size) t.span
    let i := idx.functions.size + (← get).callbacks.size
    requireAt (i < Limits.bodyChecking) t.span "too many inline callbacks" "E_LIMIT"
    let fn := (← Parse.functionSignature t signature false) body
    modify fun s => { s with calls := s.calls.push i, callbacks := s.callbacks.push fn }
    return {t with callee := some i}
  | _+1, e => throw (problem "E_FUNCTION" "expected a function name or inline callback" e.head.span)

/-- Only the standard helper can request this binding. All three
identifiers must originate in the same quote. Resolve the reborrow to
the actual parameter before applying the ordinary stream argument check. -/
private def errorReceiver (callee : Tok) (arg : Expr) : M Expr := do
  let bad := problem "E_EFFECT" "expected the bound io.stderr capability" callee.span
  let .call borrow #[.call field #[.atom io] _] _ := arg | throw bad
  unless borrow.text == "&mut" && field.text == ".stderr" && io.text == "io" &&
      callee.mark != 0 && [borrow, field, io].all (fun t =>
        t.mark == callee.mark && t.scope == callee.scope) do throw bad
  let some receiver := (← get).stderr | throw bad
  return .call borrow #[.atom {receiver with span := callee.span}]

private def resolve (idx : Index) : Nat → Expr → M Expr
  | 0, e => throw (problem "E_LIMIT" "recursive macro or expression nesting limit exceeded" e.head.span)
  | fuel+1, e => do
    charge 1 e.head.span
    match e with
    | .atom _ => return e
    | .callback t .. => throw (problem "E_FUNCTION" "inline functions must be passed to a callback parameter" t.span)
    | .invoke name raw => resolve idx fuel (← invocation idx name raw)
    | .line name pieces args =>
      charge pieces.size name.span
      return .line name pieces (← args.mapM (resolve idx fuel))
    | .block site items tail =>
      let items ← items.mapM fun (b, rhs) => do
        if let some binder := b then localName idx binder.name
        return (b, ← resolve idx fuel rhs)
      return .block site items (← resolve idx fuel tail)
    | .cases site value arms =>
      let value ← resolve idx fuel value
      let arms ← arms.mapM fun (p, rhs) => do
        checkPattern idx p
        return (p, ← resolve idx fuel rhs)
      return .cases site value arms
    | .call t args ty =>
      if t.text == "@float" then idx.nativeProfile t
      if t.text == "@range" || t.text == "@rangeClosed" then localName idx args[0]!.head
      let callee ← if special t.text then pure t else target idx t
      let mut values := #[]
      for arg in args, i in [:args.size] do
        if callee.text == "@show" && i == 0 then
          values := values.push (← errorReceiver callee arg)
        else if callee.callee.isNone && ((callee.text == "from_fn" && i == 0) ||
            (["bind", "recover"].contains callee.text && i == 1)) then
          values := values.push (.atom (← callback idx fuel arg))
        else values := values.push (← resolve idx fuel arg)
      return .call callee values ty

/-- The expression of an expansion with every macro call in it expanded too.
No name is resolved here: the reader of the expression decides what a name
means. -/
private def unfold (idx : Index) : Nat → Expr → M Expr
  | 0, e => throw (problem "E_LIMIT" "recursive macro or expression nesting limit exceeded" e.head.span)
  | fuel+1, e => do
    charge 1 e.head.span
    match e with
    | .atom _ => return e
    | .invoke name raw => unfold idx fuel (← invocation idx name raw)
    | .callback t signature body => return .callback t signature (← unfold idx fuel body)
    | .line name pieces args =>
      charge pieces.size name.span
      return .line name pieces (← args.mapM (unfold idx fuel))
    | .block site items tail =>
      let items ← items.mapM fun (b, rhs) => do return (b, ← unfold idx fuel rhs)
      return .block site items (← unfold idx fuel tail)
    | .cases site value arms =>
      let value ← unfold idx fuel value
      return .cases site value (← arms.mapM fun (p, rhs) => do return (p, ← unfold idx fuel rhs))
    | .call t args ty => return .call t (← args.mapM (unfold idx fuel)) ty

/-- The expression that the macro call `name!(raw)` stands for, with the
calls in it expanded: the same declaration, the same marks and the same
reading as in a function with macros or IO. `mark` and `work` are the last
mark and the work of the expansions before it, and the result has those after
it. -/
def call (idx : Index) (name : Tok) (raw : Tokens) (mark work : Nat) : Check (Expr × Nat × Nat) := do
  let (e, after) ← (do unfold idx maxDepth (← invocation idx name raw)).run { mark, work }
  return (e, after.mark, after.work)

/-- Every body in use, including a function with no path from main, gets a
position. Charge repeated calls and deferred callbacks before emitting code. -/
private def order (bodies : Array Body) : Check (Array Nat) := do
  let mut pending := bodies.map (·.calls.size)
  let mut parents : Array (Array Nat) := Array.replicate bodies.size #[]
  let mut ready := #[]
  for body in bodies, i in [:bodies.size] do
    if body.used && body.calls.isEmpty then ready := ready.push i
    for j in body.calls do parents := parents.modify j (·.push i)
  let mut depths := Array.replicate bodies.size 0
  let mut costs := Array.replicate bodies.size 0
  let mut out := #[]
  for _ in [:(bodies.filter (·.used)).size] do
    let some i := ready.back? | do
      let i := (pending.findIdx? (· > 0)).getD 0
      throw (problem "E_RECURSION" "recursive call or action construction" bodies[i]!.decl.name.span)
    ready := ready.pop
    out := out.push i
    let d := bodies[i]!
    let depth := d.calls.foldl (fun n j => max n (depths[j]! + 1)) 1
    let cost := d.calls.foldl (fun n j => n + costs[j]!) d.work
    requireAt (depth ≤ maxDepth && cost ≤ Limits.elaborationWork) d.decl.name.span
      "expanded function work or call depth exceeded" "E_LIMIT"
    depths := depths.set! i depth
    costs := costs.set! i cost
    for caller in parents[i]! do
      pending := pending.modify caller (·-1)
      if pending[caller]! == 0 then ready := ready.push caller
  return out

/-- A function of an ordinary module has no body here. It gets a place when a
body of the program calls it, and then it counts as one unit of work. -/
def program (project : Project) : Check Program := do
  let index ← Index.build project
  let functions := index.functions
  let mut state : State := {}
  let mut bodies : Array Body := functions.map fun decl => { decl, used := false, calls := #[], work := 0, fsPath := false }
  let mut queued := functions.map (!·.external)
  let mut queue := (Array.range functions.size).filter (queued[·]!)
  for next in [:Limits.bodyChecking] do
    let some i := queue[next]? | break
    let some f := functions[i]?.or (state.callbacks[i - functions.size]?) | break
    if f.external then
      bodies := bodies.set! i { decl := f, calls := #[], work := 1, fsPath := false }
      continue
    for p in f.params do localName index p.name
    let stderr := if f.contract.streams.contains .err then
        (f.params.find? (·.ty == .stream .err)).map (·.name) else none
    let (body, after) ← (resolve index maxDepth f.body).run { state with calls := #[], stderr }
    let fsPath := project.packages[f.name.scope.owner]? == some "vastitas_monad" &&
      f.name.scope.path == ["fs"] && ["read", "read_to_string", "write"].contains f.name.text
    bodies := bodies.set! i { decl := { f with body }, calls := after.calls, work := after.work - state.work, fsPath }
    for k in [state.callbacks.size:after.callbacks.size] do
      queue := queue.push (functions.size + k)
      bodies := bodies.push default
    for j in after.calls do
      if j < functions.size && !queued[j]! then
        queued := queued.set! j true
        queue := queue.push j
    state := after
  return ⟨bodies, ← order bodies, index.main⟩

end Expand
end VastitasKernel.Effects
