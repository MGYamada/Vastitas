import VastitasKernel.Effects.Macro

set_option autoImplicit false

namespace VastitasKernel.Effects

structure Param where
  name : Tok
  ty : Ty
  deriving Inhabited

abbrev Streams := List Stream

def merge (a b : Streams) : Streams := b.foldl (fun l k => if l.contains k then l else k :: l) a

/-- An upper bound on the effects when an action runs. One bit per
parameter refers to the bound on the actual argument. Ordinals are local
to this declaration and bounded by the parameter limit. -/
structure EffectBound where
  streams : Streams := []
  sources : Nat := 0
  fs : Bool := false
  file : Bool := false
  deriving Inhabited

def EffectBound.parameter (i : Nat) : EffectBound := { sources := 1 <<< i }

def EffectBound.union (a b : EffectBound) : EffectBound :=
  ⟨merge a.streams b.streams, a.sources ||| b.sources, a.fs || b.fs, a.file || b.file⟩

def EffectBound.covers (bound actual : EffectBound) : Bool :=
  (!actual.fs || bound.fs) && (!actual.file || bound.file) && actual.streams.all bound.streams.contains &&
    ((bound.sources ||| actual.sources) == bound.sources ||
    (bound.fs && bound.file && [Stream.input, .output, .err].all bound.streams.contains))

structure Contract where
  streams : Streams := []
  writes : List String := []
  fs : Bool := false
  files : List String := []
  result : Option EffectBound := none
  /-- The sole source named by a returned borrow, when explicit. -/
  borrow : Option String := none
  deriving Inhabited

/-- Running a callback includes its immediate effects and those of any
action it returns. The caller substitutes action arguments separately. -/
def Contract.delayed (c : Contract) (nested : EffectBound) : EffectBound :=
  { streams := merge c.streams nested.streams, fs := c.fs || nested.fs,
    file := !c.files.isEmpty || nested.file }

/-- Moving an owner through an enum also transfers the file authority,
including the buffered writer inside a recoverable error. -/
def Ty.fileParameter (ty : Ty) : Bool :=
  ty.ownsFile || (ty matches .handle _ true)

structure Function where
  name : Tok
  isPublic : Bool
  params : Array Param
  result : Ty
  contract : Contract
  body : Expr
  /-- A function of the ordinary tables. The ordinary checker has accepted
  its body, and the ordinary emitter makes its code. This checker reads its
  name, visibility and signature, and no body. -/
  external : Bool := false
  /-- The path of the module that holds an external function in the ordinary
  tables, where it differs from the path of the scope: the files of a program
  without a manifest share the scope of the root. -/
  home : Option (List String) := none
  deriving Inhabited

structure Use where
  name : Tok
  target : Tok
  isPublic : Bool
  /-- The start of `use`: the place of the item in the ordinary table. -/
  start : Nat := 0
  /-- The bytes of the item, from `pub` or `use` to the semicolon. -/
  extent : Nat × Nat := (0, 0)
  /-- The ordinary table of the module holds the item too, and the ordinary
  checker resolves it there. -/
  shared : Bool := false
  deriving Inhabited

/-- A function item of a module with macros or IO that the ordinary table of
the module holds. The ordinary checker reads its signature and its body. This
parser reads its name, its visibility and its extent. -/
structure Shared where
  name : Tok
  isPublic : Bool
  /-- The start of `fn`: the place of the function in the ordinary table. -/
  start : Nat
  /-- The bytes of the item, from `pub` or `fn` to the end of the body. -/
  extent : Nat × Nat
  deriving Inhabited

structure Child where
  name : String
  isPublic : Bool
  span : Span
  deriving Inhabited

structure Source where
  scope : Scope
  functions : Array Function := #[]
  macros : Array Macro.Decl := #[]
  imports : Array Use := #[]
  children : Array Child := #[]
  /-- The `mod` items: declarations that the ordinary module checker reads too. -/
  headers : Array (Nat × Nat) := #[]
  /-- The function items that the ordinary table of the module holds. -/
  shared : Array Shared := #[]
  /-- A module of the ordinary grammar. Its table comes from the ordinary
  checker, which also resolved its imports. -/
  ordinary : Bool := false
  /-- The spans of the declarations of an ordinary module, for diagnostics. -/
  places : Array Span := #[]
  deriving Inhabited

namespace Parse

private def parameters (ts : Tokens) : Check (Array Param) := do
  let mut params : Array Param := #[]
  let args ← ts.comma true
  requireAt (args.size ≤ Limits.generatedLets) ts.site "parameter count exceeded" "E_LIMIT"
  for arg in args do
    let name ← arg.name 0
    arg.expect 1 ":"
    let ty ← Ty.parse Limits.typeNesting (arg.rest 2)
    requireAt (!params.any (·.name.text == name.text)) name.span "duplicate parameter" "E_DUPLICATE"
    if let .stream _ := ty then
      requireAt (!params.any (·.ty == ty)) name.span "duplicate standard stream capability" "E_EFFECT"
    params := params.push ⟨name, ty⟩
  return params

private def stream (ts : Tokens) : Check Stream := do
  let some s := Stream.ofName (ts.val 2) | throw (problem "E_EFFECT" "unknown stream" ts.site)
  requireAt (ts.val 0 == "io" && ts.val 1 == ".") ts.site "expected io.stdin, io.stdout or io.stderr" "E_EFFECT"
  return s

private def contract (ts : Tokens) (params : Array Param) (result : Ty) (isPublic : Bool)
    (name : Tok) : Check Contract := do
  let mut c : Contract := {}
  for e in ← ts.comma do
    let bad := problem "E_EFFECT" "expected a unique effect bound to its parameter" e.site
    match e.val 0 with
    | "io" =>
      if e.val 1 == "." && e.val 2 == "fs" then
        unless e.size == 3 && !c.fs do throw bad
        c := {c with fs := true}
        continue
      if e.val 1 == "." && e.val 2 == "file" then
        unless e.size == 6 && e.val 3 == "(" && !c.files.contains (e.val 4) &&
            params.any (fun p => p.name.text == e.val 4 && p.ty.fileParameter) do throw bad
        c := {c with files := e.val 4 :: c.files}
        continue
      let s ← stream e
      unless e.size == 6 && e.val 3 == "(" && !c.streams.contains s &&
          params.any (fun p => p.name.text == e.val 4 && p.ty == .stream s) do throw bad
      c := { c with streams := s :: c.streams }
    | "mutation" =>
      unless e.size == 6 && e.val 1 == "::" && e.val 2 == "write" && e.val 3 == "(" &&
          !c.writes.contains (e.val 4) && params.any (fun p => p.name.text == e.val 4 && [.mutString, .mutBytes, .mutVec].contains p.ty) do
        throw bad
      c := { c with writes := e.val 4 :: c.writes }
    | "result" =>
      unless e.val 1 == "(" && e.after 1 == e.size && result.computation && c.result.isNone do throw bad
      let mut bound : EffectBound := {}
      for item in ← (e.inside 1).comma do
        if item.val 0 == "effects" then
          let badSource := problem "E_EFFECT" "effects(...) must name a distinct action parameter" item.site
          unless item.size == 4 && item.val 1 == "(" && item.val 3 == ")" do throw badSource
          let some i := params.findIdx? (fun p => p.name.text == item.val 2 && p.ty.computation)
            | throw badSource
          if bound.sources.testBit i then throw badSource
          bound := bound.union (.parameter i)
        else if item.val 0 == "io" && item.val 1 == "." && item.val 2 == "fs" then
          unless item.size == 3 && !bound.fs do throw bad
          bound := {bound with fs := true}
        else if item.val 0 == "io" && item.val 1 == "." && item.val 2 == "file" then
          unless item.size == 3 && !bound.file do throw bad
          bound := {bound with file := true}
        else
          let s ← stream item
          unless item.size == 3 && !bound.streams.contains s do throw bad
          bound := {bound with streams := s :: bound.streams}
      c := { c with result := some bound }
    | "borrow" =>
      unless e.size == 4 && e.val 1 == "(" && result.borrowed && c.borrow.isNone do throw bad
      let src := e.val 2
      unless (src == "stdin" && result.computation) || params.any (fun p =>
        p.name.text == src && (p.ty.borrowed || p.ty == .stream .input ||
          (p.ty matches .handle .reader true | .handle .writer true))) do throw bad
      c := { c with borrow := some src }
    | _ => throw bad
  for p in params do
    if p.ty.fileParameter then
      requireAt (c.files.contains p.name.text) p.name.span "bind the file parameter with io.file" "E_EFFECT"
    if let .stream kind := p.ty then
      requireAt (c.streams.contains kind) p.name.span "bind the stream parameter to its effect" "E_EFFECT"
  if isPublic && result.computation && name.text != "main" then
    requireAt c.result.isSome name.span "declare the returned computation's result(...) effects" "E_EFFECT"
  if isPublic && result.borrowed then
    requireAt c.borrow.isSome name.span "declare the returned loan with borrow(source)" "E_BORROW"
  return c

/-- Check the header before reading a named function's body. An inline
callback attaches the expression fragment already parsed in its caller. -/
def functionSignature (name : Tok) (ts : Tokens) (isPublic : Bool) : Check (Expr → Function) := do
  ts.expect 0 "("
  let params ← parameters (ts.inside 0)
  let arrow := ts.after 0
  ts.expect arrow "->"
  let openPos := (ts.find "{" (arrow+1)).getD ts.size
  let annotated := openPos < ts.size
  if annotated then
    ts.expect (openPos-1) "!"
    requireAt (ts.after openPos == ts.size) name.span "unexpected tokens after effect contract"
  let endPos := if annotated then openPos-1 else openPos
  let result ← Ty.parse Limits.typeNesting (ts.slice (arrow+1) endPos)
  requireAt (!result.capability) name.span "a function cannot return a capability" "E_EFFECT"
  let effects := if annotated then ts.inside openPos else #[]
  let c ← contract effects params result isPublic name
  return fun body => { name, isPublic, params, result, contract := c, body }

private def useItem (ts : Tokens) (isPublic : Bool) : Check Use := do
  let splitAt := (ts.find "as").getD ts.size
  let target ← path (ts.slice 1 splitAt)
  let name ← if splitAt == ts.size then pure (ts.token (splitAt-1)) else do
    requireAt (splitAt+2 == ts.size) ts.site "invalid import alias"
    ts.name (splitAt+1)
  return { name, target, isPublic }

/-- Built-in operations that can also name a module, as in the ordinary parser.
A path such as `complex::zero` names an item of the module. -/
private def moduleSpellings : List String :=
  ["Affine", "Base", "origin", "id", "compose", "apply", "dim", "complex"]

/-- Find item boundaries without scanning the bodies of other items.
A surface file cannot contain any unexamined classic declaration.

`table` holds the functions that the ordinary table of the module gives to
the ordinary checker: by the start of `fn`, the end of the function. This
parser reads the body of every other function. An item of the table must be a
whole item here, so no token stands between the two readings. `imports` holds
the starts of the `use` items of that table. -/
def source (ts : Tokens) (scope : Scope) (table : Std.HashMap Nat Nat := {})
    (imports : Std.HashSet Nat := {}) : Check Source := do
  let mut out : Source := { scope }
  let mut start := 0
  for i in ts.top do
    if i < start then continue
    let isPublic := ts.val i == "pub"
    let j := if isPublic then i+1 else i
    let item := ts.token j
    let first := (ts.token i).span.start
    match item.text with
    | "mod" =>
      let name ← if moduleSpellings.contains (ts.val (j+1)) then pure (ts.token (j+1)) else ts.name (j+1)
      ts.expect (j+2) ";"
      let stop := (ts.token (j+2)).span.end
      out := { out with
        children := out.children.push ⟨name.text, isPublic, { item.span with «end» := stop }⟩
        headers := out.headers.push (first, stop) }
      start := j+3
    | "use" =>
      let mut stop := j+1
      for k in [j+1:ts.size] do
        if ts.val k == ";" then break
        stop := stop+1
      ts.expect stop ";"
      let u ← useItem (ts.slice j stop) isPublic
      out := { out with imports := out.imports.push { u with
        start := item.span.start, extent := (first, (ts.token stop).span.end)
        shared := imports.contains item.span.start } }
      start := stop+1
    | "fn" | "macro" =>
      let mut openPos := j+1
      for k in [j+1:ts.size] do
        if ts.val k == "{" then break
        openPos := openPos+1
      ts.expect openPos "{"
      if item.text == "fn" && ts.val (openPos-1) == "!" then
        openPos := ts.after openPos
        ts.expect openPos "{"
      start := ts.after openPos
      if item.text == "fn" then
        let name ← ts.name (j+1)
        if let some stop := table[item.span.start]? then
          let last := (ts.token (start-1)).span.end
          requireAt (last == stop) item.span "a function of the ordinary table is not an item of the tokens" "E_PROTOCOL"
          out := { out with shared := out.shared.push ⟨name, isPublic, item.span.start, (first, last)⟩ }
        else
          let signature ← functionSignature name (ts.slice (j+2) openPos) isPublic
          let body ← expr maxDepth (ts.slice openPos start)
          out := { out with functions := out.functions.push (signature body) }
      else
        let d ← Macro.declare (ts.slice j start) isPublic
        Macro.audit d
        out := { out with macros := out.macros.push d }
    | _ => throw (problem "E_PARSE" "expected fn, macro, use or mod" item.span)
  return out

end Parse

/-- The text that the ordinary checker reads in place of a file with macros or
IO: the `mod` items and the items of `kept`, each at its place, and blanks. -/
def Source.projection (src : Source) (s : String) (base : Nat) (kept : Array (Nat × Nat) := #[]) : String := Id.run do
  let raw := s.toUTF8
  let mut bytes := ByteArray.mk <| raw.data.map fun b => if b == 10 then 10 else 32
  for (first, stop) in src.headers ++ kept do
    bytes := raw.copySlice (first-base) bytes (first-base) (stop-first)
  return String.fromUTF8! bytes

end VastitasKernel.Effects
