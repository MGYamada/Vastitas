import VastitasKernel.ResourceProtocol
import VastitasKernel.Effects.Declarations

set_option autoImplicit false

/-! Protocol 10 has one physical file table. The macros of a token-bearing
module are replayed from those bytes, and so is each function that uses a
macro or IO. The module can also give functions and imports to the ordinary
checker in its declaration table. The ordinary checker receives the same
package graph, external module declarations, spans and unchanged non-surface
modules, and of a token-bearing module the items of the table that name no
declaration of the token route. Its receipt is a prerequisite for admission. -/
namespace VastitasKernel.Effects

structure Project where
  root : String
  sources : Array Source
  publicModules : Std.HashMap Scope Bool := {}
  dependencies : Std.HashMap (String × String) String := {}
  packages : Std.HashMap String String := {}
  /-- Physical modules that declare the public NativeFast marker. -/
  profiles : Std.HashSet Scope := {}
  /-- By scope key, the declarations of ordinary modules that a macro and IO
  module cannot use, with the reason. -/
  unavailable : Std.HashMap String DiagnosticNote := {}

/-- What a path means in a module with macros or IO. -/
inductive Named where
  /-- A declaration that only the token route reads: a macro, a function that
  this route checks, or an operation that only this route has. -/
  | token
  /-- A function of the ordinary tables, by the start of its name. -/
  | function (name : Nat)
  /-- A declaration of the ordinary tables that the token route cannot use,
  by the start of the declaration. -/
  | unavailable (start : Nat)
  /-- `Some` or `None`. Both checkers have the constructors of an option. The
  ordinary checker reads them in a function that it alone can read. -/
  | option
  | other
  deriving Inhabited

/-- The reading of a macro call in a function that the ordinary checker
reads. -/
inductive Reading where
  /-- The tree of the ordinary wire for the expansion, with the names that
  the tree takes from the module of the macro. -/
  | tree (value : Lean.Json) (names : List String)
  /-- The expansion has a form that the ordinary checker does not have. The
  reason completes "the expansion of `m!` …". -/
  | outside (reason : String)

/-- The answers of the index of the declarations for the choice of the route
of each function. -/
structure Routes where
  /-- What a path that a function uses means. -/
  named : Tok → Named
  /-- What a declaration or an import of the scope has the name of a binding. -/
  bound : Tok → Named
  /-- The reading of the macro call `name!(raw)` in a function of a scope,
  with the place of the call, and the last mark and the work of the calls
  before it. The result has the mark and the work after the call. -/
  expand : Scope → Tok → Tokens → Span → Nat → Nat → Check (Reading × Nat × Nat)

end VastitasKernel.Effects

namespace VastitasKernel.ResourceSource.Wire
open Lean (Json)
open JsonDecode Effects

private def protocolError (message : String) : Diagnostic := {code := "E_PROTOCOL", message}

private def readEffects {α : Type} (r : Except String α) : Effects.Check α :=
  r.mapError protocolError

private def asTokens (raw : Json) (ts : Tokens) : Except String Unit := do
  let rows ← (← field raw "tokens").getArr?
  unless rows.size == ts.size do throw "unmatched number of surface tokens"
  for row in rows, t in ts do
    let .arr #[.str spelling, start, stop] := row | throw "invalid surface token"
    unless spelling == t.text && (← start.getNat?) == t.span.start && (← stop.getNat?) == t.span.end do
      throw "surface token differs from physical source"

private def appFiles (layout : PhysicalSources.Layout) (p : Program) : Except String Unit := do
  let some pkg := p.packages.getLast? | throw "missing flat application"
  unless p.root == appManifest && pkg.id.source == p.root && !pkg.dependencies.isEmpty do
    throw "invalid dependency-bearing flat package"
  let mut header := "[package]\nname = \"vastitas_application\"\nversion = \"0.0.0\"\nedition = \"2026\"\nroot = \"entry.vast\"\n[dependencies]\n"
  for d in pkg.dependencies do
    unless binding d.alias do throw "invalid flat dependency alias"
    header := header ++ d.alias ++ " = { path = \"" ++ d.alias ++ "\" }\n"
  let some manifest := layout.files[0]? | throw "missing flat manifest"
  unless manifest.text == header do throw "flat alias table differs from the dependencies"
  let some entry := layout.files[layout.entry]? | throw "missing flat module table"
  let count := layout.files.size - layout.entry - 1
  let mut text := ""
  for i in [:count] do text := text ++ s!"mod part{i};\n"
  unless count > 0 && pkg.modules.length == count+1 && entry.text == text &&
      entry.path == (appLabel ++ "entry.vast").toUTF8 do throw "invalid flat module table"

/-- The generated root of a program without a manifest declares its files
and nothing else. -/
private def emptyModule (m : Json) : Except String Unit := do
  fields m ["path", "public", "span", "imports", "functions", "generics", "methods"]
  for key in ["imports", "functions", "generics", "methods"] do
    unless (← array m key).isEmpty do throw "a generated module table cannot have declarations"

/-- The table of a token-bearing module holds imports and functions. Every
other declaration of the ordinary grammar needs a module without tokens. -/
private def tokenModule (m : Json) : Except String Unit := do
  fields m ["path", "public", "span", "imports", "functions", "generics", "methods"]
  for key in ["generics", "methods"] do
    unless (← array m key).isEmpty do
      throw "the declaration table of a token-bearing module holds only imports and functions"

/-- Keep the rows of a table of a module whose start is not in `dropped`. A
row in `expanded` gives its place to the row there. -/
private def keepRows (m : Json) (key : String) (dropped : Std.HashSet Nat)
    (expanded : Std.HashMap Nat Json := {}) : Except String Json := do
  let rows ← (← field m key).getArr?
  let mut kept := #[]
  for row in rows do
    let start := (← decodeSpan row).start
    if dropped.contains start then continue
    kept := kept.push (expanded[start]?.getD row)
  return m.setObjVal! key (.arr kept)

/-- The levels of a request below a function row. The decoder reads a body
to the depth `Limits.sourceNesting`, and each of its steps goes down a few
levels of the text. -/
private def rowNesting : Nat := 8 * Limits.sourceNesting

/-- Whether a request holds the expansion of a macro call. The kernel alone
makes an expansion, from the tokens of the call, so no request can hold one.
The search goes over every array and object of the request, to any depth,
and a request has fewer of them than bytes. -/
def holdsExpansion (request : Json) : Bool := Id.run do
  let mut pending : Array Json := #[request]
  for _ in [:Limits.requestBytes] do
    let some node := pending.back? | return false
    pending := pending.pop
    match node with
    | .arr items =>
      for item in items do
        if item matches .arr _ | .obj _ then pending := pending.push item
    | .obj fields =>
      if let (.ok (.str "macro"), .ok _) := (node.getObjVal? "kind", node.getObjVal? "value") then return true
      for (_, value) in fields do
        if value matches .arr _ | .obj _ then pending := pending.push value
    | _ => pure ()
  return true

/-- Put the expansion of each macro call of a body in the node of the call,
by the start of the call. -/
private def withExpansions (values : Std.HashMap Nat Json) : Nat → Json → Except String Json
  | 0, _ => throw "function body nesting limit"
  | fuel + 1, .arr items => .arr <$> items.mapM (withExpansions values fuel)
  | fuel + 1, .obj fields => do
    let node := Json.obj fields
    if let .ok (.str "macro") := node.getObjVal? "kind" then
      let some value := values[(← decodeSpan node).start]? | throw "macro call without an expansion"
      return node.setObjVal! "value" value
    let mut out := node
    for (key, value) in fields do
      out := out.setObjVal! key (← withExpansions values fuel value)
    return out
  | _, j => return j

/-- Take the rows in `dropped` out of the tables of the modules in `modules`:
the functions that the token route reads, and the imports that name its
declarations. The ordinary checker reads the other rows. `places` holds the
new place of a root module whose first item went with them. `expanded` holds
the rows of the functions with a macro call, each with the expansions of its
calls. -/
private def dropRows (j : Json) (modules : Std.HashSet Scope) (dropped : Std.HashSet Nat)
    (places : Std.HashMap Scope Span) (expanded : Std.HashMap Nat Json) : Except String Json := do
  if dropped.isEmpty && expanded.isEmpty then return j
  let packages ← (← (← field j "packages").getArr?).mapM fun pkg => do
    let owner ← str pkg "source"
    let rows ← (← (← field pkg "modules").getArr?).mapM fun m => do
      let scope := Scope.mk owner (← segments m "path")
      if !modules.contains scope then return m
      let m ← keepRows (← keepRows m "functions" dropped expanded) "imports" dropped
      let some span := places[scope]? | return m
      return m.setObjVal! "span" (Json.mkObj [("start", span.start), ("end", span.end),
        ("line", span.line), ("column", span.column)])
    return pkg.setObjVal! "modules" (.arr rows)
  return j.setObjVal! "packages" (.arr packages)

private def replaceSources (j : Json) (projection : Std.HashMap Nat String) : Except String Json := do
  let mut root ← field j "root_source"
  let entry ← root.getObjValAs? Nat "offset"
  if let some s := projection[entry]? then root := root.setObjVal! "text" s
  if let .ok raw := root.getObjVal? "files" then
    let rows ← (← raw.getArr?).mapM fun row => do
      let offset ← row.getObjValAs? Nat "offset"
      if offset != entry then
        if let some s := projection[offset]? then return row.setObjVal! "text" s
      return row
    root := root.setObjVal! "files" (.arr rows)
  return (← without j "effects").setObjVal! "root_source" root

structure SurfaceInput where
  project : Project
  projection : Json
  entry : Bool
  /-- The functions that left the tables of their modules, each by its extent,
  with the note that tells why the token replay reads it. -/
  moved : Array (Nat × Nat × DiagnosticNote) := #[]

/-- Attach a module only to its canonical physical owner. A library in
flat mode shares names with the entry, but can never supply that entry. -/
private def moduleScope (file : PhysicalSources.File) (path : List String) (owner : String)
    (roots : Std.HashMap String (Nat × String))
    (flat legacy : Bool) (root : String) (i entry : Nat) : Except String (Scope × Bool) := do
  if legacy then
    unless owner == root && path.isEmpty do throw "invalid flat module identity"
    return (⟨root, []⟩, i != entry)
  let some label := String.fromUTF8? file.path | throw "expected a UTF-8 package label"
  let base := (owner.dropEnd "Vastitas.toml".length).copy
  unless owner.endsWith "/Vastitas.toml" && label.startsWith base && label.endsWith ".vast" do
    throw "surface source has a different physical owner"
  if flat && owner == root then
    let part := i - entry - 1
    unless i > entry && path == [s!"part{part}"] && label == appLabel ++ s!"part{part}.vast" do
      throw "flat entry or library differs from the module table"
    return (⟨root, []⟩, part != 0)
  if owner == root && root == appManifest then
    throw "flat application label disagrees with its entry mode"
  let some (start, directory) := roots[owner]? | throw "missing package root location"
  if path.isEmpty then
    unless start == file.offset do throw "surface root is not the checked package root"
  else
    let stem := directory ++ "/" ++ String.intercalate "/" path
    unless label == stem ++ ".vast" || label == stem ++ "/mod.vast" do
      throw "surface path does not match its module file"
  if owner == root && path.isEmpty != (i == entry) then throw "surface entry differs from the physical entry"
  return (⟨owner, path⟩, false)

/-- The type of a value that is one object of the exact runtime for both
routes of compilation: an integer, an integer of a fixed width, an error of
one number, an `IOError`, an owned string, a pair of integers, an option of
such a value, a vector of integers and a result of two such values. -/
private def crossingObject : Indexed.Core.PureType → Option Effects.Ty
  | .int => some .int
  | .nat => some .nat
  | .fixed .i64 => some .i64
  | .fixed .i32 => some .i32
  | .fixed .u8 => some .u8
  | .fixed .usize => some .usize
  | .fixed .u64 => some .u64
  | .code .errorKind => some .errorKind
  | .code .utf8Error => some .utf8Error
  | .pair .nat => some (.pair .nat)
  | .pair .int => some (.pair .int)
  | .option payload => (crossingObject payload).map .option
  | .vec .int => some (.vec .int)
  | .result value error => do return .result (← crossingObject value) (← crossingObject error)
  | .ioError => some .ioError
  | .string => some .string
  | .bool | .unit | .real _ | .complex _ => none

/-- The type of a value that both routes of compilation represent. -/
private def crossing : Indexed.FunctionSource.FnType → Option Effects.Ty
  | .data (.pure t) => match t with
    | .bool => some .bool
    | .unit => some .unit
    | .real f => some (.real f)
    | .complex f => some (.complex f)
    | t => crossingObject t
  | _ => none

/-- The signature of an ordinary function for a call from a macro and IO
module: a direct function of values that cross, without static arguments. -/
private def signature (f : Indexed.FunctionSource.Function) : Option (Array (String × Effects.Ty) × Effects.Ty) := do
  guard (f.entry == .direct && f.finiteBinders.isEmpty)
  let params ← f.params.mapM fun p => do return (p.name, ← crossing p.type)
  return (params.toArray, ← crossing f.result)

mutual
  /-- The names that a body binds, each with its place (`.inl`), and the
  paths that it uses (`.inr`). -/
  private def exprNames : Indexed.FunctionSource.Expr → List ((String × Span) ⊕ TypePath)
    | .variable name span => [.inr ⟨[name], span⟩]
    | .functionValue path _ => [.inr path]
    | .call callee arguments _ | .finiteCall callee _ arguments _ | .finiteLookup callee arguments _ =>
      .inr callee :: (arguments.map exprNames).flatten
    | .invoke callee arguments _ => exprNames callee ++ (arguments.map exprNames).flatten
    | .lambda params _ body _ => params.map (fun p => .inl (p.name, p.span)) ++ blockNames body
    | .unary _ operand _ | .propagate operand _ => exprNames operand
    | .binary _ left right _ => exprNames left ++ exprNames right
    | .branch condition yes no _ => exprNames condition ++ blockNames yes ++ blockNames no
    | .block body _ | .loopE body _ => blockNames body
    | .pack _ witness fields _ => exprNames witness ++ (fields.map exprNames).flatten
    | .matchE scrutinee patterns values _ =>
      exprNames scrutinee ++ (patterns.flatMap fun p => p.bindings.map .inl) ++ (values.map exprNames).flatten
    | .vector _ operands _ => (operands.map exprNames).flatten
    | .text _ operands _ => (operands.map exprNames).flatten
    -- The tokens of a macro call are no part of the tree. The names of the
    -- call are those of its expansion.
    | .expansion _ value _ => exprNames value
    | .integer .. | .float .. | .boolean .. | .unit .. | .lifted .. | .macroCall .. => []
  private def stmtNames : Indexed.FunctionSource.Stmt → List ((String × Span) ⊕ TypePath)
    | .letE name _ value span | .mutE name _ value span => .inl (name, span) :: exprNames value
    | .unpack value witness fields span =>
      .inl (witness, span) :: fields.map (fun name => .inl (name, span)) ++ exprNames value
    | .assign _ value _ => exprNames value
    | .ifE condition yes no _ =>
      exprNames condition ++ blockNames yes ++ (match no with | some body => blockNames body | none => [])
    | .forE name first last _ body span =>
      .inl (name, span) :: exprNames first ++ exprNames last ++ blockNames body
    | .whileE condition body _ => exprNames condition ++ blockNames body
    | .loopE body _ => blockNames body
    | .breakE value _ => (match value with | some e => exprNames e | none => [])
    | .continueE _ => []
  private def blockNames : Indexed.FunctionSource.Block → List ((String × Span) ⊕ TypePath)
    | .mk statements result _ => (statements.map stmtNames).flatten ++ exprNames result
end

mutual
  /-- Whether a body has a form that only the ordinary grammar has: `while`,
  `loop` or a type `Fn<…>`. -/
  private def exprOrdinary : Indexed.FunctionSource.Expr → Bool
    | .loopE .. => true
    | .lambda params result body _ =>
      params.any (·.type matches .function _) || result matches .function _ || blockOrdinary body
    | .call _ arguments _ | .finiteCall _ _ arguments _ | .finiteLookup _ arguments _ =>
      (arguments.map exprOrdinary).any id
    | .invoke callee arguments _ => exprOrdinary callee || (arguments.map exprOrdinary).any id
    | .unary _ operand _ => exprOrdinary operand
    | .binary _ left right _ => exprOrdinary left || exprOrdinary right
    | .branch condition yes no _ => exprOrdinary condition || blockOrdinary yes || blockOrdinary no
    | .block body _ => blockOrdinary body
    | .pack _ witness fields _ => exprOrdinary witness || (fields.map exprOrdinary).any id
    | .matchE scrutinee _ values _ => exprOrdinary scrutinee || (values.map exprOrdinary).any id
    | .vector _ operands _ => (operands.map exprOrdinary).any id
    | .text _ operands _ => (operands.map exprOrdinary).any id
    | .propagate value _ | .expansion _ value _ => exprOrdinary value
    | .integer .. | .float .. | .boolean .. | .unit .. | .variable .. | .functionValue .. | .lifted ..
    | .macroCall .. => false
  private def stmtOrdinary : Indexed.FunctionSource.Stmt → Bool
    | .whileE .. | .loopE .. => true
    | .letE _ annotation value _ | .mutE _ annotation value _ =>
      annotation.any (· matches .function _) || exprOrdinary value
    | .unpack value _ _ _ | .assign _ value _ => exprOrdinary value
    | .ifE condition yes no _ =>
      exprOrdinary condition || blockOrdinary yes || (match no with | some body => blockOrdinary body | none => false)
    | .forE _ first last _ body _ => exprOrdinary first || exprOrdinary last || blockOrdinary body
    | .breakE value _ => (match value with | some e => exprOrdinary e | none => false)
    | .continueE _ => false
  private def blockOrdinary : Indexed.FunctionSource.Block → Bool
    | .mk statements result _ => (statements.map stmtOrdinary).any id || exprOrdinary result
end

mutual
  /-- The macro calls of a body, each with the place of the call. -/
  private def exprMacros : Indexed.FunctionSource.Expr → List (TypePath × Span)
    | .macroCall callee span | .expansion callee _ span => [(callee, span)]
    | .call _ arguments _ | .finiteCall _ _ arguments _ | .finiteLookup _ arguments _ =>
      (arguments.map exprMacros).flatten
    | .invoke callee arguments _ => exprMacros callee ++ (arguments.map exprMacros).flatten
    | .lambda _ _ body _ => blockMacros body
    | .unary _ operand _ | .propagate operand _ => exprMacros operand
    | .binary _ left right _ => exprMacros left ++ exprMacros right
    | .branch condition yes no _ => exprMacros condition ++ blockMacros yes ++ blockMacros no
    | .block body _ | .loopE body _ => blockMacros body
    | .pack _ witness fields _ => exprMacros witness ++ (fields.map exprMacros).flatten
    | .matchE scrutinee _ values _ => exprMacros scrutinee ++ (values.map exprMacros).flatten
    | .vector _ operands _ => (operands.map exprMacros).flatten
    | .text _ operands _ => (operands.map exprMacros).flatten
    | .integer .. | .float .. | .boolean .. | .unit .. | .variable .. | .functionValue .. | .lifted .. => []
  private def stmtMacros : Indexed.FunctionSource.Stmt → List (TypePath × Span)
    | .letE _ _ value _ | .mutE _ _ value _ | .unpack value _ _ _ | .assign _ value _ => exprMacros value
    | .ifE condition yes no _ =>
      exprMacros condition ++ blockMacros yes ++ (match no with | some body => blockMacros body | none => [])
    | .forE _ first last _ body _ => exprMacros first ++ exprMacros last ++ blockMacros body
    | .whileE condition body _ => exprMacros condition ++ blockMacros body
    | .loopE body _ => blockMacros body
    | .breakE value _ => (match value with | some e => exprMacros e | none => [])
    | .continueE _ => []
  private def blockMacros : Indexed.FunctionSource.Block → List (TypePath × Span)
    | .mk statements result _ => (statements.map stmtMacros).flatten ++ exprMacros result
end

/-- Whether only the ordinary checker can read a function: it has a finite
binder, a type `Fn<…>`, a `while` or a `loop`. The checker of macros and IO
has none of these forms. -/
private def ordinaryOnly (f : Indexed.FunctionSource.Function) : Bool :=
  !f.finiteBinders.isEmpty || f.params.any (·.type matches .function _) || f.result matches .function _ ||
    blockOrdinary f.body

/-- The names that a function of the ordinary table binds, with their places,
and the paths that it uses, each once: a call, a function as a value, and a
name that the function does not bind itself. A generated binding has no
source name. -/
private def references (f : Indexed.FunctionSource.Function) : List (String × Span) × List TypePath := Id.run do
  let names := blockNames f.body
  let mut bindings := (f.params.map fun p => (p.name, p.span)).reverse
  for n in names do
    if let .inl (name, span) := n then
      unless name.startsWith "$" || name == "_" do bindings := (name, span) :: bindings
  let bound : Std.HashSet String := bindings.foldl (fun set b => set.insert b.1) {}
  let mut seen : Std.HashSet String := {}
  let mut out := []
  for n in names do
    let .inr path := n | continue
    if let [name] := path.path then
      if bound.contains name then continue
    if seen.contains path.name then continue
    seen := seen.insert path.name
    out := path :: out
  return (bindings.reverse, out.reverse)

private def uncallable (name : String) (span : Span) : DiagnosticNote :=
  ⟨s!"`{name}` has a signature or a form that a function with macros or IO cannot use", span⟩

/-- The ordinary modules of the program, for calls from its macro and IO
modules. The ordinary checker reads these modules, binds their tables to the
physical files and checks every body. This path takes from those tables the
name, visibility, declaration span and signature of each function, and the
imports. It reads no body: the ordinary emitter makes the code. `tokens`
holds the modules that this path reads itself, by their rows. The files of a
single-file program share the scope of the root, whose module is empty, so
the scopes of the sources that this path has read are left out too. -/
private def ordinarySources (prog : ResourceSource.Program) (tokens : Std.HashSet Scope)
    (project : Project) : Project := Id.run do
  let tokens := project.sources.foldl (fun set src => set.insert src.scope) tokens
  let mut out := project
  for pkg in prog.packages do
    for m in pkg.modules do
      let p := m.pureModule
      let h := p.module
      let scope := Scope.mk pkg.id.source h.path
      if tokens.contains scope then continue
      let mut functions : Array Effects.Function := #[]
      let mut unavailable := out.unavailable
      for f in p.functions do
        match signature f with
        | some (params, result) =>
          functions := functions.push {
            name := {text := f.name, span := f.span, scope}, isPublic := f.isPublic,
            params := params.map fun (name, ty) => ⟨{text := name, span := f.span, scope}, ty⟩,
            result, contract := {}, body := default, external := true }
        | none => unavailable := unavailable.insert (scope.key f.name) (uncallable f.name f.span)
      let others : List (String × Span) :=
        p.declarations.map (fun d => (d.name, d.span)) ++ h.generics.map (fun g => (g.name, g.span)) ++
        h.abstractTypes.map (fun t => (t.name, t.span)) ++ h.resourceFunctions.map (fun f => (f.name, f.span)) ++
        m.functions.map (fun f => (f.name, f.span)) ++ h.methods.map (fun f => (f.name, f.span))
      for (name, span) in others do
        unavailable := unavailable.insertIfNew (scope.key name) (uncallable name span)
      let imports := h.imports.toArray.map fun i =>
        ({ name := {text := i.alias, span := i.span, scope}
           target := {text := "::".intercalate i.path, span := i.span, scope}, isPublic := i.isPublic } : Effects.Use)
      let places := (p.functions.map (·.span) ++ others.map (·.2)).toArray
      out := { out with unavailable
                        sources := out.sources.push {scope, functions, imports, ordinary := true, places} }
  return out

/-- A classic package can depend on a package containing macro modules
without itself containing quoted syntax. The entry file decides which
compiler can consume the independently checked package projection. -/
def hasSurfaceEntry (j : Json) : Except String Bool := do
  let raw ← field j "effects"
  if ← raw.getObjValAs? Bool "flat" then return true
  let offset ← (← field j "root_source").getObjValAs? Nat "offset"
  for row in ← array raw "files" do
    if (← row.getObjValAs? Nat "offset") == offset then return true
  return false

/-- A file with macros or IO, as the token route has read it. -/
private structure Part where
  /-- The ends of the functions of the table of the module, by their starts. -/
  rows : Std.HashMap Nat Nat := {}
  text : String
  offset : Nat
  tokens : Tokens
  /-- The module of the file in the tables. -/
  module : Scope
  /-- The scope of its names. The files of a program without a manifest share
  the scope of the root. -/
  scope : Scope
  /-- The `use` items of the ordinary table of the module, by their starts. -/
  imports : Std.HashSet Nat
  source : Source
  /-- The first token of the text with every item of the table: the place
  that the request gives to a root module. -/
  first : Option Span := none

/-- The functions of the ordinary tables in a token-bearing module, as the
token route calls them. A function with a signature that does not cross is
unavailable here, and the ordinary functions of the module still call it. -/
private def sharedFunctions (table : Std.HashMap Nat Indexed.FunctionSource.Function) (part : Part)
    (unavailable : Std.HashMap String DiagnosticNote) :
    Array Effects.Function × Std.HashMap String DiagnosticNote := Id.run do
  let scope := part.scope
  let mut functions := #[]
  let mut unavailable := unavailable
  for item in part.source.shared do
    let some f := table[item.start]? | continue
    match signature f with
    | some (params, result) =>
      functions := functions.push {
        name := item.name, isPublic := item.isPublic,
        params := params.map fun (name, ty) => ⟨{text := name, span := f.span, scope}, ty⟩,
        result, contract := {}, body := default, external := true, home := some part.module.path }
    | none => unavailable := unavailable.insert (scope.key f.name) (uncallable f.name f.span)
  return (functions, unavailable)

/-- The name and the tokens between the parentheses of the macro call that
the tree of a function has at `site`, from the tokens of the file. `starts`
holds the index of each token by its start. The place of a call in
parentheses has the parentheses, as the place of every expression does: the
call begins after the opening ones, and as many closing ones follow it. -/
private def invocationAt (tokens : Tokens) (starts : Std.HashMap Nat Nat) (callee : TypePath) (site : Span) :
    Except String (Tok × Tokens) := do
  let differs := "a macro call of a function differs from the tokens of its file"
  let some start := starts[site.start]? | throw differs
  let mut first := start
  for _ in [:tokens.size] do
    unless tokens.val first == "(" do break
    first := first + 1
  let grouped := first - start
  let bang := first + (2 * callee.path.length - 1)
  let .ok name := Effects.Parse.path (tokens.slice first bang) | throw differs
  let close := tokens.after (bang + 1) - 1
  unless !callee.path.isEmpty && name.text == callee.name && name.mark == 0 && tokens.val bang == "!" &&
      tokens.val (bang + 1) == "(" && tokens.val close == ")" do throw differs
  for k in [:grouped] do
    unless tokens.val (close + 1 + k) == ")" do throw differs
  unless (tokens.token (close + grouped)).span.end == site.end do throw differs
  return (name, tokens.inside (bang + 1))

/-- Reconstruct every quoted token and all declarations before projecting
the ordinary module headers. No syntax is accepted from a replacement
string, a generated function or a user-supplied hygiene mark.

The table of a token-bearing module can hold functions and imports. The
ordinary checker reads such a function, and this path reads its name alone,
unless the function names a declaration of the token route: a macro, a
function that this path reads, or an operation that only this path has. Then
this path reads the function from its tokens like every function outside the
table, and the ordinary checker does not see it. The same holds for the
functions that name it, and so on, and for the entry `main` of a program
with `--dep`. `routes` tells
what a path names, from the index of the declarations. Each item of a file is
read by this path or by the ordinary checker, from the same bytes.

A function of the table can hold a macro call. Its tree names the macro and
the place of the call, and not the tokens between the parentheses. The
ordinary checker reads such a function where only it can: the function has a
`while`, a `loop`, a finite binder or a type `Fn<…>`. Then this path expands
each call from the tokens of the file and gives the ordinary checker the
tree of the expansion in the node of the call. The names of an expansion
choose the route of the function like the names of its tree. A function with
an expansion that only this path can read is one of this path. -/
def surfaceWith (routes : Project → Effects.Check Routes) (j : Json) : Effects.Check SurfaceInput := do
  let raw ← readEffects (field j "effects")
  readEffects (fields raw ["flat", "files"])
  let entry ← readEffects (hasSurfaceEntry j)
  if entry && (j.getObjVal? "legacy_geometry").isOk then
    throw (protocolError "the token entry cannot request the compatibility geometry")
  let flat ← readEffects (raw.getObjValAs? Bool "flat")
  let layout ← readEffects (PhysicalSources.layout j)
  let base ← readEffects (without (revisionInput j) "effects")
  let decoded ← readEffects (decodeFields base)
  let root := decoded.root
  let legacy := root == flatPackageId.source
  -- Without macros and IO the same label names an ordinary package.
  if flat && root != appManifest then
    throw (protocolError "flat application label disagrees with its entry mode")
  if flat then readEffects (appFiles layout decoded)
  let mut project : Project := { root, sources := #[] }
  let mut tables : Std.HashMap Scope ResourceSource.Module := {}
  for pkg in decoded.packages do
    for m in pkg.modules do
      tables := tables.insert ⟨pkg.id.source, m.pureModule.module.path⟩ m
    if pkg.id.name != "vastitas_monad" then continue
    for m in pkg.modules do
      let p := m.pureModule
      if p.module.path == ["float"] && p.functions.any (fun f =>
          f.isPublic && f.name == "native_fast" && !f.stdio && f.params.isEmpty &&
          f.finiteBinders.isEmpty && (f.result matches .data (.pure .unit))) then
        project := {project with profiles := project.profiles.insert ⟨pkg.id.source, p.module.path⟩}
  let mut modules : Std.HashMap Scope Json := {}
  -- The ordinary checker binds each root span to the first token of
  -- its package root. Derive the directory once per physical package.
  let mut files : Std.TreeMap Nat Nat := {}
  for f in layout.files, i in [:layout.files.size] do files := files.insert f.offset i
  let mut roots : Std.HashMap String (Nat × String) := {}
  for pkg in ← readEffects (array j "packages") do
    let owner ← readEffects (str pkg "source")
    let name ← readEffects (str pkg "name")
    let version ← readEffects (str pkg "version")
    if !legacy && owner != s!"{name}@{version}/Vastitas.toml" then
      throw (protocolError "noncanonical package label")
    project := { project with packages := project.packages.insert owner name }
    for d in ← readEffects (array pkg "dependencies") do
      let alias ← readEffects (str d "alias")
      let target ← readEffects (str d "target")
      project := { project with dependencies := project.dependencies.insert (owner, alias) target }
    for m in ← readEffects (array pkg "modules") do
      let scope := Scope.mk owner (← readEffects (segments m "path"))
      if modules.contains scope then throw (protocolError "duplicate physical module")
      modules := modules.insert scope m
      if !legacy && scope.path.isEmpty then
        let site ← readEffects (decodeSpan m)
        let some (offset, i) := files.getEntryLE? site.start | throw (protocolError "missing physical root")
        let some file := layout.files[i]? | throw (protocolError "missing physical root")
        let some label := String.fromUTF8? file.path | throw (protocolError "expected a UTF-8 root label")
        let base := (owner.dropEnd "Vastitas.toml".length).copy
        unless label.startsWith base && label.endsWith ".vast" &&
            site.end ≤ offset + file.text.utf8ByteSize do throw (protocolError "wrong package root location")
        roots := roots.insert owner (offset, String.intercalate "/" (label.splitOn "/").dropLast)
      let visibility ← readEffects (m.getObjValAs? Bool "public")
      project := { project with publicModules := project.publicModules.insert scope visibility }
  if flat then
    let some m := modules[Scope.mk root []]? | throw (protocolError "missing flat root")
    readEffects (emptyModule m)
  let rows ← readEffects ((field raw "files").bind Json.getArr?)
  let mut index := 0
  let mut total := 0
  let mut seen : Std.HashSet Scope := {}
  -- The functions of the tables of the token-bearing modules that the
  -- ordinary checker can read, by the start of `fn`.
  let mut table : Std.HashMap Nat Indexed.FunctionSource.Function := {}
  -- The rows that the ordinary checker does not read, by their starts.
  let mut dropped : Std.HashSet Nat := {}
  -- The rows of the functions with a macro call, with the expansions.
  let mut expanded : Std.HashMap Nat Json := {}
  let mut expected := 0
  let mut parts : Array Part := #[]
  for file in layout.files, i in [:layout.files.size] do
    let required := legacy || (if flat then i > layout.entry else entry && i == layout.entry)
    let some row := rows[index]? | do
      if required then throw (protocolError "missing surface file")
      continue
    let offset ← readEffects (row.getObjValAs? Nat "offset")
    if offset != file.offset then
      if required then throw (protocolError "missing physical entry or library")
      continue
    readEffects (fields row ["offset", "package", "path", "tokens"])
    index := index+1
    let owner ← readEffects (str row "package")
    let path ← readEffects (segments row "path")
    let key := Scope.mk owner path
    let some m := modules[key]? | throw (protocolError "unknown surface module")
    readEffects (tokenModule m)
    if !legacy && seen.contains key then throw (protocolError "duplicate surface module")
    let some rowsOf := tables[key]? | throw (protocolError "unknown surface module")
    let imports : Std.HashSet Nat := rowsOf.pureModule.module.imports.foldl (fun set i => set.insert i.span.start) {}
    -- A row is an item of the tokens of its own module.
    let mut own : Std.HashMap Nat Nat := {}
    for f in rowsOf.pureModule.functions do
      -- The ordinary checker reads names of a stream function that its body
      -- does not hold. The token replay alone reads such a function here.
      unless f.entry == .direct && f.plan.groups.isEmpty && f.plan.effects.isNone &&
          f.plan.callbackResult.isNone do
        throw (protocolError "the declaration table of a token-bearing module holds only direct functions")
      own := own.insert f.span.start f.span.end
    if !seen.contains key then
      expected := expected + rowsOf.pureModule.functions.length + rowsOf.pureModule.module.imports.length
      for f in rowsOf.pureModule.functions do
        table := table.insert f.span.start f
    seen := seen.insert key
    let (scope, library) ← readEffects (moduleScope file path owner roots flat legacy root i layout.entry)
    let ts ← Tokens.scan file.text offset scope
    readEffects (asTokens row ts)
    total := total + ts.size
    requireAt (total ≤ Limits.elaborationWork) ts.site "program token budget exceeded" "E_LIMIT"
    let src ← Effects.Parse.source ts scope own imports
    if library || scope.owner != root || !scope.path.isEmpty then
      if let some name := (src.functions.map (·.name) ++ src.shared.map (·.name)).find? (·.text == "main") then
        throw (Effects.problem "E_LIBRARY" "a library cannot define the program entry" name.span)
    if legacy || (flat && owner == root) then
      requireAt src.children.isEmpty ts.site "external modules require a manifest"
    for child in src.children do
      let childKey := { key with path := path ++ [child.name] }
      let some cm := modules[childKey]? | throw (protocolError "missing child module")
      unless project.publicModules[childKey]? == some child.isPublic &&
          (← readEffects (decodeSpan cm)) == child.span do throw (protocolError "incorrect external module binding")
    parts := parts.push { text := file.text, offset, tokens := ts, module := key, scope, imports, source := src,
                          rows := own }
  if index != rows.size || index == 0 then throw (protocolError "extraneous or empty surface file table")
  -- Each row of a table is an item of the tokens of its module.
  let found := parts.foldl (init := 0) fun n p =>
    n + p.source.shared.size + (p.source.imports.filter (·.shared)).size
  unless found == expected do
    throw (protocolError "the declaration table of a token-bearing module differs from its tokens")
  let mut left : Array (Nat × Nat × DiagnosticNote) := #[]
  if found > 0 then
    -- The index of the declarations, with every function of the tables as the
    -- ordinary checker would read it. A function keeps its name, its
    -- visibility and its place on either route, so the index answers for the
    -- final choice too.
    let mut first := project
    for p in parts do
      let (functions, unavailable) := sharedFunctions table p first.unavailable
      first := { first with unavailable
                            sources := first.sources.push { p.source with functions := p.source.functions ++ functions } }
    let answers ← routes (ordinarySources decoded seen first)
    let named := answers.named
    -- For each function of the tables: whether it names a declaration of the
    -- token route itself, and the functions of the tables that it names.
    let mut names : Std.HashMap Nat Nat := {}
    let mut starts : Std.HashMap Nat Nat := {}
    let mut items : Array (Part × Shared) := #[]
    for p in parts do
      for item in p.source.shared do
        names := names.insert item.name.span.start items.size
        starts := starts.insert item.start items.size
        items := items.push (p, item)
    let mut users : Array (Array (Nat × TypePath)) := Array.replicate items.size #[]
    let mut moved := Array.replicate items.size false
    -- What leads a function to the token route, for a diagnostic: the end of
    -- the sentence "… because …", with its place.
    let mut reasons : Array (Option (String × Span)) := Array.replicate items.size none
    let naming := fun (path : TypePath) => (s!"it names `{path.name}`", path.span)
    let mut work : Array Nat := #[]
    -- The rows and the tokens of the modules with a macro call in a function
    -- of the table, by their starts.
    let calling := fun (p : Part) => p.source.shared.any fun item =>
      table[item.start]?.any fun f => !(blockMacros f.body).isEmpty
    let mut rowAt : Std.HashMap Nat Json := {}
    let mut tokenAt : Std.HashMap Nat (Std.HashMap Nat Nat) := {}
    for p in parts do
      unless calling p do continue
      let some m := modules[p.module]? | throw (protocolError "unknown surface module")
      for row in ← readEffects ((field m "functions").bind Json.getArr?) do
        rowAt := rowAt.insert (← readEffects (decodeSpan row)).start row
      let mut indices : Std.HashMap Nat Nat := {}
      for t in p.tokens, i in [:p.tokens.size] do indices := indices.insert t.span.start i
      tokenAt := tokenAt.insert p.offset indices
    -- The marks of the quotes and the work of the expansions, over every
    -- function of the tables.
    let mut mark := 0
    let mut spent := 0
    for (p, item) in items, k in [:items.size] do
      -- With `--dep` the entry is in a module below the generated root, and
      -- only this path reads an entry there.
      if flat && item.name.text == "main" then
        moved := moved.set! k true
        work := work.push k
      let some proposed := table[item.start]? | continue
      let mut f := proposed
      if let (callee, site) :: _ := blockMacros f.body then
        if !ordinaryOnly f then
          -- This path reads the function as it does every function with a
          -- macro call that it can read.
          if reasons[k]!.isNone then reasons := reasons.set! k (some (naming ⟨callee.path, site⟩))
          unless moved[k]! do
            moved := moved.set! k true
            work := work.push k
          continue
        let some indices := tokenAt[p.offset]? | throw (protocolError "unknown surface module")
        let mut values : Std.HashMap Nat Json := {}
        let mut taken : List String := []
        let mut outside : Option (String × Span) := none
        for (callee, site) in blockMacros f.body do
          let (name, raw) ← readEffects (invocationAt p.tokens indices callee site)
          let (reading, last, charged) ← match answers.expand p.scope name raw site mark spent with
            | .ok result => pure result
            | .error d =>
              -- The parser of the tokens has the forms of a function with
              -- macros or IO, and its messages name that kind of function.
              if d.code == "E_UNSUPPORTED" then
                throw { d with notes := d.notes ++ [⟨s!"the arguments and the expansion of `{callee.name}!` are " ++
                  "read with the forms of a function with macros or IO", site⟩] }
              throw d
          mark := last
          spent := charged
          match reading with
          | .tree value used =>
            values := values.insert site.start value
            taken := used ++ taken
          | .outside reason =>
            outside := some (s!"the expansion of `{callee.name}!` {reason}", site)
            break
        if let some reason := outside then
          if reasons[k]!.isNone then reasons := reasons.set! k (some reason)
          unless moved[k]! do
            moved := moved.set! k true
            work := work.push k
          continue
        let some row := rowAt[item.start]? | throw (protocolError "unknown surface function")
        let row ← readEffects do
          return row.setObjVal! "body" (← withExpansions values rowNesting (← field row "body"))
        f ← match Indexed.Wire.function row with
          | .ok read => pure read
          | .error message =>
            throw (Effects.problem "E_LIMIT"
              s!"the ordinary checker cannot read `{item.name.text}` with the expansions of its macro calls: {message}"
              item.name.span)
        -- A name that an expansion takes from the module of its macro is a
        -- declaration. No binding of the function can stand for it.
        let declared : Std.HashSet String := taken.foldl (·.insert ·) {}
        for (name, span) in (references f).1 ++ f.finiteBinders.map (·.nameSpan) do
          if declared.contains name then
            throw (Effects.problem "E_DUPLICATE"
              s!"binding '{name}' has the name of a declaration that the expansion of a macro call uses" span)
        table := table.insert item.start f
        expanded := expanded.insert item.start row
      for path in (references f).2 do
        match named { text := path.name, span := path.span, scope := p.scope } with
        | .token =>
          if reasons[k]!.isNone then reasons := reasons.set! k (some (naming path))
          unless moved[k]! do
            moved := moved.set! k true
            work := work.push k
        | .option =>
          -- This path cannot read a function with a form of the ordinary
          -- grammar alone, and the ordinary checker has the constructors.
          unless ordinaryOnly f do
            if reasons[k]!.isNone then reasons := reasons.set! k (some (naming path))
            unless moved[k]! do
              moved := moved.set! k true
              work := work.push k
        | .function name =>
          if let some callee := names[name]? then users := users.modify callee (·.push (k, path))
        | .unavailable start =>
          if let some callee := starts[start]? then users := users.modify callee (·.push (k, path))
        | .other => pure ()
    let mut next := 0
    for _ in [:items.size] do
      let some k := work[next]? | break
      next := next + 1
      for (user, path) in users[k]! do
        if reasons[user]!.isNone then reasons := reasons.set! user (some (naming path))
        unless moved[user]! do
          moved := moved.set! user true
          work := work.push user
    let mut movedNames : Std.HashSet Nat := {}
    let mut movedItems : Array (Nat × Nat × DiagnosticNote) := #[]
    for (_, item) in items, k in [:items.size] do
      if moved[k]! then
        dropped := dropped.insert item.start
        table := table.erase item.start
        movedNames := movedNames.insert item.name.span.start
        -- Tell why this path reads the function.
        let note : DiagnosticNote := match reasons[k]! with
          | some (why, place) => ⟨s!"`{item.name.text}` is read as a function with macros or IO because {why}", place⟩
          | none => ⟨"with `--dep`, the entry of a file that has or names macros or IO is read as " ++
              "a function with macros or IO", item.name.span⟩
        movedItems := movedItems.push (item.extent.1, item.extent.2, note)
    -- The ordinary checker refuses a binding with the name of a declaration
    -- or an import that it reads. One with the name of a declaration of the
    -- token route is the same error.
    for (p, item) in items, k in [:items.size] do
      if moved[k]! then continue
      let some f := table[item.start]? | continue
      for (name, span) in (references f).1 do
        let shadows := match answers.bound { text := name, span, scope := p.scope } with
          | .token | .option => true
          | .function callee => movedNames.contains callee
          | .unavailable start => dropped.contains start
          | .other => false
        if shadows then
          throw (Effects.problem "E_DUPLICATE" s!"binding '{name}' shadows a visible name" span)
    -- An import that names a declaration of the token route means nothing to
    -- the ordinary checker.
    let mut read : Array Part := #[]
    for part in parts do
      let proposed := part.source.shared.map (·.extent) ++
        (part.source.imports.filter (·.shared)).map (·.extent)
      let place : Option Span :=
        match (SourceText.File.ofText (part.source.projection part.text part.offset proposed) part.offset).next {} with
        | .ok token => some token.span
        | .error _ => none
      let p : Part := { part with first := place }
      for u in p.source.imports do
        if !u.shared then continue
        let onTokens := match named { text := u.name.text, span := u.name.span, scope := p.scope } with
          | .token | .option => true
          | .function name => movedNames.contains name
          | .unavailable start => dropped.contains start
          | .other => false
        if onTokens then dropped := dropped.insert u.start
      if p.source.shared.any (movedNames.contains ·.name.span.start) then
        match Effects.Parse.source p.tokens p.scope (p.rows.filter fun start _ => !dropped.contains start)
            p.imports with
        | .ok source => read := read.push { p with source }
        | .error e =>
          -- The function has a form that this route does not read.
          match movedItems.find? fun (start, stop, _) => start ≤ e.span.start && e.span.start < stop with
          | some (_, _, note) => throw { e with notes := e.notes ++ [note] }
          | none => throw e
      else read := read.push p
    parts := read
    left := movedItems
  let mut projection : Std.HashMap Nat String := {}
  -- The place of a root module is the first token of its file. Where the
  -- ordinary checker reads fewer items than the table holds, the request
  -- names the first token of the text with every item, and the ordinary
  -- checker gets the first token of the text that it reads.
  let mut places : Std.HashMap Scope Span := {}
  for p in parts do
    let (functions, unavailable) := sharedFunctions table p project.unavailable
    let kept := p.source.shared.map (·.extent) ++
      (p.source.imports.filter fun u => u.shared && !dropped.contains u.start).map (·.extent)
    let text := p.source.projection p.text p.offset kept
    projection := projection.insert p.offset text
    if let (false, true, some first) := (legacy, p.module.path.isEmpty, p.first) then
      let some m := modules[p.module]? | throw (protocolError "unknown surface module")
      let .ok last := (SourceText.File.ofText text p.offset).next {}
        | throw (protocolError "wrong package root location")
      if last.span != first then
        unless (← readEffects (decodeSpan m)) == first do
          throw (protocolError "root module must carry the span of the first item of its table")
        places := places.insert p.module last.span
    project := { project with unavailable
                              sources := project.sources.push { p.source with functions := p.source.functions ++ functions } }
  project := ordinarySources decoded seen project
  let tablesOf ← readEffects (dropRows (revisionInput j) seen dropped places expanded)
  -- The entry is a function like the others. Where it stays in the table,
  -- the ordinary checker reads it and this path has no entry.
  let ordinary := parts.any fun p => p.source.shared.any (·.name.text == "main")
  return ⟨project, ← readEffects (replaceSources tablesOf projection), entry && !ordinary, left⟩

end VastitasKernel.ResourceSource.Wire
