import VastitasKernel.ResourceProtocol
import VastitasKernel.Effects.Declarations

set_option autoImplicit false

/-! Protocol 10 has one physical file table. Functions and macros in a
token-bearing module are replayed from those bytes. The ordinary checker
receives the same package graph, external module declarations, spans and
unchanged non-surface modules. Its receipt is a prerequisite for admission. -/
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

private def emptyModule (m : Json) : Except String Unit := do
  fields m ["path", "public", "span", "imports", "functions", "generics", "methods"]
  for key in ["imports", "functions", "generics", "methods"] do
    unless (← array m key).isEmpty do throw "a token-bearing module cannot have a second declaration table"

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

/-- The type of a value that both routes of compilation represent. -/
private def crossing : Indexed.FunctionSource.FnType → Option Effects.Ty
  | .data (.pure t) => match t with
    | .int => some .int
    | .nat => some .nat
    | .bool => some .bool
    | .unit => some .unit
    | .pair .nat => some (.pair .nat)
    | .pair .int => some (.pair .int)
    | .real f => some (.real f)
    | .complex f => some (.complex f)
  | _ => none

/-- The signature of an ordinary function for a call from a macro and IO
module: a direct function of values that cross, without static arguments. -/
private def signature (f : Indexed.FunctionSource.Function) : Option (Array (String × Effects.Ty) × Effects.Ty) := do
  guard (f.entry == .direct && f.finiteBinders.isEmpty)
  let params ← f.params.mapM fun p => do return (p.name, ← crossing p.type)
  return (params.toArray, ← crossing f.result)

private def uncallable (name : String) (span : Span) : DiagnosticNote :=
  ⟨s!"`{name}` has a signature or a form that macro and IO programs cannot use", span⟩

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
        (⟨{text := i.alias, span := i.span, scope}, {text := "::".intercalate i.path, span := i.span, scope},
          i.isPublic⟩ : Effects.Use)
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

/-- Reconstruct every quoted token and all declarations before projecting
the ordinary module headers. No syntax is accepted from a replacement
string, a generated function or a user-supplied hygiene mark. -/
def surface (j : Json) : Effects.Check SurfaceInput := do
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
  for pkg in decoded.packages do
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
  let mut projection : Std.HashMap Nat String := {}
  let mut seen : Std.HashSet Scope := {}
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
    readEffects (emptyModule m)
    if !legacy && seen.contains key then throw (protocolError "duplicate surface module")
    seen := seen.insert key
    let (scope, library) ← readEffects (moduleScope file path owner roots flat legacy root i layout.entry)
    let ts ← Tokens.scan file.text offset scope
    readEffects (asTokens row ts)
    total := total + ts.size
    requireAt (total ≤ Limits.elaborationWork) ts.site "program token budget exceeded" "E_LIMIT"
    let src ← Effects.Parse.source ts scope
    if library || scope.owner != root || !scope.path.isEmpty then
      if let some f := src.functions.find? (·.name.text == "main") then
        throw (Effects.problem "E_LIBRARY" "a library cannot define the program entry" f.name.span)
    if legacy || (flat && owner == root) then
      requireAt src.children.isEmpty ts.site "external modules require a manifest"
    for child in src.children do
      let childKey := { key with path := path ++ [child.name] }
      let some cm := modules[childKey]? | throw (protocolError "missing child module")
      unless project.publicModules[childKey]? == some child.isPublic &&
          (← readEffects (decodeSpan cm)) == child.span do throw (protocolError "incorrect external module binding")
    projection := projection.insert offset (src.projection file.text offset)
    project := { project with sources := project.sources.push src }
  if index != rows.size || index == 0 then throw (protocolError "extraneous or empty surface file table")
  project := ordinarySources decoded seen project
  return ⟨project, ← readEffects (replaceSources (revisionInput j) projection), entry⟩

end VastitasKernel.ResourceSource.Wire
