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
  /-- Dependencies in the data language. The ordinary checker audits all of
  their bodies. This path reads the functions that the program calls. -/
  data : Std.HashSet String := {}
  /-- Why the names of a dependency are not available on this path. -/
  outside : Std.HashMap String DiagnosticNote := {}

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

/-- A dependency in the common data language keeps its ordinary wire
table. A second pass reads the very same physical source for use in
effects bodies. Never reinterpret a dispatch family, Fn parameter,
resource declaration or indexed type as an ordinary callback. -/
private def dataModule (m : ResourceSource.Module) : Bool :=
  let p := m.pureModule
  let h := p.module
  m.functions.isEmpty && m.observations.isEmpty && p.declarations.isEmpty &&
    p.methods.isEmpty && p.contributions.isEmpty && h.generics.isEmpty && h.methods.isEmpty &&
    h.abstractTypes.isEmpty && h.subtypes.isEmpty && h.abstractMethods.isEmpty &&
    h.grants.isEmpty && h.delegations.isEmpty && h.transfers.isEmpty && h.contributions.isEmpty &&
    h.assembly.isNone && h.resourceFunctions.isEmpty &&
    p.functions.all fun f => f.entry == .direct && f.finiteBinders.isEmpty && f.result.ioData &&
      f.params.all (·.type.ioData)

/-- The first declaration that keeps a module out of the data language. -/
private def outsideNote (m : ResourceSource.Module) : DiagnosticNote :=
  let p := m.pureModule
  let h := p.module
  let declarations : List (String × Span) :=
    (p.functions.filter fun f => !(f.entry == .direct && f.finiteBinders.isEmpty && f.result.ioData &&
      f.params.all (·.type.ioData))).map (fun f => (f.name, f.span)) ++
    p.declarations.map (fun d => (d.name, d.span)) ++ h.generics.map (fun g => (g.name, g.span)) ++
    h.abstractTypes.map (fun t => (t.name, t.span)) ++ h.resourceFunctions.map (fun f => (f.name, f.span)) ++
    m.functions.map (fun f => (f.name, f.span)) ++ h.methods.map (fun f => (f.name, f.span))
  match declarations.head? with
  | some (name, span) => ⟨s!"`{name}` has a signature or a form that macro and IO programs cannot use", span⟩
  | none => ⟨"this module has declarations that macro and IO programs cannot use", h.span⟩

/-- Test membership of the shared grammar for a whole package. The
original checker still audits every declaration, even when this pass
finds a package outside the shared grammar. Count each physical file
once and charge even unsuccessful probes to the global token budget. -/
private def dataSources (layout : PhysicalSources.Layout) (prog : ResourceSource.Program)
    (files : Std.TreeMap Nat Nat) (roots : Std.HashMap String (Nat × String))
    (project : Project) (charged : Nat) : Effects.Check Project := do
  let mut candidates : Array (ResourceSource.Package × Array Effects.Source) := #[]
  let mut outside : Std.HashMap String DiagnosticNote := {}
  let mut occupied : Std.HashSet String := {}
  for src in project.sources do occupied := occupied.insert src.scope.owner
  let mut total := charged
  let mut visited : Std.HashSet Nat := {}
  for pkg in prog.packages do
    let owner := pkg.id.source
    if owner == project.root || occupied.contains owner then continue
    if let some m := pkg.modules.find? (!dataModule ·) then
      outside := outside.insert owner (outsideNote m)
      continue
    if pkg.geometryCompat.isSome then continue
    let mut sources : Array Effects.Source := #[]
    let mut reason : Option DiagnosticNote := none
    for m in pkg.modules do
      let p := m.pureModule
      let site := (p.functions.head?.map (·.span)).or (p.module.imports.head?.map (·.span))
      let some site := site | continue
      let some (_, i) := files.getEntryLE? site.start | throw (protocolError "missing function file")
      let some file := layout.files[i]? | throw (protocolError "missing function file")
      let scope := Scope.mk owner p.module.path
      -- Inline modules can share a file. They remain on the indexed path.
      if visited.contains i || !(moduleScope file scope.path owner roots false false
          project.root i layout.entry).isOk then
        reason := some ⟨"macro and IO programs need each module of this package in a file of its own", p.module.span⟩
        break
      visited := visited.insert i
      let tokens ← match Tokens.scan file.text file.offset scope with
        | .ok ts => pure ts
        | .error e =>
          if e.code == "E_LIMIT" then throw e
          else pure #[]
      total := total + tokens.size
      requireAt (total ≤ Limits.elaborationWork) site "program token budget exceeded" "E_LIMIT"
      let src ← match Effects.Parse.source tokens scope with
        | .ok src => pure src
        | .error e =>
          if e.code == "E_LIMIT" then throw e
          let holder := p.functions.find? fun f => f.span.start ≤ e.span.start && e.span.start < f.span.end
          reason := some ⟨(holder.elim "" fun f => s!"in `{f.name}`: ") ++ e.message, e.span⟩
          break
      if !src.macros.isEmpty || src.functions.size != p.functions.length ||
          src.imports.size != p.module.imports.length then
        reason := some ⟨"this module has declarations that macro and IO programs cannot use", site⟩
        break
      for f in src.functions, original in p.functions do
        unless f.name.text == original.name && f.isPublic == original.isPublic &&
            f.name.span.start ≥ original.span.start && f.name.span.end ≤ original.span.end do
          throw (protocolError "function does not belong to its physical declaration")
      sources := sources.push src
    if let some why := reason then outside := outside.insert owner why
    else candidates := candidates.push (pkg, sources)
  -- Add complete dependency closures in topological order. A library
  -- with an unsupported prerequisite cannot shadow an available symbol.
  let mut out := project
  let mut available : Std.HashSet String := {}
  let mut remaining := candidates
  let mut work := 0
  for _ in [:candidates.size] do
    let before := remaining.size
    let mut rest := #[]
    for (pkg, sources) in remaining do
      work := work + pkg.dependencies.length + 1
      requireAt (work ≤ Limits.elaborationWork) {} "package binding work exceeded" "E_LIMIT"
      if pkg.dependencies.all (fun d => available.contains d.target) then
        out := { out with sources := out.sources ++ sources, data := out.data.insert pkg.id.source }
        available := available.insert pkg.id.source
      else rest := rest.push (pkg, sources)
    remaining := rest
    if rest.isEmpty || rest.size == before then break
  for (pkg, _) in remaining do
    if let some why := pkg.dependencies.findSome? (outside[·.target]?) then
      outside := outside.insert pkg.id.source why
  return { out with outside }

/-- The UTF-8 predicates are ordinary exact functions. Replay their source
in the expression checker as well, so that both kinds of caller use the
same definitions. Keep the ordinary checker responsible for the original
function table and the public module binding. -/
private def withUTF8 (layout : PhysicalSources.Layout) (project : Project) (total : Nat) :
    Effects.Check (Project × Nat) := do
  let mut project := project
  let mut total := total
  let files := physicalFileIndex layout
  for (owner, library) in project.packages do
    if library != "vastitas_std" then continue
    let scope := Scope.mk owner ["utf8"]
    if project.publicModules[scope]? != some true then continue
    let path := (owner.dropEnd "Vastitas.toml".length).copy ++ "target/package/utf8/mod.vast"
    let some file := manifestFile? layout files path | throw (protocolError "missing standard UTF-8 module")
    let tokens ← Tokens.scan file.text file.offset scope
    total := total + tokens.size
    requireAt (total ≤ Limits.elaborationWork) tokens.site "program token budget exceeded" "E_LIMIT"
    let src ← Effects.Parse.source tokens scope
    unless src.macros.isEmpty && src.children.isEmpty && src.imports.isEmpty &&
        src.functions.any (fun f => f.isPublic && f.name.text == "is_scalar" &&
          f.params.map (·.ty) == #[.int] && f.result == .bool) do
      throw (protocolError "invalid UTF-8 module interface")
    project := { project with sources := project.sources.push src }
  return (project, total)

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
  for src in project.sources do
    for child in src.children do
      unless seen.contains { src.scope with path := src.scope.path ++ [child.name] } do
        throw (protocolError "missing child module syntax")
  if entry then
    let (extended, work) ← withUTF8 layout project total
    project ← dataSources layout decoded files roots extended work
  return ⟨project, ← readEffects (replaceSources (revisionInput j) projection), entry⟩

end VastitasKernel.ResourceSource.Wire
