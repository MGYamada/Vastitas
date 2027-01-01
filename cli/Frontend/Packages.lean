import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
import cli.Frontend.Families
import cli.Frontend.Inputs
import cli.Frontend.Manifest
import cli.Frontend.Modules
import cli.Frontend.Routes

/-! Load a package with its path dependencies. Names stay unresolved in the
request: only the kernel accepts them and assigns identities to declarations. -/
namespace Vastitas.Frontend
namespace Packages

open Host (shown fail context)

/-- What the loader keeps of a package for the choice of grammar in the
packages that depend on it. -/
private structure Summary where
  modules : Std.HashSet (Array String) := {}
  /-- For each module with macros or IO, the names that it gives to other
  modules: its functions, its macros and the names that its imports bind. -/
  tokens : Std.HashMap (Array String) (Std.HashSet String) := {}
  /-- For each module, the path of each `use` item of its file by the name
  that the item binds. -/
  imports : Std.HashMap (Array String) (Std.HashMap String (Array String)) := {}
  /-- The dependencies of the package by name. -/
  dependencies : Std.HashMap String String := {}
  deriving Inhabited

private structure Loader where
  inputs : Inputs := {}
  packages : Array Package := #[]
  /-- By label, the packages from which a path can reach a module with
  macros or IO: the packages with such a module and the packages that depend
  on one of these. -/
  summaries : Std.HashMap String Summary := {}
  /-- The labels of the packages that provide macros or IO. -/
  libraries : Std.HashSet String := {}
  /-- The grammar of a loaded file depends on names that a later file can declare. -/
  undecided := false
  /-- The number of modules of each file of the package that is being loaded,
  in the order of the files. The module of the file is the last of them. -/
  blocks : Array Nat := #[]
  /-- By label, the packages on the longest chain of dependencies from this
  one on. A shared package counts on every chain that reaches it, and not only
  on the one that loads it (#828). -/
  heights : Std.HashMap String Nat := {}
  /-- The label by manifest, since two aliases can reach one package. -/
  labels : Std.HashMap FilePath String := {}
  /-- The manifest by label. Two packages of one name and version are an
  error, since the request could not tell them apart (#1046). -/
  manifests : Std.HashMap String FilePath := {}
  /-- The manifests whose dependencies are being loaded. -/
  active : Array FilePath := #[]
  remaining : Nat := limits.modules
  listings : Std.HashMap FilePath (Std.HashSet FilePath) := {}

/-- The output that no input may be, if it exists. -/
private abbrev Load := ReaderT (Option Host.Files.Identity) (StateRefT Loader IO)

private def read (location : FilePath) (label : FilePath := location) : Load File := do
  let canonical ← Inputs.canonical location
  let inputs ← (← get).inputs.add (← readThe _) location canonical label
  modify fun l => { l with inputs }
  return inputs.last

private def accept (result : Except Diagnostic α) : Load α := do (← get).inputs.accept result

private inductive Existence where
  | missing
  | exact
  /-- The path resolves, but the disk spells a name in another case. -/
  | mismatch
  deriving BEq

private def listing (directory : FilePath) : Load (Std.HashSet FilePath) := do
  if let some names := (← get).listings[directory]? then return names
  let names := Std.HashSet.ofArray (← Host.entries directory)
  modify fun l => { l with listings := l.listings.insert directory names }
  return names

/-- Whether `base` holds a file with exactly these names on the way to it. A
file system that ignores case would else resolve `mod Math;` to `math.vast`, or
load one file for `mod a;` and `mod A;`. A directory `math.vast` is no source
file and leaves `math/mod.vast` the only candidate, and a file `math` rules out
only that one (#795, #830). -/
private def existence (base : FilePath) (names : List String) : Load Existence := do
  let some info ← Host.find? (names.foldl Host.join base) | return .missing
  if info.directory then return .missing
  let mut directory := base
  for name in names do
    unless (← listing directory).contains name.toUTF8 do return .mismatch
    directory := Host.join directory name
  return .exact

/-- The file of `mod name;`: `name.vast` or `name/mod.vast` beside the root
module of the package. -/
private def moduleFile (base : FilePath) (e : External) : Load FilePath := do
  let parents := e.path.pop.toList
  let flat := parents ++ [e.path.back! ++ ".vast"]
  let nested := e.path.toList ++ ["mod.vast"]
  let place := fun names => List.foldl Host.join base names
  let state := fun names => do
    try some <$> existence base names catch _ => Host.checkInterrupt; return none
  let input := fun message => return ← accept (.error ⟨"E_INPUT", message, e.span⟩)
  match ← state flat, ← state nested with
  | some .exact, some .exact =>
    input s!"ambiguous module: both {shown (place flat)} and {shown (place nested)} exist"
  | some .missing, some .missing =>
    input s!"module requires {shown (place flat)} or {shown (place nested)}"
  | some .exact, some _ => return place flat
  | some _, some .exact => return place nested
  | some f, some _ =>
    input s!"module path {shown (place (if f == .mismatch then flat else nested))} matches a file only case-insensitively; module names are case-sensitive"
  | _, _ => input "cannot inspect module candidates"

/-- A root of a package: its directory and the prefix of its files' labels. -/
private structure Place where
  directory : FilePath
  label : String

private def Place.contains (p : Place) (file : FilePath) : Bool :=
  let directory := if p.directory == "/".toUTF8 then p.directory else p.directory.push 47
  file.extract 0 directory.size == directory

private def Place.check (p : Place) (file : FilePath) : IO Unit := do
  unless file == p.directory || p.contains file do
    fail s!"E_INPUT: module file escapes package directory: {shown file}"
  unless Inputs.named file do
    fail s!"E_INPUT: module filename must have the .vast extension: {shown file}"

/-- One physical file and the files of its `mod name;` items, depth first in
the order of the source. `seen` holds the files on the way to this one. Each
file has the grammar that its own text selects. -/
private partial def modules (p : Place) (base file : FilePath) (path : Array String)
    (isPublic : Bool) (declaration : Option Span) (seen : Array Host.FileId)
    (found : Array Module) (names : Surface.Names) : Load (Array Module) := do
  if path.size > limits.moduleNesting then
    fail s!"E_LIMIT: module nesting exceeds {limits.moduleNesting}"
  let file ← Inputs.canonical file
  p.check file
  let info ← context (Host.stat file) fun _ => s!"E_INPUT: cannot inspect {shown file}"
  if seen.contains info.id then fail s!"E_CYCLE: cyclic module loading: {shown file}"
  let relative := file.extract (p.directory.size + (if p.directory == "/".toUTF8 then 0 else 1)) file.size
  let source ← read file (p.label.toUTF8 ++ relative)
  let choice := Surface.choose source.toSource names
  if choice == .depends then modify fun l => { l with undecided := true }
  let surface := choice != .indexed
  let parsed ← if surface then do
      let checked ← accept (Surface.read source (p.label ++ "Vastitas.toml") path)
      modify fun l => { l with inputs := l.inputs.setLast fun _ => checked }
      accept (Surface.parseShared limits checked names path isPublic declaration (← get).remaining)
    else accept (parseModule limits source.toSource path isPublic declaration (← get).remaining)
  modify fun l => { l with remaining := parsed.remaining, blocks := l.blocks.push parsed.modules.size }
  let mut found := found ++ parsed.modules
  for e in parsed.external do
    found ← modules p base (← moduleFile base e) e.path e.isPublic (some e.span)
      (seen.push info.id) found names
  return found

/-- A module of the package under way (`none`) or of a loaded package. -/
private abbrev Site := Option String × Array String

/-- The package under way and the loaded packages, by `Site`. -/
private def view (summaries : Std.HashMap String Summary) (own : Summary) : Option String → Option Summary
  | none => some own
  | some label => summaries[label]?

/-- Where a path of a file leads, as far as the modules tell. -/
private inductive Lead where
  | nowhere
  /-- A declaration of a module with macros or IO of a dependency. -/
  | dependency
  /-- The name `name` in the module `module` of the package of the file. -/
  | here (module : Array String) (name : String)

/-- The module where a path written in `place` starts, after `super`,
`package`, `self` or the name of a dependency, and the names that remain. -/
private def origin (packages : Option String → Option Summary) (place : Site) (path : Array String) :
    Option (Site × Array String) := do
  let head ← path[0]?
  if head == "super" then
    let supers := (path.takeWhile (· == "super")).size
    guard (supers ≤ place.2.size)
    return ((place.1, place.2.extract 0 (place.2.size - supers)), path.extract supers path.size)
  if head == "package" then return ((place.1, #[]), path.extract 1 path.size)
  if head == "self" then return (place, path.extract 1 path.size)
  if let some label := (packages place.1).bind (·.dependencies[head]?) then
    return ((some label, #[]), path.extract 1 path.size)
  return (place, path)

/-- Follow `names` from the module `start`. Each name is a module below the
place reached, or a `use` item of that module that names a module, in any
package. The last name can be a declaration: then the result holds it with
its module. With `whole` the last name is a module too. The state counts
the names still to read, over all the paths that the `use` items add, and
`depth` bounds the items inside items, so the work for one path is bounded. -/
private def walk (packages : Option String → Option Summary) :
    Nat → Site → Array String → Bool → StateM Nat (Option (Site × Option String))
  | 0, start, names, _ => pure (if names.isEmpty then some (start, none) else none)
  | depth + 1, start, names, whole => do
    let mut place := start
    for name in names, k in [:names.size] do
      if (← get) == 0 then return none
      modify (· - 1)
      let some summary := packages place.1 | return none
      if summary.modules.contains (place.2.push name) then
        place := (place.1, place.2.push name)
      else if k + 1 == names.size && !whole then return some (place, some name)
      else
        let some target := (summary.imports[place.2]?).bind (·[name]?) | return none
        let some (base, rest) := origin packages place target | return none
        let some (next, none) ← walk packages depth base rest true | return none
        place := next
    return some (place, none)

/-- Follow a path that the module `module` of the package under way writes:
`super`, `package` and `self`, the name of a dependency, the modules along
the path, and the `use` items that name a module, of the file and of the
modules on the way. A path that ends at a module names no declaration. -/
private def lead (packages : Option String → Option Summary) (module path : Array String) : Lead :=
  let found : StateM Nat Lead := do
    let some (base, rest) := origin packages (none, module) path | return .nowhere
    let some (place, some name) ← walk packages 8 base rest false | return .nowhere
    match place with
    | (none, reached) => return .here reached name
    | (some label, reached) =>
      let declared := ((packages (some label)).bind (·.tokens[reached]?)).map (·.contains name)
      return if declared.getD false then .dependency else .nowhere
  (found.run 64).1

/-- Whether a file of a unit without modules of its own names a declaration
of a module with macros or IO of a dependency. The files share their imports
and one grammar, so a file that only the ordinary grammar reads keeps them
all ordinary. -/
private def leadsOutside (summaries : Std.HashMap String Summary) (dependencies : Std.HashMap String String)
    (files : Array File) : Bool :=
  if !dependencies.any (fun _ label => summaries.contains label) ||
      files.any (Surface.ordinaryOnly ·.toSource) then false else
  let written := files.map (Surface.paths ·.toSource)
  let imports := written.foldl (init := {}) fun all w =>
    w.imports.fold (init := all) fun all name path => all.insertIfNew name path
  let own : Summary := { imports := (∅ : Std.HashMap _ _).insert #[] imports, dependencies }
  written.any fun w => w.written.any fun path =>
    lead (view summaries own) #[] path matches .dependency

/-- The files of a package choose their grammars one by one. A module of the
ordinary grammar cannot name a function, a macro or an import of a module with
macros or IO: the ordinary checker reads that module as empty. A file that
names one through a path therefore takes the token grammar too, and so on for
the files that name its declarations. Every other file stays ordinary, and
the modules with macros or IO call its functions as compiled code. `lead`
follows each path through the modules of the package and of its dependencies,
and through the `use` items that name a module.

A file with `while`, `loop`, a type `Fn<…>`, an inline module or a declaration
that is no function has no token form and stays ordinary. Each file is read
a fixed number of times, and each path once: a file that takes the token
grammar passes it on along the recorded uses.
Project the files already loaded by the ordinary module walk, without
reopening a path or allocating more module slots. -/
private def completeModules (owner : String) (start : Nat) (found : Array Module)
    (dependencies : Std.HashMap String String) (names : Surface.Names) : Load (Array Module) := do
  let files := (← get).inputs.files
  let blocks := (← get).blocks
  let summaries := (← get).summaries
  let current := files.extract start files.size
  unless current.any (·.surface.isSome) || dependencies.any (fun _ label => summaries.contains label) do
    return found
  unless blocks.size == current.size && blocks.foldl (· + ·) 0 == found.size && blocks.all (· > 0) do
    return ← accept (.error ⟨"E_INTERNAL", "the modules of a package do not match its files", found[0]!.span⟩)
  -- The module of each file is the last of its block.
  let last := Id.run do
    let mut ends := #[]
    let mut total := 0
    for n in blocks do
      total := total + n
      ends := ends.push (total - 1)
    return ends
  let written := current.map fun file => Surface.paths file.toSource
  let mut own : Summary := { modules := found.foldl (fun set m => set.insert m.path) {}, dependencies }
  let mut home : Std.HashMap (Array String) Nat := {}
  for i in [:current.size] do
    let module := found[last[i]!]!.path
    home := home.insert module i
    own := { own with imports := own.imports.insert module written[i]!.imports }
  let packages := view summaries own
  -- A function that the ordinary checker reads for sure is a function of an
  -- ordinary module to the other files.
  let mut exported ← current.mapM fun file => do
    let sure ← if file.surface.isSome then (·.sure) <$> accept (Surface.shared limits file names true)
      else pure {}
    return (Std.HashSet.ofArray (Surface.exported file.toSource sure) : Std.HashSet String)
  let mut tokens := current.map (·.surface.isSome)
  -- For each file, the files that name one of its declarations, each with
  -- the name.
  let mut users : Array (Array (Nat × String)) := Array.replicate current.size #[]
  let mut work : Array Nat := #[]
  for file in current, i in [:current.size] do
    if tokens[i]! then
      work := work.push i
      continue
    if blocks[i]! != 1 || Surface.ordinaryOnly file.toSource then continue
    let mut outside := false
    for path in written[i]!.written do
      match lead packages found[last[i]!]!.path path with
      | .dependency => outside := true
      | .here module name =>
        if let some j := home[module]? then
          if j != i && exported[j]!.contains name then users := users.modify j (·.push (i, name))
      | .nowhere => pure ()
    if outside then
      tokens := tokens.set! i true
      work := work.push i
  let mut next := 0
  for _ in [:current.size] do
    let some j := work[next]? | break
    next := next + 1
    -- A file of the ordinary grammar that is read as a file with macros or
    -- IO keeps the functions that the ordinary checker reads for sure.
    if current[j]!.surface.isNone then
      let checked ← accept (Surface.read current[j]! owner found[last[j]!]!.path)
      let sure ← (·.sure) <$> accept (Surface.shared limits checked names true)
      exported := exported.set! j (Std.HashSet.ofArray (Surface.exported checked.toSource sure))
    for (i, name) in users[j]! do
      unless exported[j]!.contains name do continue
      unless tokens[i]! do
        tokens := tokens.set! i true
        work := work.push i
  let mut projected := found
  let mut updated := files
  let mut summary := own
  for file in current, i in [:current.size] do
    unless tokens[i]! do continue
    let m := found[last[i]!]!
    summary := { summary with tokens := summary.tokens.insert m.path exported[i]! }
    if file.surface.isSome then continue
    let checked ← accept (Surface.read file owner m.path)
    let decl := if m.path.isEmpty then none else some m.span
    let parsed ← accept <| Surface.parseShared limits checked names m.path m.isPublic decl limits.modules
    projected := projected.set! last[i]! parsed.modules[0]!
    updated := updated.set! (start + i) checked
  modify fun l => { l with
    inputs := { l.inputs with files := updated }
    summaries := l.summaries.insert owner summary }
  return projected

private def identifier (name : String) : Bool :=
  name.all (fun c => c.isAlphanum || c == '_') && !name.isEmpty && !name.front.isDigit

private def manifestName := "Vastitas.toml"

/-- Resolve a path of a manifest against the directory of the manifest. -/
private def relativeTo (directory : FilePath) (path : String) : FilePath :=
  if path.startsWith "/" then path.toUTF8 else Host.join directory path

/-- What the dependencies of a package say about the grammar of its files. -/
private def Loader.names (l : Loader) (dependencies : Array (String × String)) : Surface.Names :=
  { dependencies := .ofList (dependencies.map fun (alias, target) =>
      (alias, l.libraries.contains target)).toList
    own := none, shared := false }

/-- Load one package after its dependencies, and return its label. -/
private partial def package (manifest : FilePath) : Load String := do
  let manifest ← Inputs.canonical manifest
  if (String.fromUTF8? manifest).isNone then fail "E_INPUT: manifest path must be UTF-8"
  if (← get).active.contains manifest then
    fail s!"E_CYCLE: cyclic package dependency at {shown manifest}"
  let known := (← get).labels[manifest]?
  let heights := (← get).heights
  let height := (known.bind (heights[·]?)).getD 1
  if (← get).active.size + height > limits.packageNesting then
    fail s!"E_LIMIT: package dependency nesting exceeds {limits.packageNesting}"
  if let some label := known then return label
  modify fun l => { l with active := l.active.push manifest }
  let file ← read manifest
  let refuse := fun {α} message => (fail s!"{shown manifest}: {message}" : IO α)
  let m ← match Manifest.parse file.text with
    | .ok m => pure m
    | .error e => refuse s!"E_MANIFEST: {e}"
  let source := m.label ++ manifestName
  if let some other := (← get).manifests[source]? then
    refuse s!"E_DUPLICATE: package {m.name} {m.version} is also loaded from {shown other}"
  modify fun l => { l with
    manifests := l.manifests.insert source manifest
    inputs := l.inputs.setLast fun f => { f with
      path := source.toUTF8
      roles := Manifest.spans f.text f.offset m.roles } }
  let place : Place := ⟨Host.parent manifest, m.label⟩
  let root := relativeTo place.directory m.root
  let root ← try Inputs.canonical root catch e =>
    -- The one generated root: `stdlib/Vastitas.toml` of a checkout.
    if m.name == "vastitas_std" && m.root.startsWith "target/package/" then
      fail s!"{e}; help: this module of the standard library is generated; run \
        `python3 scripts/build_stdlib_package.py` in the checkout that holds {shown place.directory}"
    throw e
  place.check root
  let mut dependencies := #[]
  let mut height := 0
  for (alias, path) in m.dependencies do
    unless identifier alias do
      refuse "E_MANIFEST: dependency alias must be an ASCII identifier"
    if reserved alias || ["mod", "use", "pub", "self", "super", "package"].contains alias then
      refuse s!"E_MANIFEST: dependency alias '{alias}' is reserved"
    let target ← package (Host.join (relativeTo place.directory path) manifestName)
    dependencies := dependencies.push (alias, target)
    height := max height ((← get).heights.getD target 0)
  let before := { ← get with undecided := false, blocks := #[] }
  set before
  let start := before.inputs.files.size
  let names := before.names dependencies
  let walk := modules place (Host.parent root) root #[] true none #[] #[]
  let mut found ← walk names
  -- A module can use a name before the walk reaches its declaration. Load the
  -- package once more when it declares a name of the IO grammar itself.
  let mut decided := names
  if (← get).undecided then
    let own := ((← get).inputs.files.extract start).flatMap (Surface.declared ·.toSource)
    unless own.isEmpty do
      set before
      decided := { names with own := some (.pure (.ofArray own)) }
      found ← walk decided
  let modules ← completeModules source start found (.ofList dependencies.toList) decided
  let files := (← get).inputs.files
  if ["vastitas_monad", "vastitas_std"].contains m.name || (files.extract start).any (·.surface.isSome) then
    modify fun l => {l with libraries := l.libraries.insert source}
  let package := { source, name := m.name, version := m.version, edition, dependencies, modules,
                   geometry := m.geometry }
  modify fun l => { l with
    heights := l.heights.insert source (height + 1)
    labels := l.labels.insert manifest source
    packages := l.packages.push package
    active := l.active.pop }
  return source

/-! ### References between modules -/

private structure Scope where
  package : Nat
  path : Array String
  deriving BEq, Hashable, Inhabited

private structure Members where
  /-- The path of each name that `use` binds, of the first one as in the kernel. -/
  imports : Std.HashMap String (Array String) := {}
  singletons : Std.HashSet String := {}

private structure Graph where
  /-- The dependencies of each package, by alias. -/
  dependencies : Array (Std.HashMap String String)
  indices : Std.HashMap String Nat
  members : Std.HashMap Scope Members

/-- A scalar function without a header. An `apply`, a grant or a method can
edit it like a family. -/
private def Function.singleton (f : Function) : Bool :=
  f.name != "main" && f.entry == .direct && f.binders.isEmpty && f.observations.isEmpty &&
    (checkSignature f.params f.result f.span fixedWidth).isOk

private def graph (packages : Array Package) : Graph := Id.run do
  let mut indices := {}
  let mut members := {}
  for p in packages, i in [:packages.size] do
    indices := indices.insert p.source i
    for m in p.modules do
      -- Two modules of one path are an error of the kernel. Here they are one scope.
      members := members.alter ⟨i, m.path⟩ fun earlier => Id.run do
        let mut own := earlier.getD {}
        for i in m.imports do own := { own with imports := own.imports.insertIfNew i.name i.path }
        for f in m.functions do
          -- The table of a module with macros or IO holds functions alone, so
          -- no declaration edits one of them as a family.
          if !m.tokens && Function.singleton f then own := { own with singletons := own.singletons.insert f.name }
        return some own
  return ⟨packages.map fun p => .ofList p.dependencies.toList, indices, members⟩

/-- Take the root prefix or the alias of a dependency off a path. -/
private def Graph.base (g : Graph) (scope : Scope) (path : List String) :
    Option (Scope × List String) := do
  let first :: rest := path | none
  if first == "package" && !rest.isEmpty then return (⟨scope.package, #[]⟩, rest)
  if first == "self" then return (scope, rest)
  if first == "super" then
    let supers := (path.takeWhile (· == "super")).length
    guard (supers ≤ scope.path.size)
    return (⟨scope.package, scope.path.extract 0 (scope.path.size - supers)⟩, path.drop supers)
  match g.dependencies[scope.package]!.get? first with
  | some target => return (⟨← g.indices[target]?, #[]⟩, rest)
  | none => return (scope, path)

/-- An import of a scope, by the name that it binds. -/
private abbrev Alias := Scope × String

/-- The module or singleton that `path` names from `scope`. Each import is
followed in the scope that declares it, and at most once for all paths: an
import that is still open or that failed has no target. -/
private partial def Graph.resolve (g : Graph) (scope : Scope) (path : Array String) :
    OptionT (StateM (Std.HashMap Alias (Option Scope))) Scope := do
  let mut (here, rest) ← liftOption (g.base scope path.toList)
  let mut open_ : Array (Alias × List String) := #[]
  repeat
    match rest with
    | [] =>
      let some (name, after) := open_.back? | return here
      modify (·.insert name (some here))
      open_ := open_.pop
      rest := after
    | name :: after =>
      let own := g.members[here]?
      let inner := { here with path := here.path.push name }
      if own.any (·.singletons.contains name) || g.members.contains inner then
        here := inner
        rest := after
      else
        let target ← liftOption (own.bind (·.imports[name]?))
        match (← get)[((here, name) : Alias)]? with
        | some known =>
          here ← liftOption known
          rest := after
        | none =>
          modify (·.insert (here, name) none)
          open_ := open_.push ((here, name), after)
          (here, rest) ← liftOption (g.base here target.toList)
  failure

/-- The families that the declarations of a module edit. -/
private def targets (m : Module) : Array (Array String) :=
  let named := fun name : String => (name.splitOn "::").toArray
  (m.grants ++ m.delegations ++ m.transfers).map (·.target) ++ m.contributions.map (·.target) ++
    m.methods.map (named ·.name) ++ m.contracts.map (named ·.name)

/-- Check the names that need the whole graph, and present each singleton that
another declaration edits as a family. The kernel resolves every reference
again and alone decides over visibility and authority. -/
private def prepare (packages : Array Package) : Except Diagnostic (Array Package) := do
  let g := graph packages
  let mut resolved := {}
  let mut edited : Std.HashSet Alias := {}
  for p in packages, i in [:packages.size] do
    for m in p.modules do
      for use in m.imports do
        let some place := use.deferred | continue
        let (target, next) := (g.resolve ⟨i, m.path⟩ use.path).run.run resolved
        resolved := next
        -- A module may not take the name of a compatibility spelling (#759).
        if target.any g.members.contains then Parser.checkBinding use.name place
      for path in targets m do
        let (target, next) := (g.resolve ⟨i, m.path⟩ path).run.run resolved
        resolved := next
        let some target := target | continue
        let some name := target.path.back? | continue
        let scope := { target with path := target.path.pop }
        if g.members[scope]?.any (·.singletons.contains name) then
          edited := edited.insert (scope, name)
  if edited.isEmpty then return packages
  return packages.mapIdx fun i p => { p with modules := p.modules.map fun m =>
    let isEdited := fun f : Function => edited.contains (⟨i, m.path⟩, f.name)
    let families := m.functions.filter isEdited
    { m with
      functions := m.functions.filter (!isEdited ·)
      generics := m.generics ++ families.map fun f => f.toSignature.header f.isPublic
      methods := m.methods ++ families } }

private def maxValueBlocks := 4096

/-- The limits and rules of a whole program. -/
private def check (packages : Array Package) (root : String) : Except Diagnostic Unit := do
  -- Ordinary output is confined to the root entry. Dependencies can
  -- provide callbacks, whose stream effects are checked at their definition.
  for p in packages do
    if p.source != root then
      for m in p.modules do
        for f in m.functions do
          if f.entry != .direct && f.name == "main" then
            throw ⟨"E_MAIN", "a dependency cannot provide the StdIO entry", f.span⟩
          if f.entry != .direct then continue
          if let some o := f.observations[0]? then
            throw (Parser.macroError (if o.label.isSome then "show" else "println") o.span)
  -- The kernel refuses more blocks too, but without a place in the source.
  let mut blocks := 0
  for p in packages do
    for m in p.modules do
      for r in m.resources do
        blocks := blocks + r.values
        if blocks > maxValueBlocks then
          throw ⟨"E_RESOURCE_LIMIT", s!"the resource functions of the program exceed the limit of {maxValueBlocks} `value` blocks", r.span⟩

/-- The packages of a program, its root last, and the files that they read. -/
def load (manifest : FilePath) (output : Option Host.Files.Identity) : IO (Inputs × Array Package) := do
  -- Only the user's path can have another name: each dependency adds its own.
  unless Host.fileName manifest == manifestName.toUTF8 do
    fail s!"E_INPUT: package manifest must be named {manifestName}"
  let (root, l) ← ((package manifest).run output).run {}
  let packages ← l.inputs.accept do
    let packages ← prepare l.packages
    check packages root
    return packages
  return (l.inputs, packages)

/-- A dependency-bearing flat application has a virtual manifest. Without macros
and IO its files are the root module of an ordinary package. Otherwise each
physical input is an external module of a virtual root. The kernel checks both
generated files, then gives the entry and the libraries one flat scope. -/
def appLabel := "vastitas_application@0.0.0/"

private def virtualFile (label text : String) : Load Unit := do
  let inputs := (← get).inputs
  let bytes := inputs.bytes + text.utf8ByteSize
  if inputs.files.size ≥ 8192 || bytes > limits.bytes then fail "E_LIMIT: too many source inputs"
  let file : File := { path := label.toUTF8, text, offset := inputs.bytes + inputs.files.size,
                       location := label.toUTF8, canonical := .empty, id := default, synthetic := true }
  modify fun l => { l with inputs := { files := inputs.files.push file, bytes } }

private def loadFlat (paths deps : Array FilePath) : Load (Array Package) := do
  if paths.size + 1 > limits.modules then fail "E_LIMIT: too many flat libraries"
  let mut aliases : Std.HashSet String := {}
  let mut named := #[]
  let mut header := "[package]\nname = \"vastitas_application\"\nversion = \"0.0.0\"\nedition = \"2026\"\nroot = \"entry.vast\"\n[dependencies]\n"
  for spec in deps do
    let some text := String.fromUTF8? spec | fail "E_USAGE: --dep expects a UTF-8 name=directory"
    let alias := (text.takeWhile (· != '=')).copy
    let path := (text.drop (alias.length + 1)).copy
    unless identifier alias && !reserved alias && !path.isEmpty &&
        !["mod", "use", "pub", "self", "super", "package"].contains alias do
      fail "E_USAGE: --dep expects a non-reserved name and directory as NAME=PATH"
    if aliases.contains alias then fail s!"E_DUPLICATE: duplicate dependency alias '{alias}'"
    aliases := aliases.insert alias
    named := named.push (alias, path)
    header := header ++ alias ++ " = { path = \"" ++ alias ++ "\" }\n"
  let source := appLabel ++ manifestName
  virtualFile source header
  let mut dependencies := #[]
  for (alias, path) in named do
    let target ← package (Host.join path.toUTF8 manifestName)
    dependencies := dependencies.push (alias, target)
  if (← get).manifests.contains source then fail "E_DUPLICATE: reserved flat application package"
  let before := (← get).inputs
  let mut files := #[]
  let mut seen : Std.HashSet FilePath := {}
  for path in paths, i in [:paths.size] do
    unless Inputs.named path do fail s!"E_INPUT: source filename must have the .vast extension: {shown path}"
    let canonical ← Inputs.canonical path
    if seen.contains canonical then fail s!"E_INPUT: source file supplied more than once: {shown path}"
    seen := seen.insert canonical
    files := files.push (← read path (appLabel ++ (if i == 0 then "entry" else s!"part{i}") ++ ".vast").toUTF8)
  let own := Thunk.mk fun _ => .ofArray (files.flatMap (Surface.declared ·.toSource))
  let names := { (← get).names dependencies with own := some own, shared := true }
  let outside := leadsOutside (← get).summaries (.ofList dependencies.toList) files
  let modules ← if outside || files.any (Surface.needed ·.toSource names) then do
      -- The generated root goes before the inputs, which keep their texts.
      modify fun l => { l with inputs := before }
      virtualFile (appLabel ++ "entry.vast") (String.join ((List.range paths.size).map (s!"mod part{·};\n")))
      let parsed ← accept (parseModule limits (← get).inputs.last.toSource #[] true none (← get).remaining)
      let mut modules := parsed.modules
      for file in files, child in parsed.external do
        let inputs := (← get).inputs
        let file := { file with offset := inputs.bytes + inputs.files.size, path := (appLabel ++ child.path.back! ++ ".vast").toUTF8 }
        modify fun l => { l with inputs := { files := inputs.files.push file, bytes := inputs.bytes + file.text.utf8ByteSize } }
        let checked ← accept (Surface.read file source child.path)
        modify fun l => { l with inputs := l.inputs.setLast fun _ => checked }
        -- The files share one scope and are modules of their own in the
        -- tables, so only a unit of one file gives functions to the
        -- ordinary grammar.
        if files.size == 1 then
          let part ← accept (Surface.parseShared limits checked names child.path false (some child.span)
            limits.modules (single := true))
          modules := modules.push part.modules[0]!
        else
          -- The checker of macros and IO reads every function. A loop of a
          -- function without them gets the error of this form of a program.
          discard <| accept (Surface.shared limits checked names true (parts := true))
          modules := modules.push { path := child.path, isPublic := false, span := child.span, tokens := true }
      pure modules
    else (·.modules) <$> accept (parseUnit limits (files.map (·.toSource)) (← get).remaining)
  let app : Package := { source, name := "vastitas_application", version := "0.0.0", edition, dependencies, modules }
  let packages ← accept (prepare ((← get).packages.push app))
  accept (check packages source)
  return packages

def flat (paths deps : Array FilePath) (output : Option Host.Files.Identity) :
    IO (Inputs × Array Package) := do
  let (packages, state) ← ((loadFlat paths deps).run output).run {}
  return (state.inputs, packages)

end Packages

/-- Whether the kernel adds the compatibility profile of the legacy geometry
(`Scheme`, `Point`, …) to the program. A program with an indexed declaration, a
resource function, an output statement or an edit by name has the legacy
geometry only from the export of a manifest. -/
def legacyGeometry (packages : Array Package) : Bool :=
  packages.all fun p => p.geometry.isNone && p.modules.all fun m =>
    m.grants.isEmpty && m.delegations.isEmpty && m.transfers.isEmpty && m.resources.isEmpty &&
      !m.usesIndexed && m.functions.all (·.observations.isEmpty)

end Vastitas.Frontend
