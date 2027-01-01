import VastitasKernel.Effects.Wire

set_option autoImplicit false

namespace VastitasKernel.Effects

inductive Target where
  | function (index : Nat)
  | macros (ds : Array Macro.Decl)
  | builtin (name : String)
  | module (scope : Scope)
  deriving Inhabited

structure Index where
  project : Project
  functions : Array Function := #[]
  entries : Std.HashMap String (Bool × Target) := {}
  imports : Std.HashMap String Use := {}
  main : Option Nat := none

namespace Index

/-- The name of a dependency of a package counts as a declaration of each
module of the package, as in the ordinary grammar. -/
private def free (project : Project) (n : Tok) : Check Unit :=
  requireAt (!project.dependencies.contains (n.scope.owner, n.text)) n.span
    s!"'{n.text}' is already the name of a dependency alias of this package" "E_DUPLICATE"

private def add (index : Index) (n : Tok) (visible : Bool) (target : Target) : Check Index := do
  free index.project n
  let key := n.scope.key n.text
  let mut target := target
  if let some (previous, original) := index.entries[key]? then
    match original, target with
    | .macros ds, .macros more =>
      requireAt (previous == visible) n.span "macro declarations disagree on visibility" "E_VISIBILITY"
      target := .macros (ds ++ more)
    | _, _ => throw (problem "E_DUPLICATE" s!"duplicate definition '{n.text}'" n.span)
  if index.imports.contains key || index.project.publicModules.contains
      { n.scope with path := n.scope.path ++ [n.text] } then
    throw (problem "E_DUPLICATE" s!"name '{n.text}' already bound" n.span)
  -- A function of the ordinary table of the module has the name already,
  -- with a signature that this index cannot hold.
  if index.project.unavailable.contains key then
    throw (problem "E_DUPLICATE" s!"duplicate definition '{n.text}'" n.span)
  return { index with entries := index.entries.insert key (visible, target) }

private def collect (project : Project) : Check Index := do
  -- Count declarations, including every overload, before building groups.
  -- A repeated name must not buy an unbounded candidate array.
  let mut declarations := 0
  for src in project.sources do
    declarations := declarations + src.imports.size + src.functions.size + src.macros.size
    requireAt (declarations ≤ Limits.bodyChecking) {}
      "too many declarations in the effects unit" "E_LIMIT"
  let mut index : Index := {project}
  for source in project.sources do
    if source.ordinary then
      -- The ordinary checker has validated the names of this module. Its
      -- rules differ where a name is no function, so a name that this index
      -- cannot hold is left out, and its use from here finds nothing.
      for u in source.imports do
        let key := u.name.scope.key u.name.text
        unless index.imports.contains key || index.entries.contains key ||
            project.publicModules.contains { source.scope with path := source.scope.path ++ [u.name.text] } do
          index := { index with imports := index.imports.insert key u }
      for f in source.functions do
        let key := f.name.scope.key f.name.text
        unless index.imports.contains key || index.entries.contains key ||
            project.publicModules.contains { source.scope with path := source.scope.path ++ [f.name.text] } do
          index := { index with
            entries := index.entries.insert key (f.isPublic, .function index.functions.size)
            functions := index.functions.push f }
      continue
    for u in source.imports do
      let key := u.name.scope.key u.name.text
      free project u.name
      requireAt (!index.imports.contains key && !index.entries.contains key &&
        !project.unavailable.contains key &&
        !project.publicModules.contains { source.scope with path := source.scope.path ++ [u.name.text] })
        u.name.span s!"duplicate import '{u.name.text}'" "E_DUPLICATE"
      index := { index with imports := index.imports.insert key u }
    for f in source.functions do
      let i := index.functions.size
      index ← index.add f.name f.isPublic (.function i)
      if f.name.text == "main" && f.name.scope == ⟨project.root, []⟩ then
        requireAt (f.params.isEmpty && (f.result == .int || f.result == .action .int))
          f.name.span "expected main() -> Int or main() -> StdIO<Int>" "E_MAIN"
        requireAt (!f.contract.fs) f.name.span "run file effects inside a StdIO action" "E_EFFECT"
        index := { index with main := some i }
      index := { index with functions := index.functions.push f }
    for d in source.macros do
      requireAt (d.name.text != "stringify") d.name.span "stringify is a language macro" "E_RESERVED"
      index ← index.add d.name d.isPublic (.macros #[d])
  return index

private def access (owner caller : Scope) (visible : Bool) : Bool :=
  visible || (owner.owner == caller.owner && owner.path.isPrefixOf caller.path)

private def provides (idx : Index) (s : Scope) (name : String) (args : Array Ty) (result : Ty) : Bool := Id.run do
  let some (true, .function i) := idx.entries[s.key name]? | return false
  let some f := idx.functions[i]? | return false
  return f.name.scope == s && f.params.map (·.ty) == args && f.result == result

/-- An empty module with the right spelling does not supply a library.
The ordinary wrapper functions are resolved and checked with every body. -/
private def streams (idx : Index) (s : Scope) : Bool :=
  idx.project.packages[s.owner]? == some "vastitas_monad" && s.path == ["io"] &&
  idx.project.publicModules[s]? == some true &&
  idx.provides s "read_token" #[.stream .input] (.result .token .ioError) &&
  idx.provides s "flush" #[.stream .output] (.result .unit .ioError)

private def fileModule (idx : Index) (s : Scope) : Bool :=
  s.path == ["fs"] && idx.streams ⟨s.owner, ["io"]⟩ &&
  idx.project.publicModules[s]? == some true &&
  idx.provides s "read" #[.path] (.result (.vec .u8) .ioError) &&
  idx.provides s "write" #[.path, .bytes] (.result .unit .ioError)

private def standard (idx : Index) (s : Scope) (name : String) : Option Target := do
  let library ← idx.project.packages[s.owner]?
  guard (idx.project.publicModules[s]? == some true)
  if library == "vastitas_monad" then
    if s.path == ["io"] then guard (idx.streams s)
    if s.path == ["fs"] then guard (idx.fileModule s)
    if s.path == ["error"] then guard (idx.provides s "exit_status" #[.result .int .ioError] (.action .int))
  if library == "vastitas_std" then
    let utf := Scope.mk s.owner ["utf8"]
    guard (idx.provides utf "is_scalar" #[.int] .bool)
  let allowed := match library, s.path with
    | "vastitas_monad", ["io"] =>
      ["read", "read_vec", "pure", "bind", "StdIO", "StdIn", "StdOut",
       "StdErr", "IOError", "ErrorKind", "from_fn", "Read", "Write", "Seek", "SeekFrom",
       "BufRead", "BufReader", "BufWriter", "IntoInnerError", "copy"]
    | "vastitas_monad", ["fs"] => ["File", "OpenOptions"]
    | "vastitas_monad", ["error"] => ["recover", "unwrap_or", "Result"]
    | "vastitas_std", ["path"] => ["Path", "PathBuf"]
    | "vastitas_std", ["ffi"] => ["OsStr", "OsString"]
    | "vastitas_std", ["os", "unix", "ffi"] => ["OsStrExt", "OsStringExt"]
    | "vastitas_std", ["utf8"] => ["byte_len", "scalar_len", "is_boundary", "slice", "from_bytes",
      "as_bytes", "UTF8Error", "String"]
    | _, _ => []
  guard (allowed.contains name)
  return .builtin name

private def unknown (t : Tok) : Diagnostic := problem "E_NAME" s!"unknown name '{t.text}'" t.span

/-- An ordinary module can declare what a macro and IO module cannot use: a
function with another kind of signature, or a declaration that is no
function. Show that declaration. -/
private def missing (idx : Index) (scope : Scope) (name : String) (t : Tok) : Diagnostic :=
  match idx.project.unavailable[scope.key name]? with
  | none => unknown t
  | some why => { problem "E_NAME" s!"'{t.text}' is not available in a function with macros or IO" t.span with
      notes := [why] }

private def missingDependency (t : Tok) (name : String) : Diagnostic :=
  let path := if name == "std" then "./stdlib" else "./monad"
  problem "E_NAME" s!"unknown name '{t.text}'; declare '{name}' in the manifest or use --dep {name}={path}" t.span

/-- Imports retain the definition's scope. A mark in a quote starts lookup
there, even when the invocation happens in another package. -/
private def lookup (idx : Index) (t : Tok) (allowDefault : Bool) : Check (Option (Bool × Target)) := do
  let mut scope := t.scope
  let mut parts := (t.text.splitOn "::").toArray
  let first := parts[0]?.getD ""
  if first == "super" then
    let supers := parts.findIdx (· != "super")
    let depth := scope.path.length
    requireAt (supers ≤ depth) t.span "super has no parent at the package root" "E_NAME"
    scope := { scope with path := scope.path.take (depth - supers) }
    parts := parts.extract supers parts.size
  else if first == "package" || first == "self" then
    if first == "package" then scope := { scope with path := [] }
    parts := parts.extract 1 parts.size
  else if parts.size > 1 then
    if let some dep := idx.project.dependencies[(scope.owner, first)]? then
      scope := ⟨dep, []⟩
      parts := parts.extract 1 parts.size
  -- `self` and `super` also name their module alone, as in `use super as up;`.
  if parts.isEmpty && !allowDefault && first != "package" then
    return some (idx.project.publicModules[scope]? == some true, .module scope)
  if parts.isEmpty then throw (unknown t)
  for name in parts, i in [:parts.size] do
    let key := scope.key name
    let child := { scope with path := scope.path ++ [name] }
    if idx.imports.contains key && !idx.entries.contains key then return none
    let (visible, target) ← if let some item := idx.entries[key]? then pure item
      else if let some pub := idx.project.publicModules[child]? then pure (pub, Target.module child)
      -- A declaration of the ordinary tables that this index cannot hold
      -- shadows no default name: its use here is an error with its place.
      else if idx.project.unavailable.contains key then throw (idx.missing scope name t)
      else if let some builtin := idx.standard scope name then pure (true, builtin)
      else if allowDefault && parts.size == 1 && name == t.text then do
        if ["pure", "bind", "int", "pair", "pair_first", "pair_second", "Ok", "Err", "Some", "None",
            "f32_of_int", "f64_of_int", "floor_int", "complex", "real_part", "imag_part",
            "get", "len"].contains name then pure (true, Target.builtin name)
        else
          let some dep := idx.project.dependencies[(t.scope.owner, "monad")]?
            | if ["show", "println", "read", "read_vec", "read_token", "next_token",
                  "read_token_into", "next_token_into", "flush"].contains name then
                throw (missingDependency t "monad")
              else throw (unknown t)
          if ["show", "println"].contains name then
            throw (problem "E_NAME" s!"import this macro with use monad::io::{name};" t.span)
          let io := Scope.mk dep ["io"]
          unless idx.streams io do throw (unknown t)
          if ["read_token", "next_token", "read_token_into", "next_token_into", "flush"].contains name then
            let some (true, target) := idx.entries[io.key name]? | throw (unknown t)
            pure (true, target)
          else
            let some builtin := idx.standard io name | throw (unknown t)
            pure (true, builtin)
      else if i == 0 && parts.size > 1 && first == name && ["monad", "std"].contains name &&
          !idx.project.dependencies.contains (t.scope.owner, name) then
        throw (missingDependency t name)
      -- An import can name a whole dependency, as in `use tools as t;`.
      else if let (false, true, some dep) :=
          (allowDefault, t.text == name, idx.project.dependencies[(t.scope.owner, name)]?) then
        pure (true, Target.module ⟨dep, []⟩)
      else throw (idx.missing scope name t)
    requireAt (access scope t.scope visible) t.span s!"'{name}' is private" "E_VISIBILITY"
    if i+1 == parts.size then return some (visible, target)
    if let .builtin ty := target then
      if i+2 == parts.size && ["Path","PathBuf","OsStr","OsString","File","OpenOptions",
          "SeekFrom","BufReader","BufWriter"].contains ty then
        return some (visible, .builtin (ty ++ "::" ++ parts[i+1]!))
    let .module next := target | throw (unknown t)
    scope := next
  throw (unknown t)

def nativeProfile (idx : Index) (site : Tok) : Check Unit := do
  let fail := problem "E_TYPE" "float NativeFast requires the public monad::float::native_fast profile" site.span
  let some (_, .module scope) ← idx.lookup {site with text := "float"} false | throw fail
  unless idx.project.profiles.contains scope && idx.project.publicModules[scope]? == some true do throw fail

def resolve (idx : Index) (t : Tok) : Check Target := do
  -- Only a macro defined in the public stream module can lower its private
  -- helpers. Splices and ordinary identifiers keep their own origin.
  if idx.fileModule t.scope &&
      ["_fs_read", "_fs_read_to_string", "_fs_write"].contains t.text then
    return .builtin t.text
  if idx.streams t.scope then
    if t.mark != 0 && t.text == "_show" then return .builtin "@show"
    if t.mark != 0 && t.text == "_println" then return .builtin "@println"
    if ["_read_token", "_next_token", "_read_token_into", "_next_token_into", "_flush"].contains t.text then
      return .builtin (t.text.drop 1).copy
  if ["Vec::new","Vec::with_capacity"].contains t.text then return .builtin t.text
  if ["StdIO::pure", "StdIO::bind", "StdIO::from_fn", "String::new"].contains t.text then
    return .builtin ((t.text.splitOn "::").getLast?.getD "")
  if ["Result::Ok", "Result::Err", "Option::None", "Option::Some"].contains t.text then
    return .builtin ((t.text.splitOn "::").getLast?.getD "")
  if t.text.startsWith "IOError::" then return .builtin t.text
  -- Only an import of an ordinary module can still be open here: one behind
  -- more imports than `build` follows.
  let some (_, target) ← idx.lookup t true
    | throw (problem "E_CYCLE" "cyclic or overlong import chain" t.span)
  return target

/-- Resolve one layer at a time. Each pass visits a subset of the original
paths, with no recursive alias substitution. A diamond of re-exports costs
at most typeNesting scans, independent of the number of paths to a name. -/
def build (project : Project) : Check Index := do
  -- Whether the declaration behind `target` is public. `visible` is the
  -- visibility of the name that led to it. A `pub use` must pass on a public
  -- declaration, and the path to it may go through private imports and
  -- modules that the module can see.
  let declared := fun (index : Index) (target : Target) (visible : Bool) => match target with
    | .function i => (index.functions[i]?.map (·.isPublic)).getD visible
    | .macros ds => (ds[0]?.map (·.isPublic)).getD visible
    | .module scope => project.publicModules[scope]? == some true
    | .builtin _ => visible
  let mut index ← collect project
  let ordinary : Std.HashSet Scope := project.sources.foldl (init := {}) fun set src =>
    if src.ordinary then set.insert src.scope else set
  let mut pending := project.sources.flatMap fun src =>
    src.imports.filter fun u => index.imports.contains (u.name.scope.key u.name.text)
  for _ in [:Limits.typeNesting] do
    if pending.isEmpty then return index
    let mut ready := #[]
    let mut rest := #[]
    let mut dropped := false
    for u in pending do
      let key := u.name.scope.key u.name.text
      let own := !ordinary.contains u.name.scope
      match index.lookup u.target false with
      | .error e =>
        -- The ordinary checker resolved the imports of its modules. One whose
        -- target this index cannot hold names nothing here. The same holds
        -- for an import of a module with macros or IO that the ordinary
        -- checker reads too: the ordinary functions of the module can use
        -- its target, and a use from here is an error with the place of the
        -- target. Only the error for such a target has a note.
        match own, u.shared, e.notes with
        | true, true, [why] =>
          index := { index with project := { index.project with
            unavailable := index.project.unavailable.insert key why } }
        | true, _, _ => throw e
        | false, _, _ => pure ()
        index := { index with imports := index.imports.erase key }
        dropped := true
      | .ok none => rest := rest.push u
      | .ok (some (visible, target)) =>
        let reserved := match target with
          | .macros _ => u.name.text == "stringify"
          | _ => false
        let exported := !u.isPublic || declared index target visible
        if own then
          requireAt exported u.name.span "cannot re-export a private name" "E_VISIBILITY"
          requireAt (!reserved) u.name.span "stringify is a language macro" "E_RESERVED"
          ready := ready.push (key, (u.isPublic, target))
        else if exported && !reserved then
          ready := ready.push (key, (u.isPublic, target))
        else
          index := { index with imports := index.imports.erase key }
          dropped := true
    pending := rest
    -- A dropped import is progress: an import that leads to it is dropped in
    -- the next pass.
    if ready.isEmpty && !dropped then break
    for (key, item) in ready do
      index := { index with entries := index.entries.insert key item }
  -- An import of an ordinary module that is still pending stays open. The
  -- ordinary checker has refused a cycle, so it is behind more imports than
  -- this loop follows, and a path through it reports that.
  if let some u := pending.find? fun u => !ordinary.contains u.name.scope then
    throw (problem "E_CYCLE" "cyclic or overlong import chain" u.target.span)
  return index

/-- The operations that both routes have under one name. -/
private def bothRoutes : List String :=
  ["int", "pair", "pair_first", "pair_second", "f32_of_int", "f64_of_int", "floor_int",
   "complex", "real_part", "imag_part"]

private def route (idx : Index) (shared : List String) : Target → Named
  | .macros _ => .token
  | .builtin name =>
    if shared.contains name then .other
    -- The ordinary checker has the constructors of an IO error too.
    else if ["Some", "None", "Ok", "Err", "len", "get"].contains name || name.startsWith "IOError::" then .option
    else .token
  | .function i => match idx.functions[i]? with
    | some f => if f.external then .function f.name.span.start else .token
    | none => .other
  | .module _ => .other

/-- What a path that a function of the ordinary tables uses means here. A
path that this index cannot follow means nothing here: the ordinary checker
reads it. -/
def named (idx : Index) (t : Tok) : Named :=
  match idx.resolve t with
  | .ok target => idx.route bothRoutes target
  | .error e => match e.code, e.notes with
    | "E_NAME", [why] => .unavailable why.span.start
    | _, _ => .other

/-- What has the name of a binding of a function of the ordinary tables: a
declaration or an import of its scope. A binding of a function that this
checker reads cannot have such a name either. -/
def bound (idx : Index) (t : Tok) : Named :=
  match idx.entries[t.scope.key t.text]?, idx.project.unavailable[t.scope.key t.text]? with
  | some (_, target), _ => idx.route [] target
  | none, some why => .unavailable why.span.start
  | none, none => .other

end Index
end VastitasKernel.Effects

namespace VastitasKernel.ResourceSource.Wire

/-- The token files of a request and what the ordinary checker reads of
them, with the index of the declarations for the choice of each function. -/
def surface (j : Lean.Json) : Effects.Check SurfaceInput :=
  surfaceWith (fun project => do
    let index ← Effects.Index.build project
    return ⟨index.named, index.bound⟩) j

end VastitasKernel.ResourceSource.Wire
