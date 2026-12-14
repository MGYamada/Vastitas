import VastitasKernel.IndexedBodyProtocol
import VastitasKernel.EnvelopeProtocol

/-! The untrusted module and package envelope of a request, before the actual
combined declaration/authority/dispatch/Fn/Core check (`ResourceProtocol`
decodes the request). No checked IDs are deserialized. -/
namespace VastitasKernel.Indexed.Wire
open Lean JsonDecode

/-- A module of the package envelope, with its indexed declarations and its
function, method and contribution bodies, where `functions` decodes the rows
of the module's functions. -/
def moduleWith (functions : List Json → Except String (List FunctionSource.Function))
    (j : Json) : Except String DispatchSource.Module := do
  fields j ["path", "public", "span", "imports", "functions", "generics", "methods",
    "abstract_types", "subtypes", "abstract_methods", "grants", "contributions",
    "assembly", "delegations", "transfers", "indexed_declarations"]
  let entries := (← j.getObj?).toArray.toList.filter fun (key, _) =>
    !["indexed_declarations", "functions", "methods", "contributions"].contains key
  let metadata := Json.mkObj (entries ++ [
    ("functions", toJson ([] : List Json)), ("methods", toJson ([] : List Json)),
    ("contributions", toJson ([] : List Json))])
  return {
    module := ← decodeModuleEnvelope metadata,
    declarations := ← (← optionalArray j "indexed_declarations").mapM declaration,
    functions := ← functions (← array j "functions"),
    methods := ← (← array j "methods").mapM method,
    contributions := ← (← optionalArray j "contributions").mapM contribution }

/-- A module of the package envelope, with each function row decoded by `function`. -/
def module (j : Json) : Except String DispatchSource.Module :=
  moduleWith (·.mapM function) j

/-- Two function decoders that agree on a module's function rows decode the
module alike. Certificates decode the rows of large modules in separate
declarations and substitute the values (#1061). -/
theorem moduleWith_congr {F G : List Json → Except String (List FunctionSource.Function)} {j : Json}
    (agree : ∀ rows, array j "functions" = .ok rows → F rows = G rows) :
    moduleWith F j = moduleWith G j := by
  unfold moduleWith
  cases found : array j "functions" with
  | error e => simp [bind, Except.bind]
  | ok rows => simp [bind, Except.bind, agree rows found]

/-- A setting of a `geometry_compat` export. The wire spells the slot of the
operation `dim` as `dim` (#778); it is the setting's `dimension`. -/
def geometrySetting (j : Json) : Except String (GeometrySetting Source.Path) := do
  fields j ["domain", "marker", "base_object", "affine", "base", "origin", "identity", "dim"]
  let get (key : String) := do namedPath (← str j key) {}
  return ⟨← get "domain", ← get "marker", ← get "base_object", ← get "affine",
    ← get "base", ← get "origin", ← get "identity", ← get "dim"⟩

def geometryProfile (j : Json) : Except String (GeometryProfile Source.Path) := do
  fields j ["scheme", "smooth", "point", "morphism", "pointed", "compose", "apply"]
  let get (key : String) := do namedPath (← str j key) {}
  return ⟨← geometrySetting (← field j "scheme"), ← geometrySetting (← field j "smooth"),
    ← get "point", ← get "morphism", ← get "pointed", ← get "compose", ← get "apply"⟩

/-- Strict package fields shared by the pure and resource module decoders. -/
structure PackageMetadata where
  id : Namespace.PackageId
  dependencies : List Namespace.Dependency
  geometryCompat : Option (GeometryProfile Source.Path)

def packageMetadata (j : Json) : Except String PackageMetadata := do
  fields j ["source", "name", "version", "edition", "dependencies", "modules", "geometry_compat"]
  let edition ← (str j "edition").mapError fun error => s!"package edition: {error}"
  if edition != currentEdition then
    throw s!"package edition must be '{currentEdition}'"
  let dependencies ← (← array j "dependencies").mapM fun dep => do
    fields dep ["alias", "target"]
    return { alias := ← str dep "alias", target := ← str dep "target" : Namespace.Dependency }
  let geometryCompat ← match j.getObjVal? "geometry_compat" with
    | .error _ => pure none
    | .ok value => some <$> geometryProfile value
  return ⟨⟨← str j "source", ← str j "name", ← str j "version"⟩, dependencies, geometryCompat⟩

def package (j : Json) : Except String DispatchSource.Package := do
  let metadata ← packageMetadata j
  return ⟨metadata.id, metadata.dependencies, ← (← array j "modules").mapM module, metadata.geometryCompat⟩

end VastitasKernel.Indexed.Wire
