import cli.Frontend.Authority
import cli.Frontend.Families
import cli.Frontend.Indexed
import cli.Frontend.Resource

/-! The items of a package module. Imports, owners and visibility stay
unresolved: the independent kernel accepts them from the whole package graph. -/
namespace Vastitas.Frontend
namespace Parser

/-- Reserved spellings that can name actual indexed declarations, as in
`pub use super::Point;`. The kernel validates such imports. -/
private def indexedSpellings : List String :=
  ["Scheme", "CInfScheme", "Point", "Morphism", "Pointed", "RationalBase", "CInfReal",
   "Affine", "Base", "origin", "id", "compose", "apply", "dim"]

/-- A module may take the name of a geometric operation, as in `mod dim;`. Every
other declaration and binding may not. -/
private def geometricOperations : List String :=
  ["Affine", "Base", "origin", "id", "compose", "apply", "dim"]

private def reservedPackage (what : String) (span : Span) : Diagnostic :=
  ⟨"E_RESERVED", s!"`package` is reserved as a path prefix and cannot be {what}", span⟩

private def moduleName : Parser String := do
  if ← atToken "generic" then return (← advance).value
  let t ← identifier
  unless geometricOperations.contains t.value do ofExcept (checkBinding t.value t.span)
  -- The kernel refuses this name too, but only at the span of the module.
  if t.value == "package" then throw (reservedPackage "the name of a module" t.span)
  return t.value

/-- An implicit alias binds like `as`, except that a compatibility spelling can
still name an indexed declaration. The loader rejects such a `use` of a module
once every package is loaded. -/
private def useItem (isPublic : Bool) : Parser Import := do
  let start ← expect "use"
  let path := (← typePath).parts
  let last ← previous
  let mut name := path.back!
  let mut bound := last
  let mut deferred := none
  if ← consume "as" then
    let t ← bindingName
    name := t.value
    bound := t.span
  else if indexedSpellings.contains name then deferred := some last
  else ofExcept (checkBinding name last)
  -- The kernel prices every import first, so `use package;`, which names
  -- itself, would reach the user as a cycle of imports (#704).
  if name == "package" then throw (reservedPackage "a name that `use` binds" bound)
  let stop ← expect ";"
  return { path, name, isPublic, span := start.through stop, deferred }

def reserve (parsed : Parsed) (span : Span) : Parser Parsed := do
  if parsed.remaining == 0 then
    let limit := (← get).limits.modules
    throw ⟨"E_LIMIT", s!"package closure exceeds {limit} logical modules", span⟩
  return { parsed with remaining := parsed.remaining - 1 }

/-- A self-import of the identical name still collides with the local
declaration. It cannot introduce an external edit target. -/
private def external (i : Import) : Bool :=
  i.path != #[i.name] && i.path != #["self", i.name]

partial def moduleItems (path : Array String) (isPublic : Bool) (span : Span) (inline : Bool)
    (parsed : Parsed) : Parser Parsed := do
  let limit := (← get).limits.moduleNesting
  if path.size > limit then throw ⟨"E_LIMIT", s!"module nesting exceeds {limit}", span⟩
  let outer := (← get).entry
  modify fun c => { c with entry := path.isEmpty }
  let mut parsed := parsed
  let mut m : Module := { path, isPublic, span }
  let mut families := #[]
  repeat
    let first ← peek
    if first.kind == .eof || (inline && first.value == "}") then break
    let isPublic ← consume "pub"
    let t ← peek
    refuseRetired
    if t.value == "resource" && (← secondIs "fn") then
      m := { m with resources := m.resources.push (← resourceDecl isPublic) }
      continue
    match t.value with
    | "indexed" => m := { m with indexed := m.indexed.push (← indexedDecl isPublic indexedSpellings) }
    | "fn" => families := families.push (← functionDecl isPublic)
    | "abstract" => m := { m with abstracts := m.abstracts.push (← abstractDecl isPublic) }
    | "grant" => m := { m with grants := m.grants.push (← grant "grant" isPublic) }
    | "delegation" => m := { m with delegations := m.delegations.push (← grant "delegation" isPublic) }
    | "transfer" => m := { m with transfers := m.transfers.push (← transfer isPublic) }
    | "contribution" => m := { m with contributions := m.contributions.push (← contribution isPublic) }
    | "assembly" => throw ⟨"E_UNSUPPORTED", retiredAssembly, t.span⟩
    | "use" => m := { m with imports := m.imports.push (← useItem isPublic) }
    | "mod" =>
      let start := (← advance).span
      let child := path.push (← moduleName)
      parsed ← reserve parsed start
      if ← consume ";" then
        parsed := { parsed with external := parsed.external.push ⟨child, isPublic, ← through start⟩ }
      else
        discard (expect "{")
        parsed ← moduleItems child isPublic start true parsed
        discard (expect "}")
    | other =>
      if other == "subtype" && !isPublic then
        m := { m with subtypes := m.subtypes.push (← subtypeDecl) }
      else if other == "assemble" && !isPublic then
        m := { m with assembly := some (← assemble m.assembly) }
      else throw ⟨"E_PARSE", "expected a module-level fn, mod, use or other declaration", t.span⟩
  let imported := Std.HashSet.ofArray ((m.imports.filter external).map (·.name))
  let grouped ← ofExcept (group families imported)
  m := { m with
    functions := grouped.functions
    generics := grouped.generics
    methods := grouped.methods
    contracts := grouped.contracts
    usesIndexed := (← get).indexed
    assembly := m.assembly.map (·.lower) }
  modify fun c => { c with entry := outer }
  return { parsed with modules := parsed.modules.push m }

end Parser

/-- Parse one physical file. An external file already has a slot from the `mod`
item that declares it. Without one the file is the root of a package. -/
def parseModule (limits : Limits) (file : Source) (path : Array String) (isPublic : Bool)
    (declaration : Option Span) (remaining : Nat) : Except Diagnostic Parsed :=
  Parser.whole limits file true do
    let span := declaration.getD (← Parser.peek).span
    let mut parsed : Parsed := { remaining }
    if declaration.isNone then parsed ← Parser.reserve parsed span
    Parser.moduleItems path isPublic span false parsed

end Vastitas.Frontend
