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
  ["Scheme", "CInfScheme", "Point", "Morphism", "Pointed", "CInfReal",
   "Affine", "Base", "origin", "id", "compose", "apply", "dim"]

/-- A path through `dim` or `complex` names a module item. A bare call
retains the built-in operation. -/
private def moduleSpellings : List String :=
  ["Affine", "Base", "origin", "id", "compose", "apply", "dim", "complex"]

private def reservedPackage (what : String) (span : Span) : Diagnostic :=
  ⟨"E_RESERVED", s!"`package` is reserved as a path prefix and cannot be {what}", span⟩

private def moduleName : Parser String := do
  if ← atToken "generic" then return (← advance).value
  let t ← identifier
  unless moduleSpellings.contains t.value do ofExcept (checkBinding t.value t.span)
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

/-- The items of a module before its families are grouped. -/
structure Items where
  module : Module
  families : Array Decl := #[]

/-- `proposal` tells that the items are the proposal of a file with macros or
IO. Such a file imports the error types and the string type from the
libraries, as in `use monad::io::ErrorKind;` and `use std::utf8::String;`,
and the kernel reads that import for the checker of macros and IO alone. So the import takes no such name here.
The kernel refuses the type where the import names something else. -/
private def Items.close (items : Items) (proposal := false) : Except Diagnostic Module := do
  let m := items.module
  let imported := Std.HashSet.ofArray ((m.imports.filter external).map (·.name))
  let taking := m.imports.filter fun i => !(proposal && libraryType i.name)
  let bound := Std.HashSet.ofArray (taking.map (·.name) ++ m.abstracts.map (·.name))
  let grouped ← group items.families imported bound proposal
  return { m with
    functions := grouped.functions
    generics := grouped.generics
    methods := grouped.methods
    contracts := grouped.contracts
    assembly := m.assembly.map (·.lower) }

/-- Read the items of a module up to the end of its file or of its block. -/
partial def moduleItems (items : Items) (inline : Bool) (parsed : Parsed) : Parser (Parsed × Items) := do
  let { path, span, .. } := items.module
  let limit := (← get).limits.moduleNesting
  if path.size > limit then throw ⟨"E_LIMIT", s!"module nesting exceeds {limit}", span⟩
  let outer := (← get).entry
  modify fun c => { c with entry := path.isEmpty }
  let mut parsed := parsed
  let mut m := items.module
  let mut families := items.families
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
        let (after, inner) ← moduleItems ⟨{ path := child, isPublic, span := start }, #[]⟩ true parsed
        parsed := { after with modules := after.modules.push (← ofExcept inner.close) }
        discard (expect "}")
    | other =>
      if other == "subtype" && !isPublic then
        m := { m with subtypes := m.subtypes.push (← subtypeDecl) }
      else if other == "assemble" && !isPublic then
        m := { m with assembly := some (← assemble m.assembly) }
      else throw ⟨"E_PARSE", "expected a module-level fn, mod, use or other declaration", t.span⟩
  m := { m with usesIndexed := m.usesIndexed || (← get).indexed }
  modify fun c => { c with entry := outer }
  return (parsed, ⟨m, families⟩)

end Parser

/-- Parse one physical file. An external file already has a slot from the `mod`
item that declares it. Without one the file is the root of a package. -/
def parseModule (limits : Limits) (file : Source) (path : Array String) (isPublic : Bool)
    (declaration : Option Span) (remaining : Nat) (proposal := false) : Except Diagnostic Parsed :=
  Parser.whole limits file true (macros := proposal) do
    let span := declaration.getD (← Parser.peek).span
    let mut parsed : Parsed := { remaining }
    if declaration.isNone then parsed ← Parser.reserve parsed span
    let (after, items) ← Parser.moduleItems ⟨{ path, isPublic, span }, #[]⟩ false parsed
    return { after with modules := after.modules.push (← ofExcept (items.close proposal)) }

/-- Parse the files of a flat unit with dependencies as one root module, which
has the place of the first file. -/
def parseUnit (limits : Limits) (files : Array Source) (remaining : Nat) : Except Diagnostic Parsed := do
  let mut parsed : Parsed := { remaining }
  let mut items : Parser.Items := ⟨{}, #[]⟩
  for file in files, i in [:files.size] do
    let before := parsed
    let opened := items
    (parsed, items) ← Parser.whole limits file true do
      if i > 0 then Parser.moduleItems opened false before
      else
        let span := (← Parser.peek).span
        Parser.moduleItems ⟨{ span }, #[]⟩ false (← Parser.reserve before span)
  uniqueMain items.families
  let root ← items.close
  if let some e := parsed.external[0]? then
    throw ⟨"E_PARSE", "external modules require a manifest", e.span⟩
  if let some first := files[0]? then
    if let some f := root.functions.find? (·.name == "main") then
      if f.span.start > first.offset + first.text.utf8ByteSize then
        throw ⟨"E_LIBRARY", "a --lib file cannot provide main; define the entrypoint in the input file", f.span⟩
  return { parsed with modules := parsed.modules.push root }

end Vastitas.Frontend
