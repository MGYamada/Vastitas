import VastitasKernel.IndexedRecordText
import VastitasKernel.ExactModelSource
import VastitasKernel.MethodBodyText
import VastitasKernel.Effects.Syntax

set_option autoImplicit false

/-! Replay the written module and import declarations, finite tables and named
functions after independent namespace and Core checking. Match each lexical
owner, visibility and node span in the original file. -/
namespace VastitasKernel.FiniteSourceFiles
open Indexed AssemblyText SourceText

structure Form where
  header : List ExactLexeme
  rows : List (Span × List ExactLexeme)
  closing : Char

private def ref (p : Source.Path) := ExactLexeme.reference p.path p.span
private def tag (t : Source.FiniteTag) := ExactLexeme.reference [t.name] t.span

private def tuple (items : List ExactLexeme) : List ExactLexeme :=
  .punctuation '(' :: listLexemes (items.map ([·])) ')'

private def application (name : String) (args : List Source.Path) : List ExactLexeme :=
  [.ident name, .punctuation '('] ++ (args.map ref).intersperse (.punctuation ',') ++ [.punctuation ')']

private def table (name : String) (inputs : List Source.Path) (output : Source.Path)
    (domain : List ExactLexeme) (rows : List Source.FiniteRow) : Form :=
  ⟨[.ident "table", .ident name] ++ tuple (inputs.map ref) ++ [.arrow, ref output] ++ domain ++ [.punctuation '{'],
   rows.map (fun r => (r.span, tuple (r.key.map tag) ++ [.rowArrow, tag r.value, .punctuation ';'])), '}'⟩

private def kleisliName : KleisliKind → String
  | .category => "finite_kleisli" | .triple => "finite_kleisli_triple"

def form (d : Source.Declaration) : Option Form :=
  let schema := fun rhs => Form.mk ([.ident "schema", .ident d.name, .punctuation '='] ++ rhs) [] ';'
  let instance_ := fun s rhs => Form.mk ([.ident "instance", .ident d.name, .punctuation ':', ref s,
    .punctuation '='] ++ rhs) [] ';'
  match d.body with
  | .finiteCarrier tags => some ⟨[.ident "finite", .ident d.name, .punctuation '{'] ++
      tags.flatMap (fun t => [tag t, .punctuation ';']), [], '}'⟩
  | .finiteTable axes out rows => some (table d.name axes out [] rows)
  | .composableTable axes out src dst rows =>
    some (table d.name axes out (.ident "where" :: application "composable" [src,dst]) rows)
  | .categorySchema => some (schema [.ident "finite_category"])
  | .functorSchema => some (schema [.ident "finite_functor"])
  | .isoSchema => some (schema [.ident "finite_iso"])
  | .natTransSchema => some (schema [.ident "finite_nat_trans"])
  | .monadSchema => some (schema [.ident "finite_monad"])
  | .kleisliSchema k s => some (schema (application (kleisliName k) [s]))
  | .finiteCategory s g => some (instance_ s (application "finite_graph" [g.objects,g.arrows,g.src,g.dst,g.ids,g.comp]))
  | .finiteOpposite s c => some (instance_ s [.ident "Opposite", .punctuation '<', ref c, .punctuation '>'])
  | .finiteFunctor s f => some (instance_ s (application "finite_functor" [f.source,f.target,f.objects,f.arrows]))
  | .finiteIso s i => some (instance_ s (application "finite_iso" [i.category,i.source,i.target,i.forward,i.inverse]))
  | .finiteNatTrans s t => some (instance_ s (application "finite_nat_trans" [t.source,t.target,t.components]))
  | .finiteMonad s m => some (instance_ s (application "finite_monad" [m.category,m.functor,m.unit,m.multiplication]))
  | .finiteKleisli k s m => some (instance_ s (application (kleisliName k) [m]))
  | _ => none

/-- Surface declaration keyword for every decoded indexed constructor. Several
constructors share a keyword and select their detailed form in the body. -/
def indexedKeyword : Source.Body → String
  | .finiteCarrier .. => "finite"
  | .finiteTable .. | .composableTable .. => "table"
  | .categorySchema | .functorSchema | .isoSchema | .natTransSchema | .monadSchema | .kleisliSchema .. => "schema"
  | .finiteCategory .. | .finiteOpposite .. | .finiteFunctor .. | .finiteIso ..
  | .finiteNatTrans .. | .finiteMonad .. | .finiteKleisli .. => "instance"
  | .exactGeometry c => ExactModelSource.keyword c
  | .affine .. | .affineFiber .. | .affineLocalization .. | .smoothAffine .. => "affine"
  | .morphism .. => "morphism"
  | .marker => "marker"
  | .implementation .. => "implementation"
  | .classification .. => "classification"
  | .global .. => "global"
  | .family .. => "family"
  | .package .. => "package"
  | .primitive .. => "primitive"
  | .iso .. => "iso"
  | .cartesian .. => "cartesian"
  | .metric .. => "metric"
  | .evidence .. => "evidence"
  | .frame .. => "frame"
  | .baseDimension => "base_dimension"
  | .quantity .. => "quantity"
  | .reading .. => "reading"
  | .scale .. => "scale"
  | .physicalMetric .. => "physical"
  | .freeModule .. => "free_module"
  | .endomorphism .. => "endomorphism"
  | .spectrum .. => "spectrum"
  | .branch .. => "branch"
  | .transitionAverage .. => "average"
  | .convention .. => "convention"
  | .model .. => "model"
  | .calibration .. => "calibration"
  | .dataset .. => "dataset"
  | .comparison .. => "comparison"
  | .glued .. => "glued"
  | .cover .. => "cover"
  | .separated .. => "separated"
  | .manifold .. => "manifold"
  | .projective .. => "projective"

inductive DeclarationSyntax where
  | namespaceModule (name : String)
  | namespaceImport (declaration : Namespace.Import)
  | abstractType (declaration : Namespace.AbstractType)
  | subtype (declaration : RawSubtype)
  | indexed (declaration : Form)
  | indexedOperands (declaration : Source.Declaration)
  | indexedMetricOrFrame (declaration : Source.Declaration)
  | indexedPrimitive (name : String) (binding : Source.Primitive)
  | indexedFamily (name : String) (family : Source.Family)
  | indexedHeader (keyword name : String) (fields : List ExactLexeme)
  | affine (declaration : Source.Declaration)
  | function (declaration : FunctionSource.Function)
  /-- Ordinary singleton and its stream observations, including written labels. -/
  | singleton (declaration : FunctionSource.Function) (shown : List Indexed.Core.Observation)

structure Item where
  packageSource : String
  modulePath : List String
  span : Span
  isPublic : Bool
  syntax_ : DeclarationSyntax

private def coefficientToken : CoefficientKind → ExactLexeme
  | .real => .ident "real"
  | .complex => .ident "complex"

private def representationTokens : Source.Representation → List ExactLexeme
  | .affineDescriptor => [.ident "affine_descriptor"]
  | .scalarBase setting coeff =>
    let settingToken : ExactLexeme := match setting with | .scheme => .ident "scheme" | .smooth => .ident "smooth"
    [.ident "scalar_base", .punctuation '(', settingToken, .punctuation ',', coefficientToken coeff, .punctuation ')']
  | .linearDescriptor base coeff =>
    [.ident "linear_descriptor", .punctuation '(', ref base, .punctuation ',', coefficientToken coeff, .punctuation ')']
  | .presentedAffine .rational => [.ident "presented_affine", .punctuation '(', .ident "rational", .punctuation ')']
  | .smoothAffine => [.ident "smooth_affine"]

def implementationFields (marker : Source.Path) (representation : Source.Representation)
    (capabilities : List Capability) : List ExactLexeme :=
  let capabilityToken : Capability → ExactLexeme
    | .origin => .ident "origin"
    | .dimension => .ident "dim"
  [.punctuation '(', ref marker, .punctuation ','] ++ representationTokens representation ++
    [.punctuation ')', .ident "capabilities"] ++ tuple (capabilities.map capabilityToken)

def classificationFields (parents domain : List Source.Path) : List ExactLexeme :=
  [.punctuation '{', .ident "parents"] ++ tuple (parents.map ref) ++ [.punctuation ';', .ident "domain"] ++
    tuple (domain.map ref) ++ [.punctuation ';', .punctuation '}']

private def boundIndexTokens : Source.BoundIndex → List ExactLexeme
  | .witness => [.ident "witness"]
  | .global path => application "global" [path]
  | .domain path => application "domain" [path]
  | .marker path => application "marker" [path]
  | .natural n => [.boundNatural n]

def packageFields (cases : List Source.PackageShape) : List ExactLexeme :=
  let fieldTokens (field : Source.BoundApplication) :=
    [ref field.family, .punctuation '('] ++ listLexemes (field.indices.map boundIndexTokens) ')' ++ [.punctuation ';']
  let caseTokens (shape : Source.PackageShape) :=
    [.ident "case", .punctuation '(', ref shape.witnessType.domain, .punctuation ',', ref shape.witnessType.marker,
     .punctuation ')', .punctuation '{'] ++ shape.fields.flatMap fieldTokens ++ [.punctuation '}']
  [.punctuation '{'] ++ cases.flatMap caseTokens ++ [.punctuation '}']

private def familyParameter : Source.Parameter → List ExactLexeme
  | .domain => [.ident "domain"]
  | .marker => [.ident "marker"]
  | .natural => [.ident "natural"]
  | .object domain => application "object" [domain]
  | .frame family => application "frame" [family]

private def familyConstraint (rule : Constraint) : List ExactLexeme :=
  let slots (name : String) (args : List Nat) : List ExactLexeme :=
    [.ident name, .punctuation '('] ++ (args.map ExactLexeme.constraintSlot).intersperse (.punctuation ',') ++ [.punctuation ')']
  match rule with
  | .sameObject i j => slots "same_object" [i,j]
  | .sameBase i j => slots "same_base" [i,j]
  | .over i j => slots "over" [i,j]
  | .structural i j => slots "structural" [i,j]
  | .canonical i => slots "canonical" [i]

/-- Metric, evidence and frame payloads share ordered polynomial and path replay. -/
@[simp] def metricOrFrame : Source.Body → Bool
  | .metric .. | .evidence .. | .frame .. => true
  | _ => false

def indexedSyntax (d : Source.Declaration) : DeclarationSyntax :=
  if AffineDeclarationText.applies d then .affine d else
    match form d with
    | some shape => .indexed shape
    | none => Id.run do
      if let .family family := d.body then return .indexedFamily d.name family
      if let .primitive binding := d.body then return .indexedPrimitive d.name binding
      if metricOrFrame d.body then return .indexedMetricOrFrame d
      let fields := match d.body with
        | .exactGeometry c => some (ExactModelSource.fields c)
        | .marker | .baseDimension => some []
        | .implementation marker representation capabilities => some (implementationFields marker representation capabilities)
        | .classification parents domain => some (classificationFields parents domain)
        | .package cases => some (packageFields cases)
        | .global implementation =>
          some [.punctuation '(', .reference implementation.path implementation.span, .punctuation ')']
        | _ => none
      return match fields with
        | some tokens => .indexedHeader (indexedKeyword d.body) d.name tokens
        | none => .indexedOperands d

/-- A declaration routed to the record parser always has an implemented grammar.
An added or misrouted constructor must also satisfy this exhaustive check. -/
theorem indexedOperands_supported (d : Source.Declaration)
    (routed : indexedSyntax d = .indexedOperands d) : (IndexedRecordText.grammar d.body).isSome = true := by
  cases h : d.body <;>
    simp [indexedSyntax, AffineDeclarationText.applies, form, metricOrFrame, h] at routed <;>
    first | rfl | rename_i convention; cases convention; rfl

theorem metricOrFrame_syntax (d : Source.Declaration) (selected : metricOrFrame d.body = true) :
    indexedSyntax d = .indexedMetricOrFrame d ∧ d.body.category = 0 := by
  cases h : d.body <;> simp [h, metricOrFrame] at selected <;>
    simp [indexedSyntax, AffineDeclarationText.applies, form, Source.Body.category, h]

def declarations (program : ResourceSource.Program) : List Item :=
  program.packages.flatMap fun pkg => pkg.modules.flatMap fun m =>
    let item := fun span visibility syntax_ => Item.mk pkg.id.source m.pureModule.module.path span visibility syntax_
    let indexed := m.pureModule.declarations.map fun d => item d.span d.isPublic (indexedSyntax d)
    let imports := m.pureModule.module.imports.map fun i => item i.span i.isPublic (.namespaceImport i)
    let mod := m.pureModule.module
    let types := mod.abstractTypes.map fun t => item t.span t.isPublic (.abstractType t)
    let subtypes := mod.subtypes.map fun s => item s.span false (.subtype s)
    let modules := mod.path.getLast?.toList.map fun name =>
      Item.mk pkg.id.source mod.path.dropLast mod.span mod.isPublic (.namespaceModule name)
    ((modules ++ imports) ++ ((types ++ subtypes) ++ indexed)) ++ m.pureModule.functions.map fun f =>
      if f.finiteBinders.isEmpty then
        let shown := (m.observations.lookup f.name).getD []
        item f.span f.isPublic (.singleton f shown)
      else item f.span f.isPublic (.function f)

private def errorAt (span : Span) (message : String) : Diagnostic := {code := "E_FINITE_SOURCE", span, message}

private def sourceError (kind : SiteKind) (span : Span) (message : String) : Diagnostic :=
  match kind with
  | .namespaceModule => {code := "E_MODULE_SOURCE", span, message}
  | .namespaceImport => {code := "E_IMPORT_SOURCE", span, message}
  | .singleton => {code := "E_FUNCTION_SOURCE", span, message}
  | .hierarchy => {code := "E_HIERARCHY_SOURCE", span, message}
  | .affine => {code := "E_AFFINE_SOURCE", span, message}
  | .indexedHeader => {code := "E_MODULE_SOURCE", span, message}
  | .indexed | .finiteFunction => errorAt span message

def Item.kind (item : Item) : SiteKind :=
  match item.syntax_ with
  | .namespaceModule _ => .namespaceModule
  | .namespaceImport _ => .namespaceImport
  | .abstractType _ | .subtype _ => .hierarchy
  | .indexed _ => .indexed
  | .indexedHeader .. | .indexedFamily .. | .indexedMetricOrFrame .. | .indexedOperands .. | .indexedPrimitive .. => .indexedHeader
  | .affine _ => .affine
  | .function _ => .finiteFunction
  | .singleton .. => .singleton

/-- The flat frontend admits main only in the entry file. The other physical
files of the protected package, or of the root module of the generated one,
are `--lib` inputs. -/
def Item.inFile (item : Item) (index entry : Nat) : Bool :=
  index == entry || !(item.packageSource == flatPackageId.source || item.packageSource == appManifest) ||
    match item.syntax_ with
    | .singleton f _ | .function f => f.name != "main"
    | .indexed _ | .indexedHeader .. | .indexedFamily .. | .indexedMetricOrFrame .. | .indexedOperands .. | .indexedPrimitive .. | .affine _ | .namespaceImport _ | .namespaceModule _ | .abstractType _ | .subtype _ => true

private def readTokens (file : File) (before : Cursor) (tokens : List ExactLexeme)
    (report : Span → String → Diagnostic := errorAt) : Except Diagnostic Cursor :=
  tokens.foldlM (init := before) fun cursor token =>
    (expectExact file cursor token).mapError fun msg =>
      let span := (file.next cursor).toOption.map (·.span)
      let offset := file.base + cursor.pos.byteIdx
      report (span.getD ⟨offset, offset, cursor.line, cursor.column⟩) msg

private def replayIndexed (file : File) (first : Token) (shape : Form) (span : Span) : Except Diagnostic Unit := do
  unless first.kind matches .word "indexed" do throw (errorAt first.span "expected a finite indexed declaration")
  let mut after ← readTokens file first.after shape.header
  for (span, row) in shape.rows do
    let head ← (file.next after).mapError (errorAt first.span)
    after ← readTokens file after row
    unless sameSpan file head after span do throw (errorAt head.span "finite table row span differs from its source")
  after ← readTokens file after [.punctuation shape.closing]
  unless sameSpan file first after span do throw (errorAt first.span "finite declaration span differs from its source")

/-- The namespace frontend records the keyword span for an inline module
and the entire declaration span when it loads an external module. -/
private def replayModule (file : File) (first : Token) (name : String) (span : Span) : Except Diagnostic Unit := do
  let report := sourceError .namespaceModule
  unless first.kind matches .word "mod" do throw (report first.span "expected mod declaration")
  let after ← readTokens file first.after [.ident name] report
  let delimiter ← (file.next after).mapError (report span)
  let actual ← match delimiter.kind with
    | .symbol '{' => pure first.span
    | .symbol ';' => pure {first.span with «end» := delimiter.span.end}
    | _ => throw (report delimiter.span "expected module body or semicolon")
  unless actual == span do throw (report first.span "mod declaration span differs from its source")

private def replayImport (file : File) (first : Token) (entry : Namespace.Import) : Except Diagnostic Unit := do
  let report := sourceError .namespaceImport
  unless first.kind matches .word "use" do throw (report first.span "expected use declaration")
  let after ← readTokens file first.after (pathLexemes entry.path) report
  let delimiter ← (file.next after).mapError (report entry.span)
  let beforeSemi ← if delimiter.kind matches .word "as" then do
    let alias ← (file.next delimiter.after).mapError (report entry.span)
    if strictKeywords.contains entry.alias || Namespace.indexedSpelling entry.alias then
      throw { code := "E_RESERVED", message := "reserved explicit import alias", span := alias.span }
    Namespace.sourceName entry.alias alias.span
    readTokens file delimiter.after [.ident entry.alias] report
  else do
    unless entry.path.getLast? == some entry.alias do throw (report delimiter.span "implicit import alias differs from its path")
    pure after
  let closed ← readTokens file beforeSemi [.punctuation ';'] report
  unless sameSpan file first closed entry.span do throw (report first.span "use declaration span differs from its source")

private def selectorPath (flat : Bool) (p : TypePath) : Except Diagnostic ExactLexeme := do
  if flat && p.path.length != 1 then
    throw { code := "E_NAME", message := "qualified type paths require package input", span := p.span }
  return .reference p.path p.span

/-- A single parent can be written with or without parentheses. In a parent list
the parser requires a path after every comma and records the span of each path. -/
private def hierarchyParents (file : File) (cursor : Cursor) (flat : Bool) (parents : List TypePath) :
    Except Diagnostic Cursor := do
  let head :: rest := parents | return cursor
  let report := sourceError .hierarchy
  let after ← readTokens file cursor [.subtypeMark] report
  let first ← (file.next after).mapError (report head.span)
  if first.kind matches .symbol '(' then
    let paths ← (head :: rest).mapM (selectorPath flat)
    return ← readTokens file first.after (paths.intersperse (.punctuation ',') ++ [.punctuation ')']) report
  unless rest.isEmpty do throw (report first.span "expected a parenthesized list of abstract selectors")
  readTokens file after [← selectorPath flat head] report

private def endHierarchy (file : File) (first : Token) (cursor : Cursor) (span : Span) : Except Diagnostic Unit := do
  let report := sourceError .hierarchy
  let end_ ← readTokens file cursor [.punctuation ';'] report
  unless sameSpan file first end_ span do throw (report first.span "selector declaration span differs from its source")

private def replayFamily (file : File) (first : Token) (name : String) (family : Source.Family) (span : Span) :
    Except Diagnostic Unit := do
  let report := sourceError .indexedHeader
  let head := [.ident "family", .ident name, .punctuation '('] ++ listLexemes (family.parameters.map familyParameter) ')' ++
    [.punctuation '=', .ident (Source.representationText family.representation)]
  let after ← readTokens file first.after head report
  let next ← (file.next after).mapError (report span)
  let optional := match family.representation with | .frameMap | .frameFiber _ => family.constraints.isEmpty | _ => false
  let tail := if optional && (next.kind matches .symbol ';') then [] else
    [.ident "constraints", .punctuation '('] ++ listLexemes (family.constraints.map familyConstraint) ')'
  let ending ← readTokens file after (tail ++ [.punctuation ';']) report
  unless (first.kind matches .word "indexed") && sameSpan file first ending span do
    throw (report first.span "indexed family extent differs from the physical source")

/-- MethodBodyText has checked the exact, disjoint initializer spans.
Re-lex just these slices once to bind each displayed label to its tokens. -/
private def replayLabels (file : File) (f : FunctionSource.Function)
    (shown : List Indexed.Core.Observation) : Except Diagnostic Unit := do
  if !shown.any (·.label.isSome) then return ()
  let .mk statements _ _ := f.body
  let statements := statements.toArray
  for item in shown do
    let some text := item.label | continue
    let some (.letE _ _ value _) := statements[item.statement]?
      | throw (sourceError .singleton f.span "expected a displayed binding")
    let s := value.span
    let fragment := file.input.extract ⟨s.start - file.base⟩ ⟨s.end - file.base⟩
    let tokens ← Effects.Tokens.scan fragment s.start {}
    unless Effects.Tokens.stringify tokens == text do
      throw (sourceError .singleton s "output label differs from the initializer tokens")

def replay (file : File) (before : Cursor) (item : Item) : Except Diagnostic Unit := do
  let first ← (file.next before).mapError (errorAt item.span)
  match item.syntax_ with
  | .namespaceModule name => replayModule file first name item.span
  | .namespaceImport entry => replayImport file first entry
  | .abstractType t =>
    let after ← readTokens file before [.ident "abstract", .ident "type", .ident t.name] (sourceError .hierarchy)
    endHierarchy file first (← hierarchyParents file after (item.packageSource == flatPackageId.source) t.parents) item.span
  | .subtype s =>
    let after ← readTokens file before [.ident "subtype", .ident s.scalar, .subtypeMark,
      ← selectorPath (item.packageSource == flatPackageId.source) s.target] (sourceError .hierarchy)
    endHierarchy file first after item.span
  | .indexedOperands d => IndexedRecordText.check file first (indexedKeyword d.body) d
  | .indexedMetricOrFrame d => AffineDeclarationText.checkMetricOrFrame file first d
  | .indexedPrimitive name binding => AffineDeclarationText.checkPrimitive file first name binding item.span
  | .indexedFamily name family => replayFamily file first name family item.span
  | .indexed shape => replayIndexed file first shape item.span
  | .indexedHeader keyword name fields =>
    let report := sourceError .indexedHeader
    let after ← readTokens file before [.ident "indexed", .ident keyword, .ident name] report
    let cursor ← readTokens file after fields report
    let last ← (file.next cursor).mapError (report item.span)
    unless (last.kind matches .symbol ';') && {first.span with «end» := last.span.end} == item.span do
      throw (report last.span "indexed declaration differs from its physical extent")
  | .affine d => AffineDeclarationText.check file first d
  | .function f => MethodBodyText.checkFunction file first f []
  | .singleton f shown =>
    MethodBodyText.checkFunction file first f (shown.map (·.statement))
    replayLabels file f shown

abbrev Sites := Std.HashMap Nat FiniteSite

def Corresponds (layout : PhysicalSources.Layout) (sites : Sites) (item : Item) : Prop :=
  ∃ site file, sites[item.span.start]? = some site ∧ layout.files[site.fileIndex]? = some file ∧
    (site.packageSource, site.modulePath, site.isPublic) = (item.packageSource, item.modulePath, item.isPublic) ∧
    site.kind = item.kind ∧ item.inFile site.fileIndex layout.entry = true ∧
    replay (.ofText file.text file.offset) site.before item = .ok ()

private def checkOne (layout : PhysicalSources.Layout) (sites : Sites) (item : Item) :
    Except Diagnostic Unit := do
  let some site := sites[item.span.start]? |
    throw (sourceError item.kind item.span "declaration missing from physical source")
  unless site.kind == item.kind do
    throw (sourceError site.kind site.span "declaration kind differs from the physical source")
  let some file := layout.files[site.fileIndex]? |
    throw (sourceError site.kind site.span "missing physical declaration file")
  unless (site.packageSource, site.modulePath, site.isPublic) = (item.packageSource, item.modulePath, item.isPublic) do
    throw (sourceError site.kind site.span "declaration owner or visibility differs from physical source")
  unless item.inFile site.fileIndex layout.entry do
    throw { code := "E_LIBRARY", span := item.span
            message := "a --lib file cannot provide main; define the entrypoint in the input file" }
  replay (.ofText file.text file.offset) site.before item

private theorem checkOne_sound {layout : PhysicalSources.Layout} {sites : Sites} {item : Item}
    (h : checkOne layout sites item = .ok ()) : Corresponds layout sites item := by
  cases hs : sites[item.span.start]? with
  | none => simp [checkOne, hs, throw] at h
  | some site =>
    by_cases kind : site.kind = item.kind
    · cases hf : layout.files[site.fileIndex]? with
      | none => simp [checkOne, hs, kind, hf, throw] at h
      | some file =>
        by_cases owner : (site.packageSource, site.modulePath, site.isPublic) =
            (item.packageSource, item.modulePath, item.isPublic)
        · cases located : item.inFile site.fileIndex layout.entry with
          | false => simp [checkOne, hs, kind, hf, owner, located, bind, Except.bind, throw] at h
          | true =>
            refine ⟨site, file, hs, hf, owner, kind, located, ?_⟩
            simpa [checkOne, hs, kind, hf, owner, located, bind, Except.bind, pure] using h
        · simp [checkOne, hs, kind, hf, owner, throw, bind, Except.bind] at h
    · simp [checkOne, hs, kind, throw, bind, Except.bind] at h

def checkAll (layout : PhysicalSources.Layout) (sites : Sites) : List Item → Except Diagnostic Unit
  | [] => .ok ()
  | first :: rest => do
    let _ ← checkOne layout sites first
    checkAll layout sites rest

theorem checkAll_sound {layout : PhysicalSources.Layout} {sites : Sites} {items : List Item}
    (h : checkAll layout sites items = .ok ()) : ∀ i ∈ items, Corresponds layout sites i := by
  induction items with
  | nil => simp
  | cons first rest ih =>
    cases e : checkOne layout sites first with
    | error err => simp [checkAll, e, bind, Except.bind] at h
    | ok proof =>
      simp [checkAll, e, bind, Except.bind] at h
      intro i member
      rcases List.mem_cons.mp member with rfl | later
      · exact checkOne_sound e
      · exact ih h _ later

private def inventoryError (sites : Sites) (items : List Item) : Diagnostic :=
  let expected : Std.HashSet Nat := .ofList (items.map (·.span.start))
  if let some (_, missing) := sites.toList.find? (fun (k,_) => !expected.contains k) then
    sourceError missing.kind missing.span "physical declaration omitted from the request"
  else
    match items.find? (fun item => !sites.contains item.span.start) with
    | some item => sourceError item.kind item.span "declaration inventory differs from physical source"
    | none => errorAt {} "duplicate physical declaration start"

def check (layout : PhysicalSources.Layout) (sites : Sites) (items : List Item) : Except Diagnostic Unit :=
  if Finite.sameCounts sites.keys (items.map (·.span.start)) then checkAll layout sites items
  else .error (inventoryError sites items)

/-- A single concrete declaration can be replayed by separately proving the
inventory, its physical owner and the syntax at that location. -/
theorem check_singleton {layout : PhysicalSources.Layout} {sites : Sites} {item : Item}
    {site : FiniteSite} {file : PhysicalSources.File}
    (keys : sites.keys = [item.span.start]) (lookup : sites[item.span.start]? = some site)
    (physical : layout.files[site.fileIndex]? = some file)
    (kind : site.kind = item.kind)
    (owner : (site.packageSource, site.modulePath, site.isPublic) = (item.packageSource, item.modulePath, item.isPublic))
    (location : item.inFile site.fileIndex layout.entry = true)
    (parsed : replay (.ofText file.text file.offset) site.before item = .ok ()) :
    check layout sites [item] = .ok () := by
  have covered : Finite.sameCounts [item.span.start] [item.span.start] = true := by
    simp [Finite.sameCounts, Finite.countIndex]
  simp [check, keys, covered, checkAll, checkOne, lookup, physical, kind, owner, location, parsed, bind, Except.bind]

theorem check_sound {layout : PhysicalSources.Layout} {sites : Sites} {items : List Item}
    (h : check layout sites items = .ok ()) :
    Finite.sameCounts sites.keys (items.map (·.span.start)) = true ∧ ∀ i ∈ items, Corresponds layout sites i := by
  unfold check at h
  split at h
  · exact ⟨by assumption, checkAll_sound h⟩
  · contradiction

/-- A file-backed package has one implicit public root module. Its span covers
the first token of its physical root file, or the EOF token for an empty file. -/
def RootCorresponds (layout : PhysicalSources.Layout) (roots : Std.TreeMap String Nat)
    (pkg : ResourceSource.Package) : Prop :=
  ∃ root i file first,
    pkg.modules.filter (fun m => m.pureModule.module.path.isEmpty) = [root] ∧
    roots.get? pkg.id.source = some i ∧ layout.files[i]? = some file ∧
    (File.ofText file.text file.offset).next {} = .ok first ∧
    root.pureModule.module.isPublic = true ∧ root.pureModule.module.span = first.span

private def checkRoot (layout : PhysicalSources.Layout) (roots : Std.TreeMap String Nat)
    (pkg : ResourceSource.Package) : Except Diagnostic (PLift (RootCorresponds layout roots pkg)) := do
  let issue := fun (span : Span) (why : String) =>
    ({code := "E_MODULE_SOURCE", span, message := s!"package {pkg.id.name}: {why}"} : Diagnostic)
  let some ⟨i, hi⟩ := (roots.get? pkg.id.source).attach | throw (issue {} "missing physical root module")
  let some ⟨file, hf⟩ := layout.files[i]?.attach | throw (issue {} "missing root module file")
  match ht : (File.ofText file.text file.offset).next {} with
  | .error why => throw (issue ⟨file.offset,file.offset,1,1⟩ why)
  | .ok first =>
    match hr : pkg.modules.filter (fun m => m.pureModule.module.path.isEmpty) with
    | [root] =>
      if h : root.pureModule.module.isPublic = true ∧ root.pureModule.module.span = first.span then
        return ⟨root, i, file, first, hr, hi, hf, ht, h⟩
      throw (issue first.span "root module must be public and carry the span of its first token")
    | _ => throw (issue first.span "expected one root module")

private def checkRootsIn (layout : PhysicalSources.Layout) (roots : Std.TreeMap String Nat) :
    List ResourceSource.Package → Except Diagnostic Unit
  | [] => pure ()
  | pkg :: rest => do
    let _ ← checkRoot layout roots pkg
    checkRootsIn layout roots rest

def checkRoots (layout : PhysicalSources.Layout) (roots : Std.TreeMap String Nat)
    (program : ResourceSource.Program) : Except Diagnostic Unit :=
  if program.root == flatPackageId.source then pure () else checkRootsIn layout roots program.packages

theorem checkRoots_sound {layout roots program} (checked : checkRoots layout roots program = .ok ())
    (disk : program.root ≠ flatPackageId.source) {pkg : ResourceSource.Package}
    (member : pkg ∈ program.packages) : RootCorresponds layout roots pkg := by
  simp only [checkRoots, beq_eq_false_iff_ne.mpr disk, Bool.false_eq_true, ↓reduceIte] at checked
  generalize program.packages = packages at checked member
  induction packages with
  | nil => contradiction
  | cons first rest ih =>
    cases h : checkRoot layout roots first with
    | error err => simp [checkRootsIn, h, bind, Except.bind] at checked
    | ok proof =>
      simp [checkRootsIn, h, bind, Except.bind] at checked
      rcases List.mem_cons.mp member with rfl | later
      · exact proof.down
      · exact ih checked later

end VastitasKernel.FiniteSourceFiles
