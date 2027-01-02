import VastitasKernel.SourceText
import VastitasKernel.Keywords

set_option autoImplicit false

namespace VastitasKernel.AssemblySource

inductive Item where
  | family (target : List String) (span : Span)
  | borrow (grant : List String) (label : Option String) (span : Span)
  | delegate (delegation : List String) (label : Option String) (span : Span)
  | apply (contributions : List (List String)) (span : Span)
  | transfer (declaration : List String) (span : Span)
  | close (span : Span)
  deriving Repr, Inhabited, DecidableEq

def Item.span : Item → Span
  | .family _ s | .borrow _ _ s | .delegate _ _ s | .apply _ s | .transfer _ s | .close s => s

end VastitasKernel.AssemblySource

/-! Recover the edit declarations from the submitted UTF-8 root file. Outside
these declarations the scanner only needs to find root declaration boundaries.
The full parser and the checking of the other declarations have distinct roles.
No token array or recursive representation of nested edit blocks is built. -/
namespace VastitasKernel.AssemblyText
open AssemblySource (Item)

open SourceText

private def component (t : Token) : Except String String := do
  let .word name := t.kind | throw "expected an edit path component"
  if name != "generic" && strictKeywords.contains name then throw "unexpected keyword in edit path"
  return name

/-- Parse a qualified path and consume its first following token. -/
private def pathTail (f : File) : Nat → List String → Cursor → Except String (List String × Token)
  | 0, _, _ => .error "incomplete edit path"
  | fuel + 1, parts, c => do
    let t ← f.next c
    if let .separator := t.kind then
      let next ← f.next t.after
      let name ← component next
      pathTail f fuel (name :: parts) next.after
    else return (parts.reverse, t)

private def path (f : File) (c : Cursor) : Except String (List String × Token) := do
  let first ← f.next c
  let name ← component first
  pathTail f (f.remaining first.after) [name] first.after

private def requireSymbol (t : Token) (ch : Char) : Except String Unit := do
  let .symbol found := t.kind | throw "expected punctuation in an edit declaration"
  unless found == ch do throw "unexpected punctuation in an edit declaration"

private def through (first last : Token) : Span :=
  {first.span with «end» := last.span.end}

/-- A grouped apply emits one authority event per path. Bound growth while
reading the group, including where a forged file omits its terminator. -/
private def applyPaths (f : File) : Nat → List (List String) → Token → Except String (List (List String) × Token)
  | 0, _, _ => .error "too many paths in grouped apply"
  | budget + 1, names, delim => do
    match delim.kind with
    | .symbol ';' => return (names.reverse, delim)
    | .symbol ',' =>
      let (name, next) ← path f delim.after
      applyPaths f budget (name :: names) next
    | _ => throw "expected comma or semicolon after an apply path"

private def command (f : File) (depth remaining : Nat) (head : Token) : Except String (Item × Cursor × Nat) := do
  if let .symbol '}' := head.kind then return (.close head.span, head.after, depth - 1)
  let .word name := head.kind | throw "expected an edit command"
  let (target, delim) ← path f head.after
  match name with
  | "assemble" =>
    unless depth == 0 do throw "nested assemble"
    requireSymbol delim '{'
    return (.family target (through head delim), delim.after, 1)
  | "borrow" | "delegate" =>
    unless (name == "borrow" && depth == 1) || (name == "delegate" && depth > 1) do
      throw "loan command at the wrong edit block depth"
    let (label, openBrace) ← match delim.kind with
      | .word "as" => do
        let t ← f.next delim.after
        let .word id := t.kind | throw "expected an edit loan label"
        if strictKeywords.contains id then throw "unexpected keyword as loan label"
        pure (some id, ← f.next t.after)
      | _ => pure (none, delim)
    requireSymbol openBrace '{'
    let span := through head openBrace
    let item := if name == "borrow" then Item.borrow target label span else Item.delegate target label span
    return (item, openBrace.after, depth + 1)
  | "apply" =>
    let (names, semi) ← applyPaths f remaining [target] delim
    return (.apply names (through head semi), semi.after, depth)
  | "transfer" =>
    unless depth == 1 do throw "transfer inside a loan"
    requireSymbol delim ';'
    return (.transfer target (through head delim), delim.after, depth)
  | _ => throw "unknown edit command"

inductive Place where
  | declaration | afterPub | modKeyword | modName | other
  deriving BEq, Inhabited, DecidableEq

structure Scope where
  modules : Nat := 0
  braces : Nat := 0
  parens : Nat := 0
  brackets : Nat := 0
  place : Place := .declaration
  editDepth : Nat := 0
  events : Nat := 0
  deriving Inhabited, DecidableEq

def Scope.between (s : Scope) : Bool := s.braces == 0 && s.parens == 0 && s.brackets == 0

/-- Recognize inline module scopes at declaration boundaries. A word named
`assemble` in an import, function signature or expression is contextual. -/
def ordinary (s : Scope) (k : Kind) : Except String Scope := do
  let other := {s with place := Place.other}
  match k with
  | .word "pub" => return {s with place := if s.place == .declaration then .afterPub else .other}
  | .word "mod" =>
    return {s with place := if s.place == .declaration || s.place == .afterPub then .modKeyword else .other}
  | .word _ => return {s with place := if s.place == .modKeyword then .modName else .other}
  | .symbol '{' =>
    if s.place == .modName then return {s with modules := s.modules + 1, place := .declaration}
    return {other with braces := s.braces + 1}
  | .symbol '}' =>
    if s.braces > 0 then
      let out := {other with braces := s.braces - 1}
      return {out with place := if out.between then .declaration else .other}
    unless s.between && s.modules > 0 do throw "unmatched source closing brace"
    return {s with modules := s.modules - 1, place := .declaration}
  | .symbol '(' => return {other with parens := s.parens + 1}
  | .symbol ')' =>
    if s.parens == 0 then throw "unmatched source closing parenthesis"
    return {other with parens := s.parens - 1}
  | .symbol '[' => return {other with brackets := s.brackets + 1}
  | .symbol ']' =>
    if s.brackets == 0 then throw "unmatched source closing bracket"
    return {other with brackets := s.brackets - 1}
  | .symbol ';' => return {s with place := if s.between then .declaration else .other}
  | _ => return other

private def scan (f : File) : Nat → Cursor → Scope → Array Item → Except String (List Item)
  | 0, _, _, _ => .error "source scan exceeded its byte extent"
  | fuel + 1, c, scope, items => do
    let t ← f.next c
    if let .eof := t.kind then
      if scope.editDepth > 0 then throw "unclosed assemble block"
      unless scope.between && scope.modules == 0 do throw "unclosed source delimiter"
      return items.toList
    let declaration := scope.place == .declaration || scope.place == .afterPub
    if declaration then
      if let .word "assembly" := t.kind then throw "retired assembly declaration"
    let family := match t.kind with | .word "assemble" => declaration | _ => false
    if family && (scope.modules != 0 || scope.place == .afterPub) then
      throw "assemble must be a private declaration in the root module"
    if scope.editDepth > 0 || family then
      if items.size ≥ 2 * Limits.assemblyEvents then throw "too many structured assemble items"
      let (item, after, depth) ← command f scope.editDepth (Limits.assemblyEvents - scope.events) t
      let count := match item with | .family .. => 0 | .apply paths _ => paths.length | _ => 1
      let events := scope.events + count
      if events > Limits.assemblyEvents then throw "too many edit events in source"
      let nextScope := {scope with
        place := if depth == 0 then .declaration else .other
        editDepth := depth
        events := events}
      scan f fuel after nextScope (items.push item)
    else
      scan f fuel t.after (← ordinary scope t.kind) items

/-- Project every root-level assembly in this original module file to commands
with absolute byte spans and file-local line/column positions. -/
def parse (source : String) (base : Nat) : Except String (List Item) :=
  scan (.ofText source base) (source.utf8ByteSize + 1) {} {} #[]

/-- A model declaration's expected lexemes, rebuilt from the decoded syntax.
Qualified operands retain their complete original path span. -/
inductive ExactLexeme where
  | ident (name : String)
  | punctuation (ch : Char)
  | reference (parts : List String) (span : Span)
  | dimension (value : Nat)
  | boundNatural (value : Nat)
  | constraintSlot (value : Nat)
  | separator
  | arrow
  | rowArrow
  | subtypeMark
  | closeList (ch : Char) (allowTrailingComma : Bool)
  deriving Inhabited, DecidableEq

structure ExactHeader where
  packageSource : String
  modulePath : List String
  span : Span
  isPublic : Bool
  lexemes : List ExactLexeme
  deriving Inhabited, DecidableEq

structure ResourceOwner where
  packageSource : String
  modulePath : List String
  name : String
  start : Nat
  isPublic : Bool
  deriving Inhabited, BEq, DecidableEq

inductive ResourceCondition where
  | literal (value : Bool)
  | binding (name : String)
  deriving BEq, DecidableEq

def ResourceCondition.ofWord : String → ResourceCondition
  | "true" => .literal true
  | "false" => .literal false
  | name => .binding name

structure ResourceBranch where
  index : Nat
  condition : ResourceCondition
  yes : Bool
  deriving BEq, DecidableEq

structure ResourceStatementSite where
  owner : ResourceOwner
  branches : List ResourceBranch
  index : Nat
  fileIndex : Nat
  before : Cursor
  span : Span
  /-- For a function or conditional, the scope scan matched both braces.
  Signature and guard replay verify the opening, then reuse the scanned close. -/
  group : Option (Nat × Token) := none
  /-- Counts of the immediate physical statements in each arm of a conditional. -/
  branchLengths : Option (Nat × Nat) := none

structure RealizationCall where
  owner : ResourceOwner
  branches : List ResourceBranch
  index : Nat
  span : Span
  lexemes : List ExactLexeme
  deriving DecidableEq

structure FamilySignature where
  target : List String
  params : List (String × List String × Span)
  requires_ : List String
  result : List ExactLexeme

structure EditMethod extends FamilySignature where
  span : Span
  body : Span

structure EditDeclaration extends ExactHeader where
  /-- A contribution's opening brace is the last header lexeme. -/
  contribution : Option (String × List EditMethod) := none

inductive FamilyDeclaration where
  | header (tokens : List ExactLexeme)
  | contract (signature : FamilySignature) (domain : List (List (List String × Span)))
  | method (decl : EditMethod)

structure ScopedDeclaration where
  packageSource : String
  modulePath : List String
  span : Span
  /-- An explicit public family allows the method to omit its visibility. -/
  requiredVisibility : Option Bool
  declaration : FamilyDeclaration

structure EditDeclarations where
  headers : Std.HashMap Nat EditDeclaration := {}
  families : Std.HashMap Nat ScopedDeclaration := {}
  /-- Surface family names in each lexical scope, including imported aliases. -/
  targets : Std.HashSet (String × List String × List String) := {}
  deriving Inhabited

def EditDeclarations.isEmpty (edits : EditDeclarations) : Bool :=
  edits.headers.isEmpty && edits.families.isEmpty

structure MethodOwner where
  packageSource : String
  modulePath : List String
  contribution : Option String
  target : List String
  deriving DecidableEq

structure MethodSite where
  owner : MethodOwner
  declaration : Span
  fileIndex : Nat
  opening : Span
  closing : Span

inductive SiteKind where
  | indexed | indexedHeader | finiteFunction | singleton | namespaceImport | namespaceModule | hierarchy | affine
  deriving Inhabited, DecidableEq

structure FiniteSite where
  packageSource : String
  modulePath : List String
  isPublic : Bool
  fileIndex : Nat
  before : Cursor
  span : Span
  kind : SiteKind

/-- Rows keyed by layout byte offsets: a binary trie on the bits of the offset,
least significant first. Every operation descends one level per bit, so it takes
at most `Nat.log2 k + 2` steps for offset `k`, uses only `/ 2`, `% 2` and `= 0`,
which the kernel evaluates on literals, and never needs a hash. A node with
nothing beneath it is `empty`, so a table's shape depends only on its rows and a
proof can spell each intermediate table. -/
inductive OffsetTable (α : Type) where
  | empty
  | node (here : Option α) (zero one : OffsetTable α)
  deriving Inhabited, DecidableEq

namespace OffsetTable
variable {α : Type}

/-- `node`, collapsed to `empty` when it holds nothing. -/
def prune (here : Option α) (zero one : OffsetTable α) : OffsetTable α :=
  match here, zero, one with
  | none, .empty, .empty => .empty
  | _, _, _ => .node here zero one

def get? : OffsetTable α → Nat → Option α
  | .empty, _ => none
  | .node here zero one, k =>
    if k = 0 then here else if k % 2 = 0 then get? zero (k / 2) else get? one (k / 2)

def contains (t : OffsetTable α) (k : Nat) : Bool := (t.get? k).isSome

/-- Descend through the bits of `k`; `fuel` exceeds their number. -/
def insertAt (v : α) : Nat → OffsetTable α → Nat → OffsetTable α
  | 0, t, _ => t
  | fuel + 1, t, k =>
    let (here, zero, one) : Option α × OffsetTable α × OffsetTable α :=
      match t with
      | .empty => (none, .empty, .empty)
      | .node here zero one => (here, zero, one)
    if k = 0 then .node (some v) zero one
    else if k % 2 = 0 then .node here (insertAt v fuel zero (k / 2)) one
    else .node here zero (insertAt v fuel one (k / 2))

/-- Replace any row at `k`. Offset `k` has at most `k + 1` bits plus its own node. -/
def insert (t : OffsetTable α) (k : Nat) (v : α) : OffsetTable α := insertAt v (k + 1) t k

def erase : OffsetTable α → Nat → OffsetTable α
  | .empty, _ => .empty
  | .node here zero one, k =>
    if k = 0 then prune none zero one
    else if k % 2 = 0 then prune here (erase zero (k / 2)) one
    else prune here zero (erase one (k / 2))

def isEmpty : OffsetTable α → Bool
  | .empty => true
  | .node .. => false

/-- Proofs that a scan ends with empty tables read emptiness from the constructor. -/
@[simp] theorem isEmpty_empty : (OffsetTable.empty : OffsetTable α).isEmpty = true := rfl

end OffsetTable

structure SourceChecks where
  headers : OffsetTable ExactHeader := .empty
  calls : OffsetTable RealizationCall := .empty
  cells : Std.HashMap Nat ResourceStatementSite := {}
  products : Std.HashMap Nat ResourceStatementSite := {}
  ownership : Std.HashMap Nat ResourceStatementSite := {}
  values : Std.HashMap Nat ResourceStatementSite := {}
  /-- Set only for the post-authority comparison with original edit declarations. -/
  edits : Option EditDeclarations := none
  allowAssembly : Bool := false
  flat : Bool := false
  fileIndex : Nat := 0
  bodies : Std.HashMap Nat MethodSite := {}
  finiteSites : Std.HashMap Nat FiniteSite := {}
  /-- Physical file index of the implicit root module of each file-backed package. -/
  packageRoots : Std.TreeMap String Nat := {}
  /-- First token outside the item grammar in the physical module inventory. -/
  unexpectedItem : Option Span := none
  /-- Repeated static-indexed functions form their own finite family. Repeated
  ordinary bodies must have appeared in the dispatch declaration inventory. -/
  singletonNames : Std.HashMap (String × List String × List String) Bool := {}
  deriving Inhabited

def SourceChecks.isEmpty (s : SourceChecks) := s.headers.isEmpty && s.calls.isEmpty

private def expectIdentifier (f : File) (c : Cursor) (name : String) : Except String Token := do
  let t ← f.next c
  let .word found := t.kind | throw "expected a physical source identifier"
  unless found == name do throw "identifier differs from the physical source"
  return t

private def expectPair (f : File) (c : Cursor) (first second : Char) : Except String Cursor := do
  let t ← f.next c
  requireSymbol t first
  let next ← f.next t.after
  requireSymbol next second
  unless t.span.end == next.span.start do throw s!"expected adjacent characters in {first}{second}"
  return next.after

/-- The decimal value of the `n` ASCII digits at `p`. It reads them through the
reader one at a time, so the kernel evaluates it, which it cannot do for
`String.toNat?`. -/
private def digitValue (input : ManifestMetadata.Reader) : Nat → String.Pos.Raw → Nat → Nat
  | 0, _, acc => acc
  | n + 1, p, acc =>
    match input.peek p with
    | some c => digitValue input n (input.next p) (acc * 10 + (c.toNat - '0'.toNat))
    | none => acc

def expectExact (f : File) (c : Cursor) : ExactLexeme → Except String Cursor
  | .ident name => return (← expectIdentifier f c name).after
  | .punctuation ch => do
    let t ← f.next c
    unless (match t.kind with | .symbol a => a == ch | _ => false) do
      throw "exact declaration punctuation differs from the source"
    return t.after
  | .reference parts span => do
    let head :: tail := parts | throw "empty exact model path"
    let first ← expectIdentifier f c head
    let mut last := first
    for name in tail do
      let sep ← f.next last.after
      let .separator := sep.kind | throw "expected qualified exact model path"
      last ← expectIdentifier f sep.after name
    unless through first last == span do throw "exact model path span differs from the source"
    return last.after
  | .separator => do
    let t ← f.next c
    let .separator := t.kind | throw "expected qualified call separator"
    return t.after
  | .arrow => expectPair f c '-' '>'
  | .rowArrow => expectPair f c '=' '>'
  | .subtypeMark => expectPair f c '<' ':'
  | .closeList ch allowComma => do
    let next ← f.next c
    let close ← match next.kind with
      | .symbol ',' => if allowComma then f.next next.after else throw "unexpected comma in empty list"
      | _ => pure next
    requireSymbol close ch
    return close.after
  | .boundNatural value => f.expectNat c value "package index differs from its physical source"
  | .constraintSlot value => do
    unless value < UInt32.size do throw "constraint slot exceeds u32"
    f.expectNat c value "constraint slot differs from the physical source"
  | .dimension value => do
    let t ← f.next c
    let .symbol digit := t.kind | throw "expected a decimal affine dimension"
    unless digit.isDigit do throw "expected a decimal affine dimension"
    let stop := f.input.skip Char.isDigit t.after.pos
    let start : String.Pos.Raw := ⟨t.span.start - f.base⟩
    if stop.byteIdx - start.byteIdx > Limits.algebraCoefficientDigits then throw "affine dimension exceeds digit limit"
    unless digitValue f.input (stop.byteIdx - start.byteIdx) start 0 == value do
      throw "exact affine dimension differs from the source"
    return t.after.ascii (stop.byteIdx - t.after.pos.byteIdx)

private def isExactHeader (f : File) (indexed : Token) : Except String Bool := do
  let kind ← f.next indexed.after
  match kind.kind with
  | .word "carrier" | .word "meadow" => return true
  | .word "affine" | .word "morphism" =>
    let name ← f.next kind.after
    let op ← f.next name.after
    return match op.kind with | .symbol '=' => true | _ => false
  | _ => return false

/-- Exact model constructors use `=` after the name. Affine objects with an
implementation and morphisms with a family signature use their own checker. -/
private def indexedSite (f : File) (indexed : Token) : Except String SiteKind := do
  let kind ← f.next indexed.after
  match kind.kind with
  | .word "finite" | .word "table" | .word "schema" | .word "instance" => return .indexed
  | .word "iso" | .word "cartesian" => return .affine
  | .word "affine" | .word "morphism" =>
    let name ← f.next kind.after
    let op ← f.next name.after
    return if op.kind matches .symbol '=' then .indexedHeader else .affine
  | _ => return .indexedHeader

/-- Skip complete nested groups while finding the terminator of a statement
or signature. Strings and comments have already been consumed by the lexer. -/
private def delimiter (f : File) (stop : Char) : Nat → Cursor → List Char → Nat → Except String Token
  | 0, _, _, _ => .error "missing resource delimiter"
  | fuel + 1, cursor, closes, room => do
    let t ← f.next cursor
    match t.kind with
    | .eof => throw "unterminated resource source"
    | .symbol ch =>
      if closes.isEmpty && ch == stop then return t
      let closing := match ch with | '{' => some '}' | '(' => some ')' | '[' => some ']' | _ => none
      if let some close := closing then
        let room + 1 := room | throw "resource delimiter nesting limit"
        return ← delimiter f stop fuel t.after (close :: closes) room
      if ch == '}' || ch == ')' || ch == ']' then
        let expected :: rest := closes | throw "unexpected resource delimiter"
        unless expected == ch do throw "mismatched resource delimiter"
        return ← delimiter f stop fuel t.after rest (room + 1)
    | _ => pure ()
    delimiter f stop fuel t.after closes room

private def untilSymbol (f : File) (stop : Char) (c : Cursor) :=
  delimiter f stop (f.remaining c) c [] Limits.sourceNesting

def pathLexemes (parts : List String) : List ExactLexeme :=
  (parts.map ExactLexeme.ident).intersperse .separator

def listLexemes (items : List (List ExactLexeme)) (close : Char) : List ExactLexeme :=
  (items.intersperse [.punctuation ',']).flatten ++ [.closeList close (!items.isEmpty)]

private def expectSyntax (f : File) (c : Cursor) (syntax_ : List ExactLexeme) :=
  syntax_.foldlM (expectExact f) c

def sameSpan (f : File) (head : Token) (after : Cursor) (expected : Span) : Bool :=
  {head.span with «end» := f.base + after.pos.byteIdx} == expected

private def checkSignature (f : File) (first : Token) (m : FamilySignature) :
    Except String (Cursor × List (List String × Span)) := do
  let mut after ← expectSyntax f first.after (pathLexemes m.target ++ [.punctuation '('])
  let mut selectors := []
  for ((name, ty, span), i) in m.params.zipIdx do
    if i != 0 then after ← expectExact f after (.punctuation ',')
    let param ← expectIdentifier f after name
    let colon ← expectExact f param.after (.punctuation ':')
    let typeStart ← f.next colon
    after ← expectSyntax f colon (pathLexemes ty)
    selectors := (ty, {typeStart.span with «end» := f.base + after.pos.byteIdx}) :: selectors
    unless sameSpan f param after span do throw "family parameter span differs from its source"
  after ← expectExact f after (.closeList ')' (!m.params.isEmpty))
  let requirements := [.ident "requires", .punctuation '('] ++ listLexemes (m.requires_.map fun n => [.ident n]) ')'
  let before := (← f.next after).kind matches .word "requires"
  if before then after ← expectSyntax f after requirements
  after ← expectSyntax f after ([.arrow] ++ m.result)
  if !before && ((← f.next after).kind matches .word "requires") then
    after ← expectSyntax f after requirements
  else if !before && !m.requires_.isEmpty then throw "family requires clause missing from source"
  return (after, selectors.reverse)

private def checkEditMethod (f : File) (pkg : String) (modulePath : List String) (origin : Option String)
    (state : Cursor × SourceChecks) (m : EditMethod) : Except String (Cursor × SourceChecks) := do
  let (c, checks) := state
  let first ← expectIdentifier f c "fn"
  let (after, _) ← checkSignature f first m.toFamilySignature
  let opening ← f.next after
  requireSymbol opening '{'
  let close ← untilSymbol f '}' opening.after
  unless through opening close == m.body && through first close == m.span do
    throw "contributed fn body or declaration span differs from its source"
  if checks.bodies.contains first.span.start then throw "duplicate physical method site"
  let site := MethodSite.mk ⟨pkg, modulePath, origin, m.target⟩ (through first close) checks.fileIndex opening.span close.span
  return (close.after, {checks with bodies := checks.bodies.insert first.span.start site})

private def checkFamily (f : File) (c : Cursor) (first : Token) (pkg : String) (modulePath : List String)
    (isPublic : Bool) (checks : SourceChecks) (decl : ScopedDeclaration) : Except String (Cursor × SourceChecks) := do
  unless decl.packageSource == pkg && decl.modulePath == modulePath do
    throw "function family declaration belongs to another physical module"
  if checks.flat && isPublic then throw "flat family declarations have implicit public visibility"
  unless decl.requiredVisibility.all (· == (checks.flat || isPublic)) do
    throw "function family visibility differs from its source"
  let after ← match decl.declaration with
    | .header tokens => expectSyntax f first.after tokens
    | .method m => return ← checkEditMethod f pkg modulePath none (c, checks) m
    | .contract signature domain => do
      let (after, selectors) ← checkSignature f first signature
      if (← f.next after).kind matches .word "domain" then
        let rows := domain.map fun key =>
          [.punctuation '('] ++ listLexemes (key.map fun (parts, span) => [.reference parts span]) ')'
        expectSyntax f after ([.ident "domain", .punctuation '('] ++ listLexemes rows ')' ++ [.punctuation ';'])
      else
        unless domain == [selectors] do throw "shorthand contract domain differs from the parameter selectors"
        expectExact f after (.punctuation ';')
  unless sameSpan f first after decl.span do throw "function family declaration span differs from its source"
  return (after, checks)

private def realizationForm (f : File) (head : Token) : Except String Bool := do
  let .word word := head.kind | return false
  let next ← f.next head.after
  if word == "let" then
    let op ← f.next next.after
    return match op.kind with | .symbol '=' => true | _ => false
  match next.kind with
  | .separator => return true
  | .symbol '(' =>
    let close ← untilSymbol f ')' next.after
    let op ← f.next close.after
    return match op.kind with | .symbol '-' => true | _ => false
  | _ => return false

/-- Compare each realization at its physical statement index. Other resource
statements contribute to the index, including compound contractions. Pure
value blocks contain their own language and are skipped as balanced groups. -/
def resourceBlock (f : File) (owner : ResourceOwner) : Nat → Cursor → List ResourceBranch → Nat →
    SourceChecks → Except String (Token × Nat × SourceChecks)
  | 0, _, _, _, _ => .error "resource scan exceeded its file extent"
  | fuel + 1, c, branches, index, checks => do
    let head ← f.next c
    match head.kind with
    | .eof => throw "unterminated resource function"
    | .symbol '}' =>
      if branches.isEmpty && checks.edits.isSome then throw "resource function has no final value block"
      return (head, index, checks)
    | .word "value" =>
      unless branches.isEmpty do throw "unexpected value return inside a resource branch"
      let start ← f.next head.after
      requireSymbol start '{'
      let body ← untilSymbol f '}' start.after
      let close ← f.next body.after
      requireSymbol close '}'
      let checks := if checks.edits.isSome then
        let site := ResourceStatementSite.mk owner branches index checks.fileIndex head.after (through start body) none none
        {checks with values := checks.values.insert start.span.start site}
      else checks
      return (close, index, checks)
    | .word "if" =>
      unless branches.length < Limits.sourceNesting do throw "resource branch nesting limit"
      let test ← f.next head.after
      let .word name := test.kind | throw "expected resource branch condition"
      let condition := ResourceCondition.ofWord name
      let openYes ← f.next test.after
      requireSymbol openYes '{'
      let (yes, yesLength, checks) ← resourceBlock f owner fuel openYes.after (⟨index, condition, true⟩ :: branches) 0 checks
      let otherwise ← expectIdentifier f yes.after "else"
      let openNo ← f.next otherwise.after
      requireSymbol openNo '{'
      let (no, noLength, checks) ← resourceBlock f owner fuel openNo.after (⟨index, condition, false⟩ :: branches) 0 checks
      let checks := if checks.edits.isSome then
        let site := ResourceStatementSite.mk owner branches index checks.fileIndex c (through head no)
          (some (openYes.span.end, no)) (some (yesLength, noLength))
        {checks with values := checks.values.insert head.span.start site}
      else checks
      resourceBlock f owner fuel no.after branches (index + 1) checks
    | .word "contract" | .word "contract_tree" =>
      let start ← untilSymbol f '{' head.after
      let endBlock ← untilSymbol f '}' start.after
      let checks := if checks.edits.isSome then
        let site := ResourceStatementSite.mk owner branches index checks.fileIndex c (through head endBlock) none none
        {checks with values := checks.values.insert head.span.start site}
      else checks
      resourceBlock f owner fuel endBlock.after branches (index + 1) checks
    | _ =>
      if ← (if checks.edits.isNone then realizationForm f head else pure false) then
        let some site := checks.calls.get? head.span.start | throw "physical realization missing from request"
        unless site.owner == owner && site.branches == branches && site.index == index do
          throw "realization belongs to another function or statement position"
        let mut cursor := c
        for lexeme in site.lexemes do cursor ← expectExact f cursor lexeme
        let last ← f.next cursor
        requireSymbol last ';'
        unless through head last == site.span do throw "realization statement span differs from source"
        return ← resourceBlock f owner fuel last.after branches (index + 1)
          {checks with calls := checks.calls.erase head.span.start}
      let last ← untilSymbol f ';' head.after
      let site := ResourceStatementSite.mk owner branches index checks.fileIndex c (through head last) none none
      let valueBinding ← match checks.edits, head.kind with
        | some _, .word "let" => do
          let name ← f.next head.after
          pure ((← f.next name.after).kind matches .symbol ':')
        | some _, .word "call" | some _, .word "runtime_space" | some _, .word "runtime_basis"
        | some _, .word "runtime_map" | some _, .word "space" | some _, .word "basis"
        | some _, .word "involution" | some _, .word "metric" | some _, .word "map"
        | some _, .word "vector" | some _, .word "unpack" | some _, .word "adjoint_into"
        | some _, .word "hermitian_diagonal" | some _, .word "tensor" | some _, .word "cache"
        | some _, .word "pack3" | some _, .word "contract3" | some _, .word "contract3_cached" => pure true
        | _, _ => pure false
      let checks := if valueBinding then
        {checks with values := checks.values.insert head.span.start site}
      else checks
      let checks := match checks.edits, head.kind with
        | some _, .word "fill" | some _, .word "store" | some _, .word "expect"
        | some _, .word "runtime_fill" | some _, .word "runtime_expect" =>
          {checks with cells := checks.cells.insert head.span.start site}
        | some _, .word "gemm" | some _, .word "runtime_gemm"
        | some _, .word "evaluate" | some _, .word "hermitian" =>
          {checks with products := checks.products.insert head.span.start site}
        | some _, .word "allocate" | some _, .word "runtime_allocate"
        | some _, .word "borrow" | some _, .word "runtime_borrow"
        | some _, .word "move" | some _, .word "runtime_move"
        | some _, .word "release" | some _, .word "runtime_release"
        | some _, .word "drop" | some _, .word "runtime_drop"
        | some _, .word "transpose" | some _, .word "copy" =>
          {checks with ownership := checks.ownership.insert head.span.start site}
        | _, _ => checks
      resourceBlock f owner fuel last.after branches (index + 1) checks

/-- An unregistered body can only be an ordinary or static-indexed function.
A named abstract selector or a nonempty requires clause makes an ordinary
body a dispatch method even when it is the only declaration of its name. -/
private def singletonOpening (f : File) (finite : Bool) : Nat → Token → Except String Token
  | 0, _ => throw "unterminated function family declaration"
  | fuel + 1, t => do
    match t.kind with
    | .symbol '{' => return t
    | .symbol ';' => throw "physical function family header or contract missing from request"
    | .symbol '}' | .eof => throw "incomplete function family declaration"
    | .symbol '!' =>
      -- An effect contract precedes the body. The singleton replay checks
      -- its contents against the parameters and the returned action.
      let start ← f.next t.after
      requireSymbol start '{'
      let stop ← untilSymbol f '}' start.after
      let body ← f.next stop.after
      requireSymbol body '{'
      return body
    | .symbol ':' =>
      unless finite do
        let first ← f.next t.after
        if first.kind matches .symbol '&' then
          let borrow ← expectIdentifier f first.after "mut"
          let stream ← f.next borrow.after
          unless stream.kind matches .word "StdOut" | .word "StdErr" do
            throw "expected a standard stream type"
          return ← singletonOpening f finite fuel (← f.next stream.after)
        let (parts, after) ← path f t.after
        if after.kind matches .symbol ',' | .symbol ')' then
          -- An integer type of a fixed width is a type and no selector, and
          -- so are an error type of one number, `IOError` and `String`.
          let name := parts.headD ""
          unless parts.length == 1 && (["Nat", "Int", "Bool", "Unit", "Scheme", "CInfScheme"].contains name ||
              (FixedInt.ofLabel? name).isSome || (ErrorCode.ofLabel? name).isSome || name == "IOError" ||
              name == "String") do
            throw "physical method with a dispatch selector missing from request"
        return ← singletonOpening f finite fuel after
    | .word "requires" =>
      let opening ← f.next t.after
      requireSymbol opening '('
      let close ← f.next opening.after
      unless close.kind matches .symbol ')' do throw "physical method with requirements missing from request"
      return ← singletonOpening f finite fuel (← f.next close.after)
    | _ => pure ()
    singletonOpening f finite fuel (← f.next t.after)

private def visibleItem : Kind → Bool
  | .word "fn" | .word "abstract" | .word "indexed" | .word "resource"
  | .word "mod" | .word "use" | .word "grant" | .word "delegation"
  | .word "transfer" | .word "contribution" => true
  | _ => false

/-- At an item boundary the closing brace belongs to an inline module. A
visibility modifier must introduce an item that admits public visibility. -/
private def itemStart (f : File) (scope : Scope) (flat : Bool) (t : Token) : Except String Bool := do
  if flat then
    return scope.place == .declaration && (t.kind matches .word "fn" | .word "abstract" | .word "subtype")
  if visibleItem t.kind then return true
  match t.kind with
  | .word "pub" =>
    return scope.place == .declaration && visibleItem (← f.next t.after).kind
  | .word "subtype" | .word "assemble" => return scope.place == .declaration
  | .symbol '}' => return scope.place == .declaration && scope.modules > 0
  | _ => return false

/-- Finite carriers and tables end at their body brace. Other indexed items
end at a semicolon outside every argument list, record and table. -/
def indexedEnd (f : File) (indexed : Token) : Except String Token := do
  let kind ← f.next indexed.after
  match kind.kind with
  | .word "finite" | .word "table" =>
    let opening ← untilSymbol f '{' kind.after
    untilSymbol f '}' opening.after
  | _ => untilSymbol f ';' kind.after

/-- The state of the exact-declaration scan between two steps: the cursor,
the lexical scope, the module path in reverse and the request. No step reads
the external modules found so far, so the scan collects them outside its state. -/
structure ScanState where
  cursor : Cursor
  scope : Scope
  reversedPath : List String
  checks : SourceChecks

/-- One step of the scan: the state after the next token, item or resource
function with the external module it declares, if any, or the request at the
end of the file. A declaration inside a function body cannot change the module
path. -/
def scanStep (f : File) (pkg : String) (s : ScanState) :
    Except String ((ScanState × Option (List String)) ⊕ SourceChecks) := do
  let ⟨c, scope, reversedPath, checks⟩ := s
  let t ← f.next c
  if let .eof := t.kind then
    unless scope.between && scope.modules == 0 do throw "unclosed source delimiter"
    return .inr checks
  let atDeclaration := scope.place == .declaration || scope.place == .afterPub
  let checks ← if atDeclaration && checks.edits.isSome && checks.unexpectedItem.isNone then do
    if ← itemStart f scope checks.flat t then pure checks else pure {checks with unexpectedItem := some t.span}
  else pure checks
  if atDeclaration then
    if let .word "mod" := t.kind then
      let name ← f.next t.after
      let .word child := name.kind | throw "expected module name"
      let delimiter ← f.next name.after
      let path := child :: reversedPath
      let checks := if checks.edits.isSome then
        let site := FiniteSite.mk pkg reversedPath.reverse (scope.place == .afterPub) checks.fileIndex c t.span .namespaceModule
        {checks with finiteSites := checks.finiteSites.insert t.span.start site}
      else checks
      match delimiter.kind with
      | .symbol ';' =>
        return .inl (⟨delimiter.after,
          {scope with place := .declaration}, reversedPath, checks⟩, some path.reverse)
      | .symbol '{' =>
        return .inl (⟨delimiter.after,
          {scope with place := .declaration, modules := scope.modules + 1}, path, checks⟩, none)
      | _ => throw "expected module body or semicolon"
    if let some edits := checks.edits then
      if let .word keyword := t.kind then
        if keyword == "use" then
          let site := FiniteSite.mk pkg reversedPath.reverse (scope.place == .afterPub) checks.fileIndex c t.span .namespaceImport
          return .inl (⟨t.after,
            (← ordinary scope t.kind), reversedPath,
            {checks with finiteSites := checks.finiteSites.insert t.span.start site}⟩, none)
        if keyword == "indexed" then
          let kind ← indexedSite f t
          let site := FiniteSite.mk pkg reversedPath.reverse (scope.place == .afterPub) checks.fileIndex c t.span kind
          let checks := {checks with finiteSites := checks.finiteSites.insert t.span.start site}
          let last ← indexedEnd f t
          return .inl (⟨last.after, {scope with place := .declaration}, reversedPath, checks⟩, none)
        if keyword == "assembly" then throw "retired assembly declaration"
        if keyword == "assemble" && (!checks.allowAssembly || scope.modules != 0 || scope.place == .afterPub) then
          throw "assemble is allowed only in the entry module of the root package"
        if keyword == "generic" || keyword == "method" ||
            (keyword == "abstract" && ((← f.next t.after).kind matches .word "method")) then
          throw "edition 2026 requires fn for a function family, method or contract"
        if keyword == "abstract" || keyword == "subtype" then
          if checks.flat && scope.place == .afterPub then throw "flat declarations have implicit visibility"
          let visible := scope.place == .afterPub || (checks.flat && keyword == "abstract")
          let site := FiniteSite.mk pkg reversedPath.reverse visible checks.fileIndex c t.span .hierarchy
          return .inl (⟨t.after,
            (← ordinary scope t.kind), reversedPath,
            {checks with finiteSites := checks.finiteSites.insert t.span.start site}⟩, none)
        if keyword == "fn" then
          if let some decl := edits.families[t.span.start]? then
            let (after, checks) ← checkFamily f c t pkg reversedPath.reverse (scope.place == .afterPub) checks decl
            let edits := {edits with families := edits.families.erase t.span.start}
            return .inl (⟨after,
              {scope with place := .declaration}, reversedPath, {checks with edits := some edits}⟩, none)
          let (target, next) ← path f t.after
          let key := (pkg, reversedPath.reverse, target)
          if target.length > 1 || edits.targets.contains key then
            throw "physical function family declaration missing from request"
          let finite := next.kind matches .symbol '<'
          if checks.flat && scope.place == .afterPub then
            throw "flat functions have implicit public visibility"
          if checks.singletonNames[key]?.any (fun previous => !finite || !previous) then
            throw "physical function overloads missing from request"
          let opening ← singletonOpening f finite (f.remaining t.after) next
          let close ← untilSymbol f '}' opening.after
          let checks := {checks with singletonNames := checks.singletonNames.insert key finite}
          let site := FiniteSite.mk pkg reversedPath.reverse (checks.flat || scope.place == .afterPub)
            checks.fileIndex c t.span (if finite then .finiteFunction else .singleton)
          let checks := {checks with finiteSites := checks.finiteSites.insert t.span.start site}
          return .inl (⟨close.after, {scope with place := .declaration}, reversedPath, checks⟩, none)
        if ["grant", "delegation", "transfer", "contribution"].contains keyword then
          let some h := edits.headers[t.span.start]? | throw "physical edit declaration missing from the request"
          unless h.packageSource == pkg && h.modulePath == reversedPath.reverse &&
              h.isPublic == (scope.place == .afterPub) do
            throw "edit declaration package, module or visibility differs from the source"
          let headerEnd ← expectSyntax f c h.lexemes
          let (after, checks) ← match h.contribution with
            | none => pure (headerEnd, checks)
            | some (name, methods) => do
              let (after, checks) ← methods.foldlM (checkEditMethod f pkg h.modulePath (some name)) (headerEnd, checks)
              pure (← expectExact f after (.punctuation '}'), checks)
          unless sameSpan f t after h.span do throw "edit declaration span differs from the source"
          return .inl (⟨after,
            {scope with place := .declaration}, reversedPath,
            {checks with edits := some {edits with headers := edits.headers.erase t.span.start}}⟩, none)
    else if let .word "indexed" := t.kind then
      if ← isExactHeader f t then
        let some h := checks.headers.get? t.span.start | throw "physical exact declaration missing from the request"
        unless h.packageSource == pkg && h.modulePath == reversedPath.reverse do
          throw "exact declaration belongs to another physical package or module"
        unless h.isPublic == (scope.place == .afterPub) do throw "exact declaration visibility differs from the source"
        let mut after := t.after
        for lexeme in h.lexemes do after ← expectExact f after lexeme
        let semi ← f.next after
        requireSymbol semi ';'
        unless through t semi == h.span do throw "exact declaration span differs from the source"
        return .inl (⟨semi.after,
          {scope with place := .declaration}, reversedPath,
          {checks with headers := checks.headers.erase t.span.start}⟩, none)
    if t.kind matches .word "resource" then
      let fnToken ← expectIdentifier f t.after "fn"
      let name ← f.next fnToken.after
      let .word fnName := name.kind | throw "expected resource function name"
      let owner := ResourceOwner.mk pkg reversedPath.reverse fnName t.span.start (scope.place == .afterPub)
      let start ← untilSymbol f '{' name.after
      let (close, _, checks) ← resourceBlock f owner (f.remaining start.after) start.after [] 0 checks
      let checks := if checks.edits.isSome then
        let site := ResourceStatementSite.mk owner [] 0 checks.fileIndex c (through t close) (some (start.span.end, close)) none
        {checks with values := checks.values.insert t.span.start site}
      else checks
      return .inl (⟨close.after, {scope with place := .declaration}, reversedPath, checks⟩, none)
  let next ← ordinary scope t.kind
  let path := if next.modules < scope.modules then reversedPath.drop 1 else reversedPath
  return .inl (⟨t.after, next, path, checks⟩, none)

/-- Scan a file in its lexical module, collecting external modules in source
order after `external`. Each step consumes one unit of the byte-derived budget
`fuel`. -/
def scanExact (f : File) (pkg : String) : Nat → ScanState → Array (List String) →
    Except String (Array (List String) × SourceChecks)
  | 0, _, _ => .error "exact declaration scan exceeded its file extent"
  | fuel + 1, s, external => do
    match ← scanStep f pkg s with
    | .inl (next, none) => scanExact f pkg fuel next external
    | .inl (next, some path) => scanExact f pkg fuel next (external.push path)
    | .inr checks => return (external, checks)

def mayHaveExactHeaders (text : String) : Bool :=
  text.contains "resource" ||
    (text.contains "indexed" && (text.contains "carrier" || text.contains "meadow" || text.contains "Affine" || text.contains "identity"))

/-- Scan one physical file through its reader. A proof may supply any reader
equal to `Reader.ofString` of the text. -/
def checkExactHeadersIn (f : File) (pkg : String) (path : List String)
    (checks : SourceChecks) : Except String (Array (List String) × SourceChecks) :=
  scanExact f pkg (f.input.utf8ByteSize + 1) ⟨{}, {}, path.reverse, checks⟩ #[]

def checkExactHeaders (text : String) (base : Nat) (pkg : String) (path : List String)
    (checks : SourceChecks) : Except String (Array (List String) × SourceChecks) :=
  checkExactHeadersIn (.ofText text base) pkg path checks

end VastitasKernel.AssemblyText
