import Std.Data.TreeMap.Basic

set_option autoImplicit false

/-! Read the fields that identify a package and select its edition in a Vastitas
manifest. All leaves of this manifest schema are strings. Table headers,
dotted keys and inline tables can address the same fields. -/
namespace VastitasKernel.ManifestMetadata

structure Metadata where
  name : String
  version : String
  edition : String
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

/-- Byte-indexed operations used by the TOML reader. Public compilation uses the native UTF-8 operations. -/
structure Reader where
  utf8ByteSize : Nat
  peek : String.Pos.Raw → Option Char
  next : String.Pos.Raw → String.Pos.Raw
  skip : (Char → Bool) → String.Pos.Raw → String.Pos.Raw
  extract : String.Pos.Raw → String.Pos.Raw → String

@[inline] def Reader.ofString (text : String) : Reader :=
  ⟨text.utf8ByteSize, String.Pos.Raw.get? text, String.Pos.Raw.next text,
   String.Pos.Raw.nextWhile text, String.Pos.Raw.extract text⟩

private abbrev Parse := ReaderT Reader (StateT String.Pos.Raw Option)

private def peek : Parse (Option Char) := do
  return (← read).peek (← get)

private def take : Parse Char := do
  let text ← read
  let pos ← get
  let some c := text.peek pos | failure
  set (text.next pos)
  return c

private def accept (c : Char) : Parse Bool := do
  if (← peek) == some c then
    discard take
    return true
  return false

private def skipWhile (f : Char → Bool) : Parse Unit := do
  set ((← read).skip f (← get))

private def space : Parse Unit := skipWhile fun c => c == ' ' || c == '\t'

private def newline : Parse Bool := do
  if ← accept '\r' then
    guard (← accept '\n')
    return true
  return ← accept '\n'

private def comment : Parse Unit := do
  if ← accept '#' then skipWhile fun c => c != '\n' && c != '\r'

private def hex (count : Nat) : Parse Char := do
  let mut n := 0
  for _ in [:count] do
    let c ← take
    let digit ← if c.isDigit then pure (c.toNat - '0'.toNat)
      else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
      else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
      else failure
    n := n * 16 + digit
  guard (n ≤ 0x10ffff && !(0xd800 ≤ n && n ≤ 0xdfff))
  return Char.ofNat n

private def escape (multi : Bool) : Parse (Option Char) := do
  if multi then
    let before ← get
    space
    if ← newline then
      let text ← read
      for _ in [:text.utf8ByteSize - (← get).byteIdx + 1] do
        space
        unless ← newline do break
      return none
    guard ((← get).byteIdx == before.byteIdx)
  match ← take with
  | 'b' => return some (Char.ofNat 8)
  | 't' => return some '\t'
  | 'n' => return some '\n'
  | 'f' => return some (Char.ofNat 12)
  | 'r' => return some '\r'
  | '"' => return some '"'
  | '\\' => return some '\\'
  | 'u' => return some (← hex 4)
  | 'U' => return some (← hex 8)
  | _ => failure

private def quoted (allowMulti : Bool) : Parse String := do
  let q ← take
  guard (q == '"' || q == '\'')
  let mut multi := false
  if ← accept q then
    if !(← accept q) then return ""
    guard allowMulti
    multi := true
    discard newline
  let text ← read
  let mut value := ""
  for _ in [:text.utf8ByteSize - (← get).byteIdx + 1] do
    let start ← get
    let stop := text.skip (fun c =>
      c != q && (q != '"' || c != '\\') && c ≥ ' ' && c != Char.ofNat 127) start
    value := value ++ text.extract start stop
    set stop
    if ← accept q then
      if !multi then return value
      if !(← accept q) then value := value.push q; continue
      if !(← accept q) then value := (value.push q).push q; continue
      for _ in [:2] do
        if ← accept q then value := value.push q
      return value
    if q == '"' && (← accept '\\') then
      if let some c ← escape multi then value := value.push c
    else if ← accept '\t' then value := value.push '\t'
    else
      guard multi
      guard (← newline)
      value := value.push '\n'
  failure

private def bareKey (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_'

private def key : Parse String := do
  space
  if (← peek).any fun c => c == '"' || c == '\'' then return ← quoted false
  let text ← read
  let start ← get
  let stop := text.skip bareKey start
  guard (start.byteIdx < stop.byteIdx)
  set stop
  return text.extract start stop

structure Written where
  text : String
  start : Nat
  stop : Nat
  deriving BEq

structure Dependency where
  alias : Written
  path : Written

/-- Key segments stay separate so quoted TOML keys containing periods cannot introduce a nested role. -/
inductive Field where
  | root | package | name | version | edition | sourceRoot
  | dependencies | dependency (alias : Written) | dependencyPath (alias : Written)
  | geometry | setting (name : String) | role (key : List String)
  deriving BEq

inductive TableForm where
  | implicitParent | header | dotted | inlineTable

abbrev Tables := Std.TreeMap (List String) TableForm

/-- Absolute key segments identify a table even when its spelling or source span changes. -/
private def recordTable (tables : Tables) (field : Field) (form : TableForm) : Option Tables := do
  let key ← match field with
    | .package => some ["package"]
    | .dependencies => some ["dependencies"]
    | .dependency alias => some ["dependencies", alias.text]
    | .geometry => some ["geometry_compat"]
    | .setting name => some ["geometry_compat", name]
    | _ => none
  match tables.get? key, form with
  | none, _ | some .implicitParent, .header => return tables.insert key form
  | some .inlineTable, _ => none
  | some _, .implicitParent | some .dotted, .dotted => return tables
  | _, _ => none

private def path (base : Field) (tables : Tables) (parentForm : TableForm) : Parse (Field × Tables) := do
  let mut field := base
  let mut tables := tables
  let text ← read
  for _ in [:text.utf8ByteSize - (← get).byteIdx + 1] do
    space
    let beginKey ← get
    let name ← key
    let endKey ← get
    field ← match field with
      | .root => match name with
        | "package" => pure .package | "dependencies" => pure .dependencies | "geometry_compat" => pure .geometry
        | _ => failure
      | .dependencies => pure (.dependency ⟨name, beginKey.byteIdx, endKey.byteIdx⟩)
      | .dependency alias => do guard (name == "path"); pure (.dependencyPath alias)
      | .geometry =>
        pure (if name == "scheme" || name == "smooth" then .setting name else .role [name])
      | .setting setting => pure (.role [setting, name])
      | .role _ | .dependencyPath _ => failure
      | .package => match name with
        | "name" => pure .name | "version" => pure .version | "edition" => pure .edition | "root" => pure .sourceRoot
        | _ => failure
      | .name | .version | .edition | .sourceRoot => failure
    space
    unless ← accept '.' do return (field, tables)
    let some updated := recordTable tables field parentForm | failure
    tables := updated
  failure

structure Document where
  metadata : Metadata
  paths : Std.TreeMap String Dependency
  geometry : Option (List (List String × Written))

structure Declarations where
  deps : Std.TreeMap String (Option Dependency) := {}
  geometry : Option (List (List String × Written)) := none

private def Declarations.table (d : Declarations) : Field → Declarations
  | .dependency alias => {d with deps := d.deps.insertIfNew alias.text none}
  | .geometry | .setting _ => {d with geometry := some (d.geometry.getD [])}
  | _ => d

private def Declarations.leaf (d : Declarations) (field : Field) (value : Written) : Option Declarations := do
  match field with
  | .dependencyPath alias =>
    guard ((d.deps.get? alias.text).join.isNone)
    return {d with deps := d.deps.insert alias.text (some ⟨alias, value⟩)}
  | .role key =>
    let rows := d.geometry.getD []
    -- Exactly 21 roles exist in a complete profile, so the duplicate check is bounded.
    guard (rows.length < 21 && !(rows.any (fun row => row.1 == key)))
    return {d with geometry := some ((key, value) :: rows)}
  | .dependencies | .dependency _ | .geometry | .setting _ => failure
  | _ => return d

/-- Parser state at a table, key, or line boundary. The position is the UTF-8 byte cursor. -/
structure Cursor where
  tableField : Field := .root
  inlineTables : List Field := []
  tables : Tables := {}
  name : Option String := none
  version : Option String := none
  edition : Option String := none
  hasSourceRoot : Bool := false
  decls : Declarations := {}
  endValue : Bool := false

/-- Use the same UTF-8 search in compiled code and a reducible character test in proofs. -/
def containsNul (s : String) : Bool := decide (Char.ofNat 0 ∈ s.toList)

def containsNulUtf8 (s : String) : Bool := s.contains (Char.ofNat 0)

@[csimp] theorem containsNul_eq_utf8 : containsNul = containsNulUtf8 := by
  funext s
  exact String.contains_char_eq.symm

@[specialize] private def next {α : Type} (yieldAt : Option Field → Cursor → α) (done_ : Cursor → α) (s : Cursor) : Parse α := do
  space
  if s.endValue then
    match s.inlineTables with
    | _ :: rest =>
      if ← accept '}' then return yieldAt none {s with inlineTables := rest}
      guard (← accept ',')
    | [] =>
      comment
      if (← peek).isNone then return done_ s
      guard (← newline)
    return yieldAt none {s with endValue := false}
  if s.inlineTables.isEmpty then
    comment
    if (← peek).isNone then return done_ s
    if ← newline then return yieldAt none s
    if ← accept '[' then
      let (field, parents) ← path .root s.tables .implicitParent
      guard (← accept ']')
      let some tables := recordTable parents field .header | failure
      return yieldAt (some field) {s with tableField := field, tables, decls := s.decls.table field, endValue := true}
  let (field, parents) ← path (s.inlineTables.headD s.tableField) s.tables .dotted
  guard (← accept '=')
  space
  if ← accept '{' then
    let some tables := recordTable parents field .inlineTable | failure
    let s := {s with tables, decls := s.decls.table field}
    space
    if ← accept '}' then return yieldAt (some field) {s with endValue := true}
    return yieldAt (some field) {s with inlineTables := field :: s.inlineTables}
  guard (field != .package)
  let start ← get
  let value ← quoted true
  let s := {s with tables := parents, endValue := true}
  match field with
  | .name =>
    guard s.name.isNone
    return yieldAt (some field) {s with name := some value}
  | .version =>
    guard s.version.isNone
    return yieldAt (some field) {s with version := some value}
  | .edition =>
    guard s.edition.isNone
    return yieldAt (some field) {s with edition := some value}
  | .sourceRoot =>
    guard (!s.hasSourceRoot && !value.isEmpty && !containsNul value)
    return yieldAt (some field) {s with hasSourceRoot := true}
  | field =>
    let some decls := s.decls.leaf field ⟨value, start.byteIdx, (← get).byteIdx⟩ | failure
    return yieldAt (some field) {s with decls}

/-- One transition of the manifest reader, including the physical end position. -/
def Cursor.stepWith (input : Reader) (s : Cursor) (pos : String.Pos.Raw) :=
  ((next (fun _ => ForInStep.yield) ForInStep.done s).run input).run pos

/-- Return the field whose table or value this transition visited. The trace producer
uses it to propose changes only along that key. Cursor.stepWith checks the proposal. -/
def Cursor.stepWithField (text : String) (s : Cursor) (pos : String.Pos.Raw) :
    Option ((ForInStep Cursor × Option Field) × String.Pos.Raw) :=
  ((next (fun key state => (.yield state, key)) (fun state => (.done state, none)) s).run
    (Reader.ofString text)).run pos

@[inline] def Cursor.step (text : String) := Cursor.stepWith (Reader.ofString text)

def Cursor.scanWith (input : Reader) : Nat → Cursor → String.Pos.Raw → Option (Cursor × String.Pos.Raw)
  | 0, s, pos => some (s, pos)
  | n + 1, s, pos => do
    let (step, endPos) ← Cursor.stepWith input s pos
    match step with
    | .done final => some (final, endPos)
    | .yield updated => Cursor.scanWith input n updated endPos

@[inline] def Cursor.scan (text : String) := Cursor.scanWith (Reader.ofString text)

private def finish (s : Cursor) : Parse Document := do
  guard (s.inlineTables.isEmpty && (← peek).isNone && s.hasSourceRoot)
  let some packageName := s.name | failure
  let some packageVersion := s.version | failure
  let some packageEdition := s.edition | failure
  let mut paths := {}
  for (alias, path) in s.decls.deps do
    let some value := path | failure
    paths := paths.insert alias value
  return ⟨⟨packageName, packageVersion, packageEdition⟩, paths, s.decls.geometry⟩

def Cursor.startWith? (input : Reader) : Option String.Pos.Raw :=
  (((accept '\uFEFF').run input).run 0).map (·.2)

@[inline] def Cursor.start? (text : String) := Cursor.startWith? (Reader.ofString text)

def Cursor.documentWith? (input : Reader) (s : Cursor) (pos : String.Pos.Raw) : Option Document :=
  ((finish s).run input).run' pos

@[inline] def Cursor.document? (text : String) := Cursor.documentWith? (Reader.ofString text)

def readDocument? (text : String) : Option Document := do
  let pos ← Cursor.start? text
  let (final, endPos) ← Cursor.scan text (text.utf8ByteSize + 2) {} pos
  Cursor.document? text final endPos

def read? (text : String) : Option Metadata := (readDocument? text).map (·.metadata)

end VastitasKernel.ManifestMetadata
