import cli.Verification.Coverage
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-! The audit of a Lean4export declaration closure, independent of the checker
that replays it. It reads the records once and uses memory linear in them.
Every index is dense and refers only backwards. Every declaration is safe, has
a reviewed shape and is declared once. The only axioms are the standard ones. -/
namespace Vastitas.Host.Verification

inductive Part where
  | str (text : String)
  | num (n : Nat)
  deriving BEq, Hashable

/-- A name as a root of the exporter: string components in «», numeric ones
bare. A string component that contains `»` has no spelling. -/
def root (parts : List Part) : Except String String := do
  let part := fun
    | .str text => if text.contains '»' then
        throw "unsupported escape in a mutual declaration name" else pure s!"«{text}»"
    | .num n => pure (toString n)
  return String.intercalate "." (← parts.mapM part)

/-- Bounds on the extra roots of all export passes: their number, and their
bytes with one separator each. -/
def maxRoots := 2048
def maxRootBytes := 65536

def unsupportedSize := "unsupported size of mutual closure"

structure Closure where
  records : Nat
  expressions : Nat
  declarations : Nat
  references : Nat

def Closure.fields (c : Closure) : Array (String × Json) := #[
  ("records", .nat c.records),
  ("expressions", .nat c.expressions),
  ("declarations", .nat c.declarations),
  -- `finish` has found each of them exactly once.
  ("standard_axioms", .arr #[.str "Classical.choice", .str "Quot.sound", .str "propext"]),
  ("closed_references", .nat c.references)]

/-- What an export must declare. In a sealed certificate the only declaration
after the `prefix_` records of the authority is this theorem, and the constant
`goal` is its type. -/
structure Subject where
  name : List String
  kind : String
  suffix : Option (Nat × List String) := none

/-- A dotted name of string components. -/
def dotted (name : String) : List String := name.splitOn "."

/-- Names form a tree of edges from a parent to a component, so deep names
stay linear in the records. Index 0 is the anonymous name. -/
structure Inspector where
  names : Array (Nat × Part) := #[(0, .num 0)]
  indices : Std.HashMap (Nat × Part) Nat := {}
  /-- By name index, 1 for a name that a declaration or expression uses. -/
  referenced : ByteArray := ByteArray.empty.push 0
  /-- The kinds of the declarations by name index. -/
  declared : Std.HashMap Nat String := {}
  /-- `Level.zero` is implicit. -/
  levels : Nat := 1
  expressions : Nat := 0
  records : Nat := 0
  axioms : Nat := 0
  goal : Option Nat := none
  /-- The expressions that are the goal constant. -/
  goals : Std.HashSet Nat := {}
  proved : Bool := false
  natLiteral : Bool := false
  stringLiteral : Bool := false

private abbrev Audit := EStateM String Inspector

@[inline] private def require (ok : Bool) (message : String) : Audit Unit :=
  unless ok do throw message

private def dangling := "dangling or noncanonical index"
private def ambiguous := "unknown or ambiguous fields"

/-- Only natural numbers of 64 bits are indices or counts. -/
private def natural : Json → Option Nat
  | .nat n => if n < 2 ^ 64 then some n else none
  | _ => none

private def index (j : Json) (bound : Nat) : Audit Nat := do
  let .nat n := j | throw dangling
  if n < bound then return n else throw dangling

private def nameIndex (j : Json) : Audit Nat := do index j (← get).names.size
private def expression (j : Json) : Audit Unit := do discard (index j (← get).expressions)
private def level (j : Json) : Audit Unit := do discard (index j (← get).levels)

private def refer (j : Json) : Audit Unit := do
  let i ← nameIndex j
  modify fun s => { s with referenced := s.referenced.set! i 1 }

private def elements (j : Json) (reason := dangling) : Audit (Array Json) := do
  let .arr items := j | throw reason
  return items

def Inspector.find (s : Inspector) (name : List String) : Option Nat :=
  name.foldlM (fun parent text => s.indices[(parent, Part.str text)]?) 0

private def baseFields := ["name", "type", "levelParams"]

/-- The fields of each declaration kind besides `baseFields`. -/
private def declarationFields : String → List String
  | "def" => ["value", "hints", "safety", "all"]
  | "thm" => ["value", "all"]
  | "opaque" => ["value", "isUnsafe", "all"]
  | "axiom" => ["isUnsafe"]
  | "quot" => ["kind"]
  | "types" => ["all", "ctors", "numParams", "numIndices", "numNested", "isRec", "isReflexive",
      "isUnsafe"]
  | "ctors" => ["induct", "cidx", "numParams", "numFields", "isUnsafe"]
  | "recs" => ["all", "rules", "numParams", "numIndices", "numMotives", "numMinors", "k",
      "isUnsafe"]
  | _ => []

/-- The proof of the goal, with no universe parameter and no other member of
its block. -/
private def provesGoal (s : Inspector) (subject : Subject) (kind : String) (ident : Nat)
    (node : Json) : Bool :=
  kind == "thm" && s.find subject.name == some ident && !s.proved &&
  (natural (node.get "type")).any s.goals.contains && node.get "levelParams" == .arr #[] &&
  (node.get "all" == .arr #[] || node.get "all" == .arr #[.nat ident])

private def declaration (subject : Subject) (kind : String) (node : Json) : Audit Unit := do
  if !node.hasFields (baseFields ++ declarationFields kind) then
    throw s!"unsupported declaration fields for {kind}"
  if kind == "quot" then
    require ((node.get "kind").str?.any ["type", "ctor", "lift", "ind"].contains)
      "unknown quotient primitive"
  if kind == "def" then
    let hints := node.get "hints"
    require (hints == .str "opaque" || hints == .str "abbrev" ||
        (hints.hasFields ["regular"] && (natural (hints.get "regular")).isSome))
      "invalid reducibility hints"
  let ident ← nameIndex (node.get "name")
  let s ← get
  if subject.suffix.any (s.records > ·.1) then
    require (provesGoal s subject kind ident node)
      "unexpected declaration or proof subject after authority"
    modify fun s => { s with proved := true }
  require (ident > 0 && !s.declared.contains ident) "duplicate or anonymous declaration"
  modify fun s => { s with declared := s.declared.insert ident kind }
  expression (node.get "type")
  for u in ← elements (node.get "levelParams") do discard (nameIndex u)
  if ["def", "thm", "opaque"].contains kind then expression (node.get "value")
  require ((node.get? "isUnsafe").all (· == .bool false) &&
      (node.get? "safety").all (· == .str "safe"))
    "unsafe or partial declaration"
  for field in ["all", "ctors"] do
    if let some names := node.get? field then
      for i in ← elements names do refer i
  if let some induct := node.get? "induct" then refer induct
  if let some rules := node.get? "rules" then
    for rule in ← elements rules ambiguous do
      require (rule.hasFields ["ctor", "nfields", "rhs"]) ambiguous
      refer (rule.get "ctor")
      expression (rule.get "rhs")
  if kind == "axiom" then
    -- The state of the earlier checks must not live here, or each insertion
    -- would copy the declarations.
    let known ← get
    require (Toolchain.axioms.any fun name => known.find (dotted name) == some ident)
      "nonstandard or ambiguously named axiom"
    modify fun s => { s with axioms := s.axioms + 1 }

private def nameRecord (subject : Subject) (node : Json) (kind : String) (value : Json) :
    Audit Unit := do
  require (node.hasFields ["in", kind]) ambiguous
  let s ← get
  require (node.get "in" == .nat s.names.size && (kind == "str" || kind == "num"))
    "invalid name record"
  let component := if kind == "str" then "str" else "i"
  require (value.hasFields ["pre", component]) ambiguous
  let part ← match kind, value.get component with
    | "str", .str text => pure (Part.str text)
    | "num", .nat n => if n < 2 ^ 64 then pure (Part.num n) else throw "invalid name component"
    | _, _ => throw "invalid name component"
  let edge := (← nameIndex (value.get "pre"), part)
  require (!s.indices.contains edge) "duplicate structured name"
  -- Read the size before the push: a later use of the old array copies it.
  let next := s.names.size
  modify fun s => { s with
    names := s.names.push edge
    indices := s.indices.insert edge next
    referenced := s.referenced.push 0 }
  -- Look for the goal only at a name that ends in its last component.
  if let some (_,goal) := subject.suffix then
    if (goal.getLast?.map Part.str) == some part then
      modify fun s => if s.goal.isNone then { s with goal := s.find goal } else s

private def levelRecord (node : Json) (kind : String) (value : Json) : Audit Unit := do
  require (node.hasFields ["il", kind]) ambiguous
  require (node.get "il" == .nat (← get).levels) "duplicate or skipped universe index"
  match kind with
  | "param" => discard (nameIndex value)
  | "succ" => level value
  | "max" | "imax" =>
    let .arr #[a,b] := value | throw "invalid universe expression"
    level a
    level b
  | _ => throw s!"unsupported universe {kind}"
  modify fun s => { s with levels := s.levels + 1 }

private def binders := ["default", "implicit", "strictImplicit", "instImplicit"]

private def expressionRecord (subject : Subject) (node : Json) (kind : String) (value : Json) :
    Audit Unit := do
  require (node.hasFields ["ie", kind]) ambiguous
  require (node.get "ie" == .nat (← get).expressions) "duplicate or skipped expression index"
  match kind with
  | "app" =>
    require (value.hasFields ["fn", "arg"]) ambiguous
    expression (value.get "fn")
    expression (value.get "arg")
  | "const" =>
    require (value.hasFields ["name", "us"]) ambiguous
    refer (value.get "name")
    let us ← elements (value.get "us")
    if subject.suffix.isSome && us.isEmpty then
      modify fun s => if s.goal.any (value.get "name" == .nat ·) then
        { s with goals := s.goals.insert s.expressions } else s
    for u in us do level u
  | "lam" | "forallE" =>
    require (value.hasFields ["name", "type", "body", "binderInfo"]) ambiguous
    require ((value.get "binderInfo").str?.any binders.contains) "unknown binder"
    discard (nameIndex (value.get "name"))
    expression (value.get "type")
    expression (value.get "body")
  | "letE" =>
    require (value.hasFields ["name", "type", "value", "body", "nondep"]) ambiguous
    discard (nameIndex (value.get "name"))
    expression (value.get "type")
    expression (value.get "body")
    expression (value.get "value")
  | "proj" =>
    require (value.hasFields ["idx", "struct", "typeName"]) ambiguous
    require (natural (value.get "idx")).isSome "invalid projection index"
    refer (value.get "typeName")
    expression (value.get "struct")
  | "sort" => level value
  | "bvar" => require (natural value).isSome "invalid de Bruijn index"
  | "natVal" =>
    require (value.str?.any fun text => !text.isEmpty && text.all Char.isDigit) "invalid literal"
    modify fun s => { s with natLiteral := true }
  | "strVal" =>
    require value.str?.isSome "invalid literal"
    modify fun s => { s with stringLiteral := true }
  | _ => throw s!"unsupported expression {kind}"
  modify fun s => { s with expressions := s.expressions + 1 }

private def declarationRecord (subject : Subject) (node : Json) (kind : String) (value : Json) :
    Audit Unit := do
  require (node.hasFields [kind]) ambiguous
  if ["axiom", "def", "thm", "opaque", "quot"].contains kind then
    declaration subject kind value
  else if kind == "inductive" then
    require (subject.suffix.all ((← get).records ≤ ·.1)) "inductive declaration after authority"
    require (value.hasFields ["types", "ctors", "recs"]) ambiguous
    let .obj groups := value | throw ambiguous
    for (group,items) in groups do
      let .arr items := items | throw s!"unsupported declaration fields for {group}"
      for item in items do declaration subject group item
  else throw s!"unsupported declaration {kind}"

/-- One record. The indices `in`, `il` and `ie` tell the groups apart, and
exactly one other field holds the content. -/
def inspect (subject : Subject) (node : Json) : EStateM String Inspector Unit := do
  modify fun s => { s with records := s.records + 1 }
  if (← get).records == 1 then
    -- The pinned bytes begin with the identity of the exporter.
    return ← require (node.hasFields ["meta"]) ambiguous
  let .obj fields := node | throw "ambiguous record"
  let #[(kind,value)] := fields.filter fun (key,_) => key != "ie" && key != "in" && key != "il"
    | throw "ambiguous record"
  if (node.get? "in").isSome then nameRecord subject node kind value
  else if (node.get? "il").isSome then levelRecord node kind value
  else if (node.get? "ie").isSome then expressionRecord subject node kind value
  else declarationRecord subject node kind value

private partial def Inspector.parts (s : Inspector) (i : Nat) (tail : List Part := []) :
    List Part :=
  if i == 0 then tail else
  let (parent,part) := s.names[i]?.getD (0, .num 0)
  s.parts parent (part :: tail)

private def partText : Part → String
  | .str text => text
  | .num n => toString n

/-- Names that the records use and do not declare. -/
private def Inspector.missing (s : Inspector) : Array Nat := Id.run do
  let mut out := #[]
  for i in [:s.referenced.size] do
    if s.referenced[i]! == 1 && !s.declared.contains i then out := out.push i
  return out

/-- Close the audit. With `partial_`, missing declarations are returned as
further roots within their bounds. Otherwise the closure must be complete. -/
def Inspector.finish (s : Inspector) (subject : Subject) (partial_ := false) :
    Except String (Closure × Array String) := do
  let need := fun (ok : Bool) (message : String) => if ok then pure () else throw message
  let missing := s.missing
  let mut roots := #[]
  if partial_ then
    need (missing.size ≤ maxRoots) unsupportedSize
    let mut bytes := 0
    for i in missing do
      let name ← root (s.parts i)
      bytes := bytes + name.utf8ByteSize + 1
      need (bytes < maxRootBytes) unsupportedSize
      roots := roots.push name
  else if !missing.isEmpty then
    let shown := (missing.toList.take 3).map fun i =>
      String.intercalate "." ((s.parts i).map partText)
    throw s!"missing {missing.size} transitive declarations, including {String.intercalate ", " shown}"
  let declared := fun name => (s.find [name]).any s.declared.contains
  need ((!s.natLiteral || declared "Nat") && (!s.stringLiteral || declared "String"))
    "missing literal type"
  -- A name is declared once, so three standard axioms are all of them.
  need (s.axioms == Toolchain.axioms.length) "missing or duplicated standard axiom"
  need (((s.find subject.name).bind (s.declared[·]?)) == some subject.kind)
    "missing required declaration"
  need (subject.suffix.isNone || s.proved) "missing proof of the current obligation"
  return ({
    records := s.records, expressions := s.expressions, declarations := s.declared.size
    references := s.referenced.foldl (fun n used => n + used.toNat) 0 }, roots)

/-- Records that arrive in blocks. `data` holds the unfinished record from
`start`, which has no line feed yet. -/
structure Stream where
  inspector : Inspector := {}
  data : ByteArray := .empty
  start : Nat := 0

private partial def lineFeed (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] == 10 then i else lineFeed b (i + 1)) else i

private partial def records (subject : Subject) (data : ByteArray) (start scanned : Nat) :
    Audit Nat := do
  let stop := lineFeed data scanned
  if stop ≥ data.size then return start
  match Json.parseRange data start stop with
  | .ok node => inspect subject node
  | .error e => throw (if e == Json.duplicate then e else "invalid JSON record: " ++ e)
  records subject data (stop + 1) (stop + 1)

def Stream.feed (s : Stream) (subject : Subject) (block : ByteArray) : Except String Stream :=
  let ⟨inspector,data,start⟩ := s
  let data := if start == data.size then .empty
    else if start == 0 then data else data.extract start data.size
  let scanned := data.size
  let data := if data.isEmpty then block else block.copySlice 0 data data.size block.size false
  match (records subject data 0 scanned).run inspector with
  | .ok start inspector => .ok ⟨inspector,data,start⟩
  | .error e _ => .error e

def Stream.finish (s : Stream) (subject : Subject) (partial_ := false) :
    Except String (Closure × Array String) := do
  if s.start < s.data.size then throw "unterminated record"
  s.inspector.finish subject partial_

/-- The first block must be the pinned export of the standard axioms. -/
def Stream.begin (subject : Subject) (block : ByteArray) : Except String Stream := do
  if block != standard then throw "standard axiom closure mismatch"
  Stream.feed {} subject block

/-- Audit the export in a file. -/
def inspectFile (path : Path) (subject : Subject) (partial_ := false) :
    IO (Closure × Array String) := do
  let reading := fun _ : Unit => "cannot read the export"
  let fd ← context (Files.openInput path) fun _ => "cannot open the export"
  try
    let mut stream ← IO.ofExcept
      (Stream.begin subject (← context (Files.readUpTo fd standard.size) reading))
    repeat
      checkInterrupt
      let some block ← context (Process.read fd 65536) reading | continue
      if block.isEmpty then break
      stream ← IO.ofExcept (stream.feed subject block)
    IO.ofExcept (stream.finish subject partial_)
  finally Process.close fd

end Vastitas.Host.Verification
