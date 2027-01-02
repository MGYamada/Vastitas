import cli.Frontend.Inputs

/-! Write wire 10 in declaration order without constructing a JSON tree.
The same encoder counts first (stopping at the byte limit), then writes
into a single buffer of exactly that size. Strings are escaped as UTF-8,
including the original source text, labels, and arbitrary Unix filenames. -/
namespace Vastitas.Frontend.Wire

private structure Output where
  bound : Nat
  size : Nat := 0
  bytes : Option ByteArray := none

private abbrev Write := EStateM Unit Output Unit

private def emit (encode : Write) (bound : Nat) : Option ByteArray := do
  let .ok _ count := encode.run { bound } | none
  let .ok _ out := encode.run { bound := count.size, bytes := some (.emptyWithCapacity count.size) }
    | none
  guard (out.size == count.size)
  out.bytes

@[inline] private def slice (src : ByteArray) (start len : Nat) : Write := fun out =>
  let size := out.size + len
  if size > out.bound then .error () out else
  let bytes := out.bytes.map fun b => src.copySlice start b out.size len
  .ok () { out with bytes, size }

@[inline] private def raw (s : String) : Write := fun out =>
  if out.bytes.isNone then
    let size := out.size + s.utf8ByteSize
    if size > out.bound then .error () out else .ok () { out with size }
  else slice s.toUTF8 0 s.utf8ByteSize out

private def escape (b : UInt8) : String :=
  match b with
  | 8 => "\\b"
  | 9 => "\\t"
  | 10 => "\\n"
  | 12 => "\\f"
  | 13 => "\\r"
  | 34 => "\\\""
  | 92 => "\\\\"
  | _ =>
    let hex := "0123456789abcdef".toUTF8
    String.fromUTF8! (("\\u00".toUTF8.push hex[b.toNat / 16]!).push hex[b.toNat % 16]!)

-- Find a contiguous run before entering the output monad.
private def plainEnd (bytes : ByteArray) (i : Nat) : Nat :=
  if h : i < bytes.size then
    let b := bytes[i]
    if b < 32 || b == 34 || b == 92 then i else plainEnd bytes (i+1)
  else i
termination_by bytes.size - i

private def string (s : String) : Write := do
  raw "\""
  let bytes := s.toUTF8
  let mut start := 0
  while start < bytes.size do
    let i := plainEnd bytes start
    if i > start then slice bytes start (i-start)
    if i == bytes.size then break
    raw (escape bytes[i]!)
    start := i+1
  raw "\""

private def nat (n : Nat) : Write := raw (toString n)

private def array (items : Array α) (write : α → Write) : Write := do
  raw "["
  for item in items, i in [:items.size] do
    if i > 0 then raw ","
    write item
  raw "]"

private def optional (v : Option α) (write : α → Write) : Write :=
  match v with
  | some x => write x
  | none => raw "null"

-- The keys and the tag values are fixed literals. All source strings go
-- through `string`, even when the lexer already restricted their alphabet.
@[inline] private def field (key : String) (write : Write) : Write := do
  raw (",\"" ++ key ++ "\":")
  write

@[inline] private def first (key : String) (write : Write) : Write := do
  raw ("{\"" ++ key ++ "\":")
  write

@[inline] private def tag (kind : String) : Write :=
  raw ("{\"kind\":\"" ++ kind ++ "\"")

private def span (s : Span) : Write := do
  first "start" (nat s.start)
  field "end" (nat s.stop)
  field "line" (nat s.line)
  field "column" (nat s.column)
  raw "}"

private def location (s : Span) : Write := field "span" (span s)

private def path (p : Path) : Write := do
  first "path" (array p.parts string)
  location p.span
  raw "}"

private def binder (b : Binder) : Write := do
  match b with
  | .category name schema s =>
    tag "category"
    field "name" (string name)
    field "schema" (path schema)
    location s
  | .object name category s =>
    tag "object"
    field "name" (string name)
    field "category" (string category)
    location s
  | .monadObject name monad s =>
    tag "monad_object"
    field "name" (string name)
    field "monad" (string monad)
    location s
  | .canonical name domain s =>
    tag "canonical"
    field "name" (string name)
    field "domain" (path domain)
    location s
  | .metricOn name object s =>
    tag "metric_on"
    field "name" (string name)
    field "object" (string object)
    location s
  | .nondegenerate name metric cotangent tangent s =>
    tag "nondegenerate"
    field "name" (string name)
    field "metric" (string metric)
    field "cotangent" (path cotangent)
    field "tangent" (path tangent)
    location s
  raw "}"

private def index (i : Index) : Write := do
  match i with
  | .name name => tag "name"; field "name" (string name)
  | .base ring => tag "base"; field "ring" (string ring)
  raw "}"

private def argument (a : Argument) : Write := do
  match a with
  | .name reference => tag "name"; field "reference" (path reference)
  | .natural value => tag "natural"; field "value" (string value)
  raw "}"

private partial def ty (t : Ty) : Write := do
  match t with
  | .finiteHom category source target =>
    tag "finite_hom"
    field "category" (path category)
    field "source" (path source)
    field "target" (path target)
  | .indexedObject domain marker =>
    tag "indexed_object"
    field "domain" (path domain)
    field "marker" (path marker)
  | .indexedApply family arguments =>
    tag "indexed_apply"
    field "family" (path family)
    field "arguments" (array arguments argument)
  | .named name => tag "named"; field "name" (string name)
  | .pair element => tag "pair"; field "element" (string element)
  | .option payload => tag "option"; field "payload" (ty payload)
  | .vec element => tag "vec"; field "element" (ty element)
  | .result value error => tag "result"; field "value" (ty value); field "error" (ty error)
  | .real format =>
    tag "representation"
    field "format" (string format)
    field "target" (string "RR")
  | .complex format =>
    tag "representation"
    field "format" (string format)
    field "target" (string "CC")
  | .function params result =>
    tag "function"
    field "params" (array params ty)
    field "return_type" (ty result)
  | .point target source =>
    tag "point"
    field "target" (index target)
    field "source" (index source)
  | .morphism source target =>
    tag "morphism"
    field "source" (index source)
    field "target" (index target)
  | .pointed setting base =>
    tag "pointed"
    field "setting" (string setting)
    field "base" (string base)
  raw "}"

private def param (p : Param) : Write := do
  first "name" (string p.name)
  field "ty" (ty p.ty)
  location p.span
  raw "}"

private def signature (params : Array Param) (result : Ty) : Write := do
  field "params" (array params param)
  field "return_type" (ty result)

private def indices (i : StaticIndices) : Write := do
  match i with
  | .ordered ps => array ps path
  | .metric selected evidence =>
    first "using" (path selected)
    field "evidence" (path evidence)
    raw "}"

private partial def pattern (p : Pattern) : Write := do
  match p with
  | .bind name span => tag "bind"; field "name" (string name); location span
  | .boolean value span => tag "boolean"; field "value" (raw (toString value)); location span
  | .absent span => tag "none"; location span
  | .present payload span => tag "some"; field "payload" (pattern payload); location span
  | .success payload span => tag "ok"; field "payload" (pattern payload); location span
  | .failure payload span => tag "err"; field "payload" (pattern payload); location span
  | .fault name payload span =>
    tag "fault"; field "name" (string name)
    if let some payload := payload then field "payload" (pattern payload)
    location span
  raw "}"

mutual
  private partial def expr (e : Expr) : Write := do
    match e.kind with
    | .integer value => tag "integer"; field "value" (string value)
    | .floating value => tag "float"; field "value" (string value)
    | .text spelling => tag "text"; field "spelling" (string spelling)
    | .boolean value => tag "boolean"; field "value" (raw (toString value))
    | .unit => tag "unit"
    | .variable name => tag "variable"; field "name" (string name)
    | .macroCall callee => tag "macro"; field "callee" (string callee)
    | .call name args =>
      tag "call"
      field "callee" (string name)
      field "args" (array args expr)
    | .invoke callee args =>
      tag "invoke"
      field "callee" (expr callee)
      field "args" (array args expr)
    | .finiteCall callee selection args =>
      tag "finite_call"
      field "callee" (path callee)
      field "indices" (indices selection)
      field "args" (array args expr)
    | .finiteLookup table args =>
      tag "finite_lookup"
      field "table" (path table)
      field "args" (array args expr)
    | .indexedPack package witness fields =>
      tag "indexed_pack"
      field "package" (ty package)
      field "witness" (expr witness)
      field "fields" (array fields expr)
    | .lambda params result body =>
      tag "lambda"
      signature params result
      field "body" (block body)
    | .unary op operand =>
      tag "unary"
      field "op" (string op)
      field "operand" (expr operand)
    | .binary op left right =>
      tag "binary"
      field "op" (string op)
      field "left" (expr left)
      field "right" (expr right)
    | .conditional condition yes no =>
      tag "if"
      field "condition" (expr condition)
      field "then_branch" (block yes)
      field "else_branch" (block no)
    | .block body => tag "block"; field "body" (block body)
    | .loop body => tag "loop"; field "body" (block body)
    | .choice subject patterns values =>
      tag "match"
      field "scrutinee" (expr subject)
      field "arms" (array (patterns.zip values) fun (p, value) => do
        first "pattern" (pattern p)
        field "value" (expr value)
        raw "}")
    | .pack scheme point =>
      tag "pack"
      field "scheme" (expr scheme)
      field "point" (expr point)
    | .vector items => tag "vector"; field "items" (array items expr)
    | .index value index =>
      tag "index"
      field "value" (expr value)
      field "index" (expr index)
    | .method name receiver args =>
      tag "method"
      field "name" (string name)
      field "receiver" (expr receiver)
      field "args" (array args expr)
    | .propagate operand => tag "propagate"; field "operand" (expr operand)
    location e.span
    raw "}"

  private partial def block (b : Block) : Write := do
    first "statements" (array b.statements statement)
    field "result" (expr b.result)
    location b.span
    raw "}"

  private partial def statement (s : Statement) : Write := do
    match s.kind with
    | .bind (.localName name annotation isMutable) value =>
      tag "let"
      field "name" (string name)
      field "annotation" (optional annotation ty)
      field "value" (expr value)
      if isMutable then field "mutable" (raw "true")
    | .bind (.unpack scheme point) value =>
      tag "unpack"
      field "value" (expr value)
      field "scheme" (string scheme)
      field "point" (string point)
    | .bind (.unpackFields witness fields) value =>
      tag "unpack_fields"
      field "value" (expr value)
      field "witness" (string witness)
      field "fields" (array fields string)
    | .assign name value =>
      tag "assign"
      field "name" (string name)
      field "value" (expr value)
    | .choose condition yes no =>
      tag "if"
      field "condition" (expr condition)
      field "then_branch" (block yes)
      field "else_branch" (optional no block)
    | .range name start stop inclusive body =>
      tag "for"
      field "name" (string name)
      field "first" (expr start)
      field "last" (expr stop)
      field "inclusive" (raw (toString inclusive))
      field "body" (block body)
    | .whileLoop condition body =>
      tag "while"
      field "condition" (expr condition)
      field "body" (block body)
    | .loop body => tag "loop"; field "body" (block body)
    | .leave value => tag "break"; field "value" (optional value expr)
    | .next => tag "continue"
    location s.span
    raw "}"
end

private def observation (o : Observation) : Write := do
  first "statement" (nat o.statement)
  field "label" (optional o.label string)
  raw "}"

private def publicDecl (isPublic : Bool) : Write := do
  field "public" (raw (toString isPublic))
  raw "}"

private partial def node (n : Node) : Write :=
  match n with
  | .null => raw "null"
  | .bool value => raw (toString value)
  | .nat value => nat value
  | .text value => string value
  | .path value => path value
  | .span value => span value
  | .ty value => ty value
  | .param value => param value
  | .block value => block value
  | .expr value => expr value
  | .list items => array items node
  | .record fields => do
    raw "{"
    for (key, value) in fields, i in [:fields.size] do
      raw ((if i > 0 then ",\"" else "\"") ++ key ++ "\":")
      node value
    raw "}"

/-- The fields of a node after those of its header. -/
private def fields (body : Array (String × Node)) : Write := do
  for (key, value) in body do field key (node value)

private def actionGroup (g : ActionGroup) : Write := do
  first "save" (optional g.save string)
  field "bind" (array g.continuations path)
  raw "}"

private def function (f : Function) : Write := do
  first "name" (string f.name)
  unless f.binders.isEmpty do field "finite_binders" (array f.binders binder)
  match f.entry with
  | .direct => signature f.params f.result
  | entry =>
    field "params" (array f.params param)
    field "return_type" do
      tag (if entry matches .callback .. then "stream_callback" else "stdio")
      field "result" (ty f.result)
      match entry with
      | .fromFn out err | .callback out err =>
        if entry matches .fromFn .. then
          field "action" (string "from_fn")
          if let some t := f.plan.callbackResult then field "callback_result" (ty t)
        field "stdout" (optional out string)
        field "stderr" (optional err string)
      | .named => field "action" (string "from_named")
      | .factory => field "action" (string "call")
      | .pure => field "action" (string "pure")
      | .direct => pure ()
      unless f.plan.groups.isEmpty do field "groups" (array f.plan.groups actionGroup)
      if let some effects := f.plan.effects then field "effects" (array effects string)
      raw "}"
  field "body" (block f.body)
  location f.span
  unless f.observations.isEmpty do field "observations" (array f.observations observation)
  publicDecl f.isPublic

private def generic (g : Generic) : Write := do
  first "name" (string g.name)
  field "params" (array g.params fun (name, s) => do
    first "name" (string name)
    location s
    raw "}")
  field "domain" (optional g.domain fun rows => array rows (fun row => array row ty))
  location g.span
  publicDecl g.isPublic

private def methodHeader (s : Signature) : Write := do
  first "name" (string s.name)
  signature s.params s.result
  field "requires" (array s.requires string)

private def method (f : Function) : Write := do
  methodHeader f.toSignature
  field "body" (block f.body)
  location f.span
  raw "}"

private def contract (c : Contract) : Write := do
  methodHeader c.toSignature
  field "domain" (array c.domain (fun row => array row path))
  location c.span
  raw "}"

private def abstractType (t : AbstractType) : Write := do
  first "name" (string t.name)
  field "parents" (array t.parents path)
  location t.span
  publicDecl t.isPublic

private def subtypeDecl (t : SubtypeDecl) : Write := do
  first "scalar" (string t.scalar)
  field "target" (path t.target)
  location t.span
  raw "}"

private def names (parts : Array String) : Write := array parts string

private def imported (i : Import) : Write := do
  first "path" (names i.path)
  field "alias" (string i.name)
  field "public" (raw (toString i.isPublic))
  location i.span
  raw "}"

private def permission (p : Permission) : Write := do
  first "name" (string p.name)
  field "target" (names p.target)
  field "grantee_package" (string p.package)
  field "grantee_path" (names p.recipient)
  if let some region := p.region then field "region" (array region names)
  if p.delegable then field "delegable" (raw "true")
  location p.span
  publicDecl p.isPublic

private def contribution (c : Contribution) : Write := do
  first "name" (string c.name)
  field "target" (names c.target)
  field "methods" (array c.methods method)
  location c.span
  publicDecl c.isPublic

private def assemblyItem (item : AssemblyItem) : Write := do
  let loan := fun kind key declaration label => do
    tag kind
    field key (names declaration)
    field "label" (optional label string)
  match item with
  | .family target s => tag "family"; field "target" (names target); location s
  | .borrow grant label s => loan "borrow" "grant" grant label; location s
  | .delegate delegation label s => loan "delegate" "delegation" delegation label; location s
  | .apply contributions s =>
    tag "apply"
    field "contributions" (array contributions names)
    location s
  | .transfer declaration s => tag "transfer"; field "declaration" (names declaration); location s
  | .close s => tag "close"; location s
  raw "}"

private def assembly (a : Assembly) : Write := do
  first "source" (array a.source assemblyItem)
  field "events" (array a.events node)
  location a.span
  raw "}"

private def indexedDecl (d : Indexed) : Write := do
  first "name" (string d.name)
  fields d.body
  location d.span
  publicDecl d.isPublic

private def resource (r : Resource) : Write := do
  let some (key, value) := r.body[0]? | return
  first key (node value)
  fields (r.body.extract 1 r.body.size)
  location r.span
  publicDecl r.isPublic

private def module (m : Module) : Write := do
  let nonempty := fun {α : Type} key (items : Array α) (write : α → Write) =>
    unless items.isEmpty do field key (array items write)
  first "path" (names m.path)
  field "public" (raw (toString m.isPublic))
  field "imports" (array m.imports imported)
  field "functions" (array m.functions function)
  nonempty "resource_functions" m.resources resource
  field "generics" (array m.generics generic)
  field "methods" (array m.methods method)
  nonempty "indexed_declarations" m.indexed indexedDecl
  nonempty "abstract_types" m.abstracts abstractType
  nonempty "subtypes" m.subtypes subtypeDecl
  nonempty "abstract_methods" m.contracts contract
  nonempty "grants" m.grants permission
  nonempty "delegations" m.delegations permission
  nonempty "transfers" m.transfers permission
  nonempty "contributions" m.contributions contribution
  if let some a := m.assembly then field "assembly" (assembly a)
  location m.span
  raw "}"

/-- The modules of one file, for the comparisons of the tests. -/
def modules (items : Array Module) : ByteArray :=
  (emit (array items module) UInt64.size).getD .empty

private def fileName (bytes : ByteArray) : Write := do
  if let some text := String.fromUTF8? bytes then string text
  else
    raw "["
    for b in bytes, i in [:bytes.size] do
      if i > 0 then raw ","
      nat b.toNat
    raw "]"

private def rootSource (root : File) (files : Array File) : Write := do
  first "offset" (nat root.offset)
  field "text" (string root.text)
  -- The field `file` of the program already names a single UTF-8 file.
  if files.size > 1 || (String.fromUTF8? root.path).isNone then
    field "files" (array files fun file => do
      first "path" (fileName file.path)
      field "offset" (nat file.offset)
      if file.offset != root.offset then field "text" (string file.text)
      raw "}")
  raw "}"

private def package (p : Package) : Write := do
  first "source" (string p.source)
  field "name" (string p.name)
  field "version" (string p.version)
  field "edition" (string p.edition)
  field "dependencies" (array p.dependencies fun (alias, target) => do
    first "alias" (string alias)
    field "target" (string target)
    raw "}")
  field "modules" (array p.modules module)
  if let some g := p.geometry then field "geometry_compat" (node g)
  raw "}"

/-- The wire schema epoch (#533): the one protocol that the frontend writes. -/
def protocol : Nat := 10

-- The kernel has the same number. Neither changes alone.
#guard (include_str "../../lean-kernel/VastitasKernel/Protocol.lean").contains
  s!"\ndef currentProtocol : Nat := {protocol}\n"

/-- What the kernel reads: every package with its dependencies before it, the
root last, and every file that they came from. -/
structure Program where
  /-- The name that the program has in the records of the kernel. -/
  file : String
  /-- The file of the root module of the root package. -/
  entry : File
  files : Array File
  packages : Array Package
  legacyGeometry : Bool

/-- The physical source is authoritative. Spelling and exact byte offsets
must match independent tokenization by the checker, including in unused files. -/
private def surfaces (files : Array File) : Write := do
  let parts := files.filterMap fun f => f.surface.map (f.offset, ·)
  if parts.isEmpty then return
  field "effects" do
    -- The generated module table of a flat unit in this grammar. An ordinary
    -- flat unit has only a generated manifest.
    first "flat" (raw (toString (decide ((files.filter (·.synthetic)).size > 1))))
    field "files" (array parts fun (offset, part) => do
      first "offset" (nat offset)
      field "package" (string part.owner)
      field "path" (names part.path)
      field "tokens" (array part.tokens fun entry => do
        raw "["
        string entry.token.value
        raw ","
        nat entry.token.span.start
        raw ","
        nat entry.token.span.stop
        raw "]")
      raw "}")
    raw "}"

private def program (p : Program) : Write := do
  first "version" (nat protocol)
  field "file" (string p.file)
  field "root" (string ((p.packages.back?.map (·.source)).getD ""))
  field "root_source" (rootSource p.entry p.files)
  field "packages" (array p.packages package)
  surfaces p.files
  if p.legacyGeometry then field "legacy_geometry" (raw "true")
  raw "}"

/-- The kernel refuses a longer request before it parses it. -/
def request (p : Program) (bound := limits.bytes) : Except Diagnostic ByteArray := do
  let some bytes := emit (program p) bound
    | throw ⟨"E_LIMIT",
        s!"the request of the program exceeds {bound} bytes, the largest request that the kernel reads", {}⟩
  return bytes

end Vastitas.Frontend.Wire
