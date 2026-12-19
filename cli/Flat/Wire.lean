import cli.Flat.Syntax

/-! Write wire 10 in declaration order without constructing a JSON tree.
The same encoder counts first (stopping at the byte limit), then writes
into a single buffer of exactly that size. Strings are escaped as UTF-8,
including the original source text, labels, and arbitrary Unix filenames. -/
namespace Vastitas.Flat.Wire

private structure Output where
  bound : Nat
  size : Nat := 0
  bytes : Option ByteArray := none

private abbrev Write := EStateM Unit Output Unit

private def emit (encode : Write) (limit : Nat) : Option ByteArray := do
  let .ok _ count := encode.run { bound := limit } | none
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

private partial def ty (t : Ty) : Write := do
  match t with
  | .named name => tag "named"; field "name" (string name)
  | .pair element => tag "pair"; field "element" (string element)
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

mutual
  private partial def expr (e : Expr) : Write := do
    match e.kind with
    | .integer value => tag "integer"; field "value" (string value)
    | .boolean value => tag "boolean"; field "value" (raw (toString value))
    | .unit => tag "unit"
    | .variable name => tag "variable"; field "name" (string name)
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
    | .pack scheme point =>
      tag "pack"
      field "scheme" (expr scheme)
      field "point" (expr point)
    location e.span
    raw "}"

  private partial def block (b : Block) : Write := do
    first "statements" (array b.statements statement)
    field "result" (expr b.result)
    location b.span
    raw "}"

  private partial def statement (s : Statement) : Write := do
    match s.binding with
    | .localName name annotation =>
      tag "let"
      field "name" (string name)
      field "annotation" (optional annotation ty)
      field "value" (expr s.value)
    | .unpack scheme point =>
      tag "unpack"
      field "value" (expr s.value)
      field "scheme" (string scheme)
      field "point" (string point)
    location s.span
    raw "}"
end

private def observation (o : Observation) : Write := do
  first "statement" (nat o.statement)
  field "label" (optional o.label string)
  raw "}"

private def publicDecl : Write := raw ",\"public\":true}"

private def function (f : Function) : Write := do
  first "name" (string f.name)
  unless f.binders.isEmpty do field "finite_binders" (array f.binders binder)
  signature f.params f.result
  field "body" (block f.body)
  location f.span
  unless f.observations.isEmpty do field "observations" (array f.observations observation)
  publicDecl

private def generic (g : Generic) : Write := do
  first "name" (string g.name)
  field "params" (array g.params fun (name, s) => do
    first "name" (string name)
    location s
    raw "}")
  field "domain" (optional g.domain fun rows => array rows (fun row => array row ty))
  location g.span
  publicDecl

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
  publicDecl

private def subtypeDecl (t : SubtypeDecl) : Write := do
  first "scalar" (string t.scalar)
  field "target" (path t.target)
  location t.span
  raw "}"

private def declarations (m : Module) : Write := do
  raw "{\"path\":[],\"public\":true,\"imports\":[]"
  field "functions" (array m.functions function)
  field "generics" (array m.generics generic)
  field "methods" (array m.methods method)
  unless m.abstracts.isEmpty do field "abstract_types" (array m.abstracts abstractType)
  unless m.subtypes.isEmpty do field "subtypes" (array m.subtypes subtypeDecl)
  unless m.contracts.isEmpty do field "abstract_methods" (array m.contracts contract)
  location {}
  raw "}"

private def fileName (bytes : ByteArray) : Write := do
  if let some text := String.fromUTF8? bytes then string text
  else
    raw "["
    for b in bytes, i in [:bytes.size] do
      if i > 0 then raw ","
      nat b.toNat
    raw "]"

private def rootSource (root : Source) (sources : Array Source) : Write := do
  first "offset" (nat root.offset)
  field "text" (string root.text)
  if sources.size > 1 || (String.fromUTF8? root.path).isNone then
    field "files" (array sources fun file => do
      first "path" (fileName file.path)
      field "offset" (nat file.offset)
      if file.offset != root.offset then field "text" (string file.text)
      raw "}")
  raw "}"

private def program (protocol : Nat) (file : String) (root : Source) (sources : Array Source)
    (m : Module) : Write := do
  first "version" (nat protocol)
  field "file" (string file)
  field "root" (string "vastitas:compat:flat")
  field "root_source" (rootSource root sources)
  raw ",\"packages\":[{\"source\":\"vastitas:compat:flat\",\"name\":\"legacy_flat\","
  raw "\"version\":\"1.0.0\",\"edition\":\"2026\",\"dependencies\":[],\"modules\":["
  declarations m
  raw "]}],\"legacy_geometry\":true}"

def request (protocol : Nat) (file : String) (sources : Array Source) (m : Module)
    (bound : Nat) : Option ByteArray := do
  let root ← sources[0]?
  emit (program protocol file root sources m) bound

def diagnostics (errors : Array Diagnostic) : ByteArray :=
  let encode := array errors fun e => do
    first "code" (string e.code)
    field "message" (string e.message)
    location e.span
    raw "}"
  (emit encode UInt64.size).getD .empty

end Vastitas.Flat.Wire
