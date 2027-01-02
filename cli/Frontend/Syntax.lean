/-! The untrusted syntax of packages, and of a single file with its explicit
libraries. No kernel imports. The tree lives only until we have written the
one package request. -/
namespace Vastitas.Frontend

-- The kernel reads the same file. Neither side reads it at run time.
private def limitsFile := include_str "../../lean-kernel/compiler-limits.json"

/-- One entry of the flat JSON object of positive naturals. A missing key is 0,
which the guard below turns into a build error. -/
private def limit (key : String) : Nat :=
  match limitsFile.splitOn s!"\"{key}\": " with
  | [_, tail] => (tail.takeWhile Char.isDigit).toNat?.getD 0
  | _ => 0

structure Limits where
  nesting : Nat := limit "parseNesting"
  depth : Nat := limit "astDepth"
  bodyChecking : Nat := limit "bodyChecking"
  bytes : Nat := limit "requestBytes"
  moduleNesting : Nat := limit "moduleNesting"
  packageNesting : Nat := limit "packageNesting"
  /-- Package roots, inline modules and every use of an external file. -/
  modules : Nat := 4096
  events : Nat := limit "assemblyEvents"
  algebraNesting : Nat := limit "algebraNesting"
  digits : Nat := limit "algebraCoefficientDigits"
  generators : Nat := limit "algebraGenerators"
  points : Nat := limit "datasetPoints"
  recordText : Nat := limit "recordTextBytes"
  /-- A vector literal has one step for each item, so the number of its items
  has the limit of the nesting of the source. -/
  vectorItems : Nat := limit "sourceNesting"
  deriving Inhabited

def limits : Limits := {}

#guard [limits.nesting, limits.depth, limits.bodyChecking, limits.bytes, limits.moduleNesting, limits.packageNesting,
  limits.events, limits.algebraNesting, limits.digits, limits.generators, limits.points,
  limits.recordText, limits.vectorItems].all (· > 0)

structure Source where
  path : ByteArray
  text : String
  offset : Nat
  deriving Inhabited

/-- Half-open byte interval in the unit, scalar line and column in the file. -/
structure Span where
  start : Nat := 0
  stop : Nat := 0
  line : Nat := 1
  column : Nat := 1
  deriving Inhabited, BEq, Repr

def Span.through (s last : Span) : Span := { s with stop := last.stop }

structure Diagnostic where
  code : String
  message : String
  span : Span
  deriving Inhabited, BEq, Repr

structure Path where
  parts : Array String
  span : Span
  deriving Inhabited

def joined (parts : Array String) : String := "::".intercalate parts.toList

inductive Binder where
  | category (name : String) (schema : Path) (span : Span)
  | object (name category : String) (span : Span)
  | monadObject (name monad : String) (span : Span)
  | canonical (name : String) (domain : Path) (span : Span)
  | metricOn (name object : String) (span : Span)
  | nondegenerate (name metric : String) (cotangent tangent : Path) (span : Span)
  deriving Inhabited

inductive Index where
  | name (value : String)
  | base (ring : String)
  deriving Inhabited

inductive Argument where
  | name (reference : Path)
  | natural (value : String)
  deriving Inhabited

inductive Ty where
  | finiteHom (category source target : Path)
  | indexedObject (domain marker : Path)
  | indexedApply (family : Path) (arguments : Array Argument)
  | named (name : String)
  | pair (element : String)
  /-- `Option<T>` -/
  | option (payload : Ty)
  /-- `Vec<Int>`, by the type of its items. -/
  | vec (element : Ty)
  /-- `Result<T, E>` -/
  | result (value error : Ty)
  /-- `F32<RR>` or `F64<RR>`, by its width. -/
  | real (format : String)
  | complex (format : String)
  | function (params : Array Ty) (result : Ty)
  | point (target source : Index)
  | morphism (source target : Index)
  | pointed (setting base : String)
  deriving Inhabited

structure Param where
  name : String
  ty : Ty
  span : Span
  deriving Inhabited

inductive StaticIndices where
  | ordered (paths : Array Path)
  | metric (selected evidence : Path)
  deriving Inhabited

inductive Binding where
  | localName (name : String) (annotation : Option Ty) (isMutable : Bool := false)
  | unpack (scheme point : String)
  | unpackFields (witness : String) (fields : Array String)
  deriving Inhabited

/-- The pattern of an arm of a `match`. -/
inductive Pattern where
  /-- A name for the value, or `_`. -/
  | bind (name : String) (span : Span)
  | boolean (value : Bool) (span : Span)
  /-- `None` -/
  | absent (span : Span)
  /-- `Some(p)` -/
  | present (payload : Pattern) (span : Span)
  /-- `Ok(p)` -/
  | success (payload : Pattern) (span : Span)
  /-- `Err(p)` -/
  | failure (payload : Pattern) (span : Span)
  /-- `IOError::Name` or `IOError::Name(p)`: a constructor of an IO error by
  its name, with the pattern of its part where the source has one. -/
  | fault (name : String) (payload : Option Pattern) (span : Span)
  deriving Inhabited

/-- The names that a pattern binds, with their places. `_` binds nothing. -/
def Pattern.bindings : Pattern → List (String × Span)
  | .bind name span => if name == "_" then [] else [(name, span)]
  | .present payload _ | .success payload _ | .failure payload _ | .fault _ (some payload) _ => payload.bindings
  | .boolean .. | .absent _ | .fault _ none _ => []

mutual
  structure Expr where
    kind : ExprKind
    span : Span
    depth : Nat

  inductive ExprKind where
    | integer (value : String)
    /-- The text of a floating-point literal. The kernel rounds it. -/
    | floating (value : String)
    /-- The spelling of a string literal with its quotes. The kernel decodes
    the escapes. -/
    | text (spelling : String)
    | boolean (value : Bool)
    | unit
    | variable (name : String)
    | call (callee : String) (args : Array Expr)
    | invoke (callee : Expr) (args : Array Expr)
    | finiteCall (callee : Path) (indices : StaticIndices) (args : Array Expr)
    | finiteLookup (table : Path) (args : Array Expr)
    | indexedPack (package : Ty) (witness : Expr) (fields : Array Expr)
    | lambda (params : Array Param) (result : Ty) (body : Block)
    | unary (op : String) (operand : Expr)
    | binary (op : String) (left right : Expr)
    | conditional (condition : Expr) (yes no : Block)
    | block (body : Block)
    | pack (scheme point : Expr)
    /-- `loop { … }` in a place that takes its value. -/
    | loop (body : Block)
    /-- `match subject { pattern => value, … }`: arm `i` has `patterns[i]`
    and `values[i]`. -/
    | choice (subject : Expr) (patterns : Array Pattern) (values : Array Expr)
    /-- `[a, b]` -/
    | vector (items : Array Expr)
    /-- `value[index]` -/
    | index (value index : Expr)
    /-- `receiver.name(args)`: `len()` and `get(i)` of a vector. -/
    | method (name : String) (receiver : Expr) (args : Array Expr)
    /-- `operand?` -/
    | propagate (operand : Expr)
    /-- `callee!(…)`: a macro call in a function that the ordinary grammar
    alone reads. The tokens between the parentheses are no part of the tree:
    the kernel reads them from the file when it expands the call. -/
    | macroCall (callee : String)

  structure Block where
    statements : Array Statement
    result : Expr
    span : Span
    depth : Nat

  structure Statement where
    kind : StatementKind
    span : Span

  inductive StatementKind where
    | bind (binding : Binding) (value : Expr)
    | assign (name : String) (value : Expr)
    /-- An `if` without a value. -/
    | choose (condition : Expr) (yes : Block) (no : Option Block)
    /-- `for name in first..last`, or `first..=last` -/
    | range (name : String) (first last : Expr) (inclusive : Bool) (body : Block)
    | whileLoop (condition : Expr) (body : Block)
    | loop (body : Block)
    | leave (value : Option Expr)
    | next
end

instance : Inhabited ExprKind := ⟨.unit⟩
instance : Inhabited Expr := ⟨⟨.unit, {}, 1⟩⟩
instance : Inhabited Block := ⟨⟨#[], default, {}, 2⟩⟩
instance : Inhabited Statement := ⟨⟨.next, {}⟩⟩

/-- The depth of the deepest part of a statement. -/
def Statement.depth (s : Statement) : Nat :=
  match s.kind with
  | .bind _ value | .assign _ value | .leave (some value) => value.depth
  | .choose condition yes no => max condition.depth (max yes.depth ((no.map (·.depth)).getD 0))
  | .range _ first last _ body => max (max first.depth last.depth) body.depth
  | .whileLoop condition body => max condition.depth body.depth
  | .loop body => body.depth
  | .leave none | .next => 0

/-- A record of the wire that the frontend only transports. The kernel alone
gives a meaning to it. Keys and tags are literals of the parsers, in the order
of the wire. -/
inductive Node where
  | null
  | bool (value : Bool)
  | nat (value : Nat)
  | text (value : String)
  | path (value : Path)
  | span (value : Span)
  | ty (value : Ty)
  | param (value : Param)
  | block (value : Block)
  | expr (value : Expr)
  | list (items : Array Node)
  | record (fields : Array (String × Node))
  deriving Inhabited

def Node.tagged (tag : String) (fields : Array (String × Node) := #[]) (key := "kind") : Node :=
  .record (#[(key, .text tag)] ++ fields)

def Node.names (path : Array String) : Node := .list (path.map .text)

/-- A statement of the entry or a callback that writes lines. A label selects
`show!`. A statement without a label is a `println!`, or a loop or an `if` with
one. The span of the first macro invocation is not on the wire. -/
structure Observation where
  statement : Nat
  label : Option String
  span : Span
  deriving Inhabited

structure Signature where
  name : String
  params : Array Param
  result : Ty
  requires : Array String
  span : Span
  deriving Inhabited

inductive Entry where
  | direct
  | pure
  | fromFn (stdout stderr : Option String)
  | callback (stdout stderr : Option String)
  | named
  | factory
  deriving Inhabited, BEq

/-- A sequence of nested binds, in execution order. A name transfers
the resulting action to the next group, which must consume it. -/
structure ActionGroup where
  save : Option String
  continuations : Array Path
  deriving Inhabited

structure ActionPlan where
  groups : Array ActionGroup := #[]
  effects : Option (Array String) := none
  /-- A callback returning a type other than the original inline Int.
  The continuation can change this type before the final result. -/
  callbackResult : Option Ty := none
  deriving Inhabited

structure Function extends Signature where
  binders : Array Binder
  body : Block
  observations : Array Observation
  isPublic : Bool := true
  entry : Entry := .direct
  plan : ActionPlan := {}
  deriving Inhabited

structure Generic where
  name : String
  params : Array (String × Span)
  domain : Option (Array (Array Ty))
  span : Span
  isPublic : Bool := true
  deriving Inhabited

structure Contract extends Signature where
  domain : Array (Array Path)
  isPublic : Bool := true
  deriving Inhabited

structure AbstractType where
  name : String
  parents : Array Path
  span : Span
  isPublic : Bool := true
  deriving Inhabited

structure SubtypeDecl where
  scalar : String
  target : Path
  span : Span
  deriving Inhabited

inductive Decl where
  | header (family : Generic)
  | body (fn : Function) (resultSpan : Span)
  | contract (signature : Contract)
  deriving Inhabited

structure Declarations where
  functions : Array Decl := #[]
  abstracts : Array AbstractType := #[]
  subtypes : Array SubtypeDecl := #[]
  deriving Inhabited

structure Import where
  path : Array String
  name : String
  isPublic : Bool
  span : Span
  /-- The place of the name that a `use` without `as` binds, when that name
  is a compatibility spelling. The parser cannot tell whether the path names an
  indexed declaration, which may take it, or a module, which may not. -/
  deferred : Option Span
  deriving Inhabited

/-- A `grant`, `delegation` or `transfer`. Only a transfer has no region. -/
structure Permission where
  name : String
  target : Array String
  package : String
  recipient : Array String
  region : Option (Array (Array String)) := none
  delegable : Bool := false
  isPublic : Bool := false
  span : Span
  deriving Inhabited

structure Contribution where
  name : String
  target : Array String
  methods : Array Function
  isPublic : Bool := false
  span : Span
  deriving Inhabited

/-- A flat sequence of source items keeps lexical nesting independent of JSON
depth. The kernel reconstructs loan names, returns and seals from the items. -/
inductive AssemblyItem where
  | family (target : Array String) (span : Span)
  | borrow (grant : Array String) (label : Option String) (span : Span)
  | delegate (delegation : Array String) (label : Option String) (span : Span)
  | apply (contributions : Array (Array String)) (span : Span)
  | transfer (declaration : Array String) (span : Span)
  | close (span : Span)
  deriving Inhabited

structure Assembly where
  source : Array AssemblyItem := #[]
  /-- The events that the items expand to, against the assembly limit. -/
  count : Nat := 0
  events : Array Node := #[]
  span : Span
  deriving Inhabited

structure Indexed where
  name : String
  body : Array (String × Node)
  isPublic : Bool := false
  span : Span
  deriving Inhabited

/-- A `resource fn`. Its `value` blocks count against a limit of the program. -/
structure Resource where
  body : Array (String × Node)
  values : Nat := 0
  isPublic : Bool := false
  span : Span
  deriving Inhabited

structure Module where
  path : Array String := #[]
  isPublic : Bool := true
  imports : Array Import := #[]
  functions : Array Function := #[]
  resources : Array Resource := #[]
  generics : Array Generic := #[]
  methods : Array Function := #[]
  indexed : Array Indexed := #[]
  /-- An indexed type, call or declaration occurs before the end of the module
  in its file. -/
  usesIndexed : Bool := false
  abstracts : Array AbstractType := #[]
  subtypes : Array SubtypeDecl := #[]
  contracts : Array Contract := #[]
  grants : Array Permission := #[]
  delegations : Array Permission := #[]
  transfers : Array Permission := #[]
  contributions : Array Contribution := #[]
  assembly : Option Assembly := none
  span : Span := {}
  /-- The module of a file with macros or IO. Its table holds the imports
  and the functions that the ordinary grammar reads of the file. -/
  tokens : Bool := false
  deriving Inhabited

structure Package where
  /-- The name of the manifest in the request, `name@version/Vastitas.toml`. -/
  source : String
  name : String
  version : String
  edition : String
  /-- Each alias with the `source` of its package. -/
  dependencies : Array (String × String) := #[]
  modules : Array Module := #[]
  geometry : Option Node := none
  deriving Inhabited

/-- `mod name;`, whose file the loader finds. -/
structure External where
  path : Array String
  isPublic : Bool
  span : Span
  deriving Inhabited

/-- The modules of one physical file, and the slots left for the others. -/
structure Parsed where
  remaining : Nat
  modules : Array Module := #[]
  external : Array External := #[]
  deriving Inhabited

end Vastitas.Frontend
