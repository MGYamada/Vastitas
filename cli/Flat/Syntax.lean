/-! The untrusted syntax of a single file with its explicit libraries.
No kernel imports. The tree lives only until we have resolved names and
written the one package request. -/
namespace Vastitas.Flat

structure Limits where
  nesting : Nat
  depth : Nat
  bytes : Nat
  deriving Inhabited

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

inductive Ty where
  | named (name : String)
  | pair (element : String)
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
  | localName (name : String) (annotation : Option Ty)
  | unpack (scheme point : String)
  deriving Inhabited

mutual
  structure Expr where
    kind : ExprKind
    span : Span
    depth : Nat

  inductive ExprKind where
    | integer (value : String)
    | boolean (value : Bool)
    | unit
    | variable (name : String)
    | call (callee : String) (args : Array Expr)
    | invoke (callee : Expr) (args : Array Expr)
    | finiteCall (callee : Path) (indices : StaticIndices) (args : Array Expr)
    | lambda (params : Array Param) (result : Ty) (body : Block)
    | unary (op : String) (operand : Expr)
    | binary (op : String) (left right : Expr)
    | conditional (condition : Expr) (yes no : Block)
    | block (body : Block)
    | pack (scheme point : Expr)

  structure Block where
    statements : Array Statement
    result : Expr
    span : Span
    depth : Nat

  structure Statement where
    binding : Binding
    value : Expr
    span : Span
end

instance : Inhabited ExprKind := ⟨.unit⟩
instance : Inhabited Expr := ⟨⟨.unit, {}, 1⟩⟩
instance : Inhabited Block := ⟨⟨#[], default, {}, 2⟩⟩
instance : Inhabited Statement := ⟨⟨default, default, {}⟩⟩

structure Observation where
  statement : Nat
  label : Option String

structure Signature where
  name : String
  params : Array Param
  result : Ty
  requires : Array String
  span : Span
  deriving Inhabited

structure Function extends Signature where
  binders : Array Binder
  body : Block
  observations : Array Observation
  deriving Inhabited

structure Generic where
  name : String
  params : Array (String × Span)
  domain : Option (Array (Array Ty))
  span : Span
  deriving Inhabited

structure Contract extends Signature where
  domain : Array (Array Path)
  deriving Inhabited

structure AbstractType where
  name : String
  parents : Array Path
  span : Span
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

structure Module where
  functions : Array Function := #[]
  generics : Array Generic := #[]
  methods : Array Function := #[]
  contracts : Array Contract := #[]
  abstracts : Array AbstractType := #[]
  subtypes : Array SubtypeDecl := #[]
  deriving Inhabited

end Vastitas.Flat
