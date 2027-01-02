import Std
import VastitasKernel.Limits
import VastitasKernel.BinaryFloat
import VastitasKernel.IOFault

namespace VastitasKernel

structure Span where
  start : Nat := 0
  «end» : Nat := 0
  line : Nat := 1
  column : Nat := 1
  deriving Repr, DecidableEq, Inhabited

structure DiagnosticNote where
  message : String
  span : Span := {}
  deriving Repr, Inhabited

structure Diagnostic where
  code : String
  message : String
  span : Span := {}
  notes : List DiagnosticNote := []
  /-- The label of the exporting manifest and the TOML role. The loader
  retains the physical locations and the request carries no new spans. -/
  geometryEntry : Option (String × String) := none
  deriving Repr, Inhabited

private def smallDigits (digits : List Char) : Nat :=
  digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- Read a prefix, returning its value, decimal place multiplier and untouched
suffix. Split by width so each large multiplication combines comparable sizes.
The multiplier depends on width even when a half starts with zeroes. At most
18 decimal digits fit in each scalar leaf on the supported 64-bit hosts. -/
private def readDigits : Nat → Nat → List Char → Nat × Nat × List Char
  | 0, width, ds => (smallDigits (ds.take width), 10 ^ width, ds.drop width)
  | depth + 1, width, ds =>
    if width ≤ 18 then (smallDigits (ds.take width), 10 ^ width, ds.drop width)
    else
      let left := width / 2
      let (a, scaleA, tail) := readDigits depth left ds
      let (b, scaleB, rest) := readDigits depth (width - left) tail
      (a * scaleB + b, scaleA * scaleB, rest)

/-- Read ASCII digits with structural recursion so the Lean kernel can
evaluate the same reader as the native checker (#1039, #1126). -/
def digitsValue (digits : List Char) : Nat :=
  let width := digits.length
  if width ≤ 18 then smallDigits digits
  else (readDigits width.log2 width digits).1

/-- The one wire/literal decimal reader: a nonempty run of ASCII digits.
`String.toNat?` alone also accepts `_` digit separators. -/
def decimalNat? (value : String) : Option Nat :=
  let digits := value.toList
  if !digits.isEmpty && digits.all (fun c => '0' ≤ c && c ≤ '9') then some (digitsValue digits) else none

/-- An optional leading `-` followed by `decimalNat?` digits. -/
def decimalInt? (value : String) : Option Int :=
  if value.startsWith "-" then (decimalNat? (value.drop 1).toString).map fun n => -Int.ofNat n
  else (decimalNat? value).map Int.ofNat

inductive BaseKind where
  | qq
  | cinfReal
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

def BaseKind.ringName : BaseKind → String
  | .qq => "QQ"
  | .cinfReal => "CInfReal"

def BaseKind.settingName : BaseKind → String
  | .qq => "Scheme"
  | .cinfReal => "CInfScheme"

inductive ObjectRef where
  | base (base : BaseKind)
  | local (base : BaseKind) (id : Nat)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Inhabited

def ObjectRef.baseKind : ObjectRef → BaseKind
  | .base b | .local b _ => b

def ObjectRef.label : ObjectRef → String
  | .base b => s!"Base({b.ringName})"
  | .local b n => s!"{b.settingName}#{n}"

inductive PairElem where
  | nat | int
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

def PairElem.label : PairElem → String
  | .nat => "Nat"
  | .int => "Int"

/-- The type of the items of a vector. -/
inductive VecElem where
  | int
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

def VecElem.label : VecElem → String
  | .int => "Int"

/-- An integer type of a fixed width. Its values are the integers of a
range, and a value has the representation of an `Int` where the type has a
sign and of a `Nat` where it has none. -/
inductive FixedInt where
  | i64 | i32 | u8 | usize | u64
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

namespace FixedInt

def all : List FixedInt := [.i64, .i32, .u8, .usize, .u64]

def label : FixedInt → String
  | .i64 => "I64" | .i32 => "I32" | .u8 => "U8" | .usize => "USize" | .u64 => "U64"

/-- The type by its name in the source. -/
def ofLabel? (name : String) : Option FixedInt := all.find? (·.label == name)

def signed : FixedInt → Bool
  | .i64 | .i32 => true
  | .u8 | .usize | .u64 => false

/-- The least value. -/
def least : FixedInt → Int
  | .i64 => -9223372036854775808
  | .i32 => -2147483648
  | .u8 | .usize | .u64 => 0

/-- The greatest value. `USize` has the 64 bits of each supported target. -/
def greatest : FixedInt → Int
  | .i64 => 9223372036854775807
  | .i32 => 2147483647
  | .u8 => 255
  | .usize | .u64 => 18446744073709551615

def contains (kind : FixedInt) (value : Int) : Bool := kind.least ≤ value && value ≤ kind.greatest

end FixedInt

/-- An error type whose value is one natural number: the kind of an IO error
by its tag, and a UTF-8 error by the offset of its byte. A value has the
representation of a `Nat`, and the type has no literal, no arithmetic and no
order. -/
inductive ErrorCode where
  | errorKind | utf8Error
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

namespace ErrorCode

def all : List ErrorCode := [.errorKind, .utf8Error]

def label : ErrorCode → String
  | .errorKind => "ErrorKind" | .utf8Error => "UTF8Error"

/-- The type by its name in the source. -/
def ofLabel? (name : String) : Option ErrorCode := all.find? (·.label == name)

/-- The names of the kinds of an IO error, in the order of their tags. Both
checkers and the runtime read this order. A kind without a name has a tag
after the last of them. -/
def kindNames : List String :=
  ["NotFound", "PermissionDenied", "ConnectionRefused", "ConnectionReset",
   "HostUnreachable", "NetworkUnreachable", "ConnectionAborted", "NotConnected",
   "AddrInUse", "AddrNotAvailable", "NetworkDown", "BrokenPipe",
   "AlreadyExists", "WouldBlock", "NotADirectory", "IsADirectory",
   "DirectoryNotEmpty", "ReadOnlyFilesystem", "StaleNetworkFileHandle", "InvalidInput",
   "InvalidData", "TimedOut", "WriteZero", "StorageFull",
   "NotSeekable", "QuotaExceeded", "FileTooLarge", "ResourceBusy",
   "ExecutableFileBusy", "Deadlock", "CrossesDevices", "TooManyLinks",
   "InvalidFilename", "ArgumentListTooLong", "Interrupted", "Unsupported",
   "UnexpectedEof", "OutOfMemory", "Other"]

/-- The tag of a kind by its name. -/
def kindTag? (name : String) : Option Nat :=
  let index := kindNames.idxOf name
  if index < kindNames.length then some index else none

end ErrorCode

inductive Ty where
  | nat | int | bool | unit
  | pair (element : PairElem)
  | object (base : BaseKind)
  | point (target source : ObjectRef)
  | morphism (source target : ObjectRef)
  | pointed (base : BaseKind)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

def PairElem.ty : PairElem → Ty
  | .nat => .nat
  | .int => .int

def Ty.label : Ty → String
  | .nat => "Nat"
  | .int => "Int"
  | .bool => "Bool"
  | .unit => "Unit"
  | .pair element => s!"Pair<{element.label}>"
  | .object b => b.settingName
  | .point x s => s!"Point<{x.label}, {s.label}>"
  | .morphism x y => s!"Morphism<{x.label}, {y.label}>"
  | .pointed b => s!"Pointed<{b.settingName}, {b.ringName}>"

def Ty.WellFormed : Ty → Prop
  | .point x s => x.baseKind = s.baseKind
  | .morphism x y => x.baseKind = y.baseKind
  | _ => True

instance (t : Ty) : Decidable t.WellFormed := by cases t <;> unfold Ty.WellFormed <;> infer_instance

def Ty.refs : Ty → List ObjectRef
  | .point x s | .morphism x s => [x, s]
  | _ => []


/-- Canonical bases are globally available; fresh local identities need an outer binding. -/
def ObjectRef.InScope (allowed : List ObjectRef) : ObjectRef → Prop
  | .base _ => True
  | .local b n => ObjectRef.local b n ∈ allowed

instance (allowed : List ObjectRef) (r : ObjectRef) : Decidable (r.InScope allowed) := by
  cases r <;> simp only [ObjectRef.InScope] <;> infer_instance

/-- A result type may mention only canonical bases and identities from its outer scope. -/
def Ty.Scoped (allowed : List ObjectRef) (ty : Ty) : Prop :=
  ∀ ref ∈ ty.refs, ref.InScope allowed

instance (allowed : List ObjectRef) (ty : Ty) : Decidable (ty.Scoped allowed) := by
  unfold Ty.Scoped
  infer_instance

/-- Return the first endpoint that would escape, preserving precise diagnostics. -/
def checkScopeRefs (allowed : List ObjectRef) : List ObjectRef → Except ObjectRef Unit
  | [] => .ok ()
  | ref :: rest =>
    if ref.InScope allowed then checkScopeRefs allowed rest else .error ref

def checkScope (allowed : List ObjectRef) (ty : Ty) : Except ObjectRef Unit :=
  checkScopeRefs allowed ty.refs

/-- The type introduced for the point when an existential package is opened. -/
def unpackedPointType (base : BaseKind) (id : Nat) : Ty :=
  .point (.local base id) (.base base)

def renameRef (substitution : List (ObjectRef × ObjectRef)) (r : ObjectRef) : ObjectRef :=
  match substitution.find? (fun pair => pair.1 == r) with
  | some pair => pair.2
  | none => r

def Ty.rename (substitution : List (ObjectRef × ObjectRef)) : Ty → Ty
  | .point x s => .point (renameRef substitution x) (renameRef substitution s)
  | .morphism x y => .morphism (renameRef substitution x) (renameRef substitution y)
  | t => t

/-- The independently specified contract of a well-typed geometric application. -/
def ApplyContract (map point result : Ty) : Prop :=
  ∃ x y s, map = .morphism x y ∧ point = .point x s ∧
    result = .point y s ∧ x.baseKind = y.baseKind ∧ x.baseKind = s.baseKind

/-- These small executable rules are shared with the proof-only oracle. -/
def checkApply (map point : Ty) : Except String Ty := do
  match map, point with
  | .morphism x y, .point target source =>
    if x = target ∧ x.baseKind = y.baseKind ∧ x.baseKind = source.baseKind then
      pure (.point y source)
    else throw "map source, point target, or geometric base mismatch"
  | _, _ => throw "apply requires a morphism and a point"

def checkCompose (g f : Ty) : Except String Ty := do
  match g, f with
  | .morphism middle target, .morphism source middle' =>
    if middle = middle' ∧ source.baseKind = middle.baseKind ∧ middle.baseKind = target.baseKind then
      pure (.morphism source target)
    else throw "compose requires matching middle endpoints and bases"
  | _, _ => throw "compose requires two morphisms"

def checkPack (object : ObjectRef) (point : Ty) : Except String Ty := do
  match point with
  | .point target source =>
    if target = object ∧ source = .base object.baseKind then
      pure (.pointed object.baseKind)
    else throw "package point must belong to its object and use the declared base object"
  | _ => throw "package requires a point"

inductive RawIndex where
  | name (name : String)
  | base (ring : String)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

inductive RawType where
  | named (name : String)
  | pair (element : String)
  | point (target source : RawIndex)
  | morphism (source target : RawIndex)
  | pointed (setting base : String)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

mutual
  inductive RawExpr where
    | integer (value : String) (span : Span)
    | boolean (value : Bool) (span : Span)
    | unit (span : Span)
    | variable (name : String) (span : Span)
    | call (callee : String) (args : List RawExpr) (span : Span)
    | unary (op : String) (operand : RawExpr) (span : Span)
    | binary (op : String) (left right : RawExpr) (span : Span)
    | ite (condition : RawExpr) (yes no : RawBlock) (span : Span)
    | block (body : RawBlock) (span : Span)
    | pack (scheme point : RawExpr) (span : Span)
    deriving Repr, Inhabited
  inductive RawStmt where
    | letE (name : String) (annotation : Option RawType) (value : RawExpr) (span : Span)
    | unpack (value : RawExpr) (scheme point : String) (span : Span)
    deriving Repr, Inhabited
  inductive RawBlock where
    | mk (statements : List RawStmt) (result : RawExpr) (span : Span)
    deriving Repr, Inhabited
end

def RawExpr.span : RawExpr → Span
  | .integer _ s | .boolean _ s | .unit s | .variable _ s | .call _ _ s
  | .unary _ _ s | .binary _ _ _ s | .ite _ _ _ s | .block _ s | .pack _ _ s => s

structure RawParam where
  name : String
  ty : RawType
  span : Span
  deriving Repr, Inhabited

structure RawFunction where
  name : String
  params : List RawParam
  returnType : RawType
  body : RawBlock
  span : Span
  deriving Repr, Inhabited

structure RawModule where
  version : Nat
  file : String
  functions : List RawFunction
  deriving Repr, Inhabited

/-- Explicit unary operations at a fixed representation. Components and
absolute value are bit operations. Conversion is always named. -/
inductive ScalarMap where
  | ofInt | floor | abs | component (imaginary : Bool)
  deriving Repr, DecidableEq, BEq, Inhabited

def ScalarMap.name : ScalarMap → String
  | .ofInt => "of_int" | .floor => "floor_int" | .abs => "abs"
  | .component false => "real_part" | .component true => "imag_part"

namespace Indexed.Core

/-- The types of the values that name no object. An operator names one of
them, so they precede the operators. -/
inductive PureType where
  | nat | int | bool | unit
  | pair (element : PairElem)
  /-- `F32<RR>` or `F64<RR>`. The constructor is the exact model `RR` and the
  argument is the width. -/
  | real (format : BinaryFloat.Format)
  /-- Two represented scalars of one width. This is not an integer pair. -/
  | complex (format : BinaryFloat.Format)
  /-- `Option<T>`: no value, or one value of the payload type. -/
  | option (payload : PureType)
  /-- `Vec<T>`: a finite sequence of items of one type. -/
  | vec (element : VecElem)
  /-- An integer type of a fixed width, such as `I64`. -/
  | fixed (kind : FixedInt)
  /-- An error type of one number: `ErrorKind` or `UTF8Error`. -/
  | code (kind : ErrorCode)
  /-- `Result<T, E>`: a value of the type `value`, or an error of the type
  `error`. -/
  | result (value error : PureType)
  /-- `IOError`: one of the constructors of `IOFault`, with its part where
  the constructor holds one. -/
  | ioError
  /-- `String`: a finite sequence of Unicode scalar values, which a program
  reads as the bytes of its UTF-8 encoding. -/
  | string
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- The type of an item of a vector. -/
def _root_.VastitasKernel.VecElem.type : VecElem → PureType
  | .int => .int

/-- The type of the part of a constructor of `IOError`. -/
def _root_.VastitasKernel.IOPart.type : IOPart → PureType
  | .invalidUtf8 => .code .utf8Error
  | .readFault | .writeFault => .nat
  | .os => .fixed .i32
  | .kind => .code .errorKind

/-- The type of the operand of a constructor of `IOError`: the type of its
part, and `Unit` where it holds none. -/
def _root_.VastitasKernel.IOFault.operand (tag : IOFault) : PureType :=
  match tag.part? with
  | some part => part.type
  | none => .unit

/-- The payload of an option, and the value and the error of a result, are
objects of the exact runtime in a compiled program: an integer, a pair, an
option, a vector, an `IOError` or a string. The value that stands for a
missing part has no type below this level, so a result is none of them. -/
def PureType.boxed : PureType → Bool
  | .nat | .int | .pair _ | .option _ | .vec _ | .fixed _ | .code _ | .ioError | .string => true
  | _ => false

/-- The pure types that a program can use. -/
def PureType.admitted : PureType → Bool
  | .option payload => payload.boxed && payload.admitted
  | .result value error => value.boxed && value.admitted && error.boxed && error.admitted
  | _ => true

/-- The innermost part of a type that a program cannot use: an option or a
result with a part that is no object of the exact runtime. -/
def PureType.refused : PureType → Option PureType
  | .option payload => if payload.boxed then payload.refused else some (.option payload)
  | .result value error =>
      if value.boxed && error.boxed then (value.refused).orElse fun _ => error.refused
      else some (.result value error)
  | _ => none

/-- The type as the source spells it. -/
def PureType.label : PureType → String
  | .nat => "Nat" | .int => "Int" | .bool => "Bool" | .unit => "Unit"
  | .pair element => "Pair<" ++ element.label ++ ">"
  | .real format => format.label ++ "<RR>"
  | .complex format => format.label ++ "<CC>"
  | .option payload => "Option<" ++ payload.label ++ ">"
  | .vec element => "Vec<" ++ element.label ++ ">"
  | .fixed kind => kind.label
  | .code kind => kind.label
  | .result value error => "Result<" ++ value.label ++ ", " ++ error.label ++ ">"
  | .ioError => "IOError"
  | .string => "String"

end Indexed.Core

inductive UnaryOp where
  | neg | not
  | scalar (format : BinaryFloat.Format) (op : ScalarMap)
  /-- `None` of an option with this payload type. The operand is `()`. -/
  | absent (payload : Indexed.Core.PureType)
  /-- `Some(x)` -/
  | present
  /-- Whether an option holds a value. -/
  | isPresent
  /-- The value of an option of this payload type. An option without a value
  reads as the default value of the type, so the operator is total. -/
  | payload (type : Indexed.Core.PureType)
  /-- The vector without an item. The operand is `()`. -/
  | emptyVec (element : VecElem)
  /-- The number of the items of a vector. -/
  | length
  /-- The integer `value` as a value of an integer type of a fixed width: a
  literal of the type. The operand is the unit value. -/
  | literal (kind : FixedInt) (value : Int)
  /-- `int(x)` of a value of an integer type of a fixed width. -/
  | widen (kind : FixedInt)
  /-- A natural number as the value of an error type of one number. The
  source writes it for the name of a kind alone. -/
  | encode (kind : ErrorCode)
  /-- The number of a value of an error type of one number. -/
  | decode (kind : ErrorCode)
  /-- `Ok(x)` of a result with this error type. -/
  | success (error : Indexed.Core.PureType)
  /-- `Err(e)` of a result with this value type. -/
  | failure (value : Indexed.Core.PureType)
  /-- Whether a result holds a value. -/
  | isSuccess
  /-- The value of a result of these two types. A result with an error reads
  as the default value of the type `value`, so the operator is total. -/
  | successValue (value error : Indexed.Core.PureType)
  /-- The error of a result of these two types. A result with a value reads
  as the default value of the type `error`. -/
  | failureValue (value error : Indexed.Core.PureType)
  /-- The `IOError` of this constructor with the operand as its part. The
  operand of a constructor without a part is `()`. -/
  | fault (tag : IOFault)
  /-- The tag of the constructor of an `IOError`, as a `Nat`. -/
  | faultTag
  /-- The part of an `IOError` of this constructor. An error of another
  constructor reads as the default value of the type of the part, so the
  operator is total. -/
  | faultPart (part : IOPart)
  /-- The string `value`: a literal. The operand is the unit value. -/
  | text (value : String)
  /-- The number of the bytes of the UTF-8 encoding of a string, as a `Nat`. -/
  | byteLength
  /-- The number of the Unicode scalar values of a string, as a `Nat`. -/
  | scalarLength
  deriving Repr, DecidableEq, BEq, Inhabited

inductive BinaryOp where
  | add | sub | mul | div | eq | ne | lt | le | gt | ge | and | or
  | complex (format : BinaryFloat.Format)
  /-- The vector with one item more at its end. -/
  | push
  /-- The item of a vector at an index of type `Int`, as an option: none
  where the index is negative or not below the length. -/
  | item
  /-- Whether a byte offset of type `Int` is the start of a scalar of a
  string or the end of the string. An offset below zero or beyond the end is
  none of them. -/
  | boundary
  deriving Repr, DecidableEq, BEq, Inhabited

def BinaryOp.ofString? : String → Option BinaryOp
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div
  | "==" => some .eq | "!=" => some .ne
  | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
  | "&&" => some .and | "||" => some .or
  | _ => none

def BinaryOp.symbol : BinaryOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .eq => "==" | .ne => "!="
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .and => "&&" | .or => "||"
  | .complex _ => "complex"
  | .push => "push"
  | .item => "item"
  | .boundary => "is_boundary"

inductive BuiltinOp where
  | affine (base : BaseKind)
  | base (base : BaseKind)
  | origin | identity | compose | apply | dimension | int
  | pair (element : PairElem)
  | pairFirst (element : PairElem)
  | pairSecond (element : PairElem)
  deriving Repr, DecidableEq, BEq, Inhabited

/-- The checked result retains a geometric object's identity until codegen.
Scalar, point, morphism, and package values have no object identity of their own. -/
structure ResultType where
  ty : Ty
  objectRef : Option ObjectRef := none
  deriving Repr, DecidableEq, BEq, Inhabited

structure CheckedParam where
  symbol : Nat
  resultType : ResultType
  deriving Repr, DecidableEq, BEq, Inhabited

def CheckedParam.ty (param : CheckedParam) : Ty := param.resultType.ty

/-- Hygienic, typed core. Operator names are finite and literals normalized;
source spellings are never emitted as Lean identifiers or executable text. -/
inductive Term where
  | literal (ty : Ty) (value : Nat)
  | boolean (value : Bool)
  | unit
  | var (symbol : Nat) (resultType : ResultType)
  | call (functionId : Nat) (args : List Term) (substitutions : List (ObjectRef × ObjectRef))
      (resultType : ResultType)
  | builtin (op : BuiltinOp) (args : List Term) (resultType : ResultType)
  | unary (op : UnaryOp) (arg : Term) (ty : Ty)
  | binary (op : BinaryOp) (left right : Term) (ty : Ty)
  | branch (condition yes no : Term) (resultType : ResultType)
  | pack (base : BaseKind) (scheme point : Term)
  | letE (symbol : Nat) (value body : Term)
  | unpack (objectSymbol pointSymbol : Nat) (value body : Term)
  deriving Repr, Inhabited

def Term.resultType : Term → ResultType
  | .literal t _ | .unary _ _ t | .binary _ _ _ t => ⟨t, none⟩
  | .var _ result | .call _ _ _ result | .builtin _ _ result | .branch _ _ _ result => result
  | .boolean _ => ⟨.bool, none⟩
  | .unit => ⟨.unit, none⟩
  | .pack b _ _ => ⟨.pointed b, none⟩
  | .letE _ _ body | .unpack _ _ _ body => body.resultType

def Term.ty (term : Term) : Ty := term.resultType.ty

/-- A finite per-function lowering budget shared by check and build. An unpack
counts as a package binding and its two projections. -/
def generatedLetLimit : Nat := Limits.generatedLets

def Term.generatedLetCount : Term → Nat
  | .call _ args _ _ | .builtin _ args _ => (args.map Term.generatedLetCount).sum
  | .unary _ arg _ => arg.generatedLetCount
  | .binary _ left right _ => left.generatedLetCount + right.generatedLetCount
  | .branch condition yes no _ =>
      condition.generatedLetCount + yes.generatedLetCount + no.generatedLetCount
  | .pack _ scheme point => scheme.generatedLetCount + point.generatedLetCount
  | .letE _ value body => 1 + value.generatedLetCount + body.generatedLetCount
  | .unpack _ _ value body => 3 + value.generatedLetCount + body.generatedLetCount
  | _ => 0

/-- Direct dependencies of the actual checked term, in traversal order. -/
def Term.callIds : Term → List Nat
  | .call id args _ _ => id :: args.flatMap Term.callIds
  | .builtin _ args _ => args.flatMap Term.callIds
  | .unary _ arg _ => arg.callIds
  | .binary _ left right _ => left.callIds ++ right.callIds
  | .branch condition yes no _ => condition.callIds ++ yes.callIds ++ no.callIds
  | .pack _ scheme point => scheme.callIds ++ point.callIds
  | .letE _ value body | .unpack _ _ value body => value.callIds ++ body.callIds
  | _ => []

structure CheckedFunction where
  id : Nat
  name : String
  params : List CheckedParam
  returnType : Ty
  body : Term
  span : Span := {}
  deriving Repr, Inhabited

structure CheckedModule where
  functions : List CheckedFunction
  mainId : Option Nat
  deriving Repr, Inhabited


/-- Every type annotation retained in a core term, including intermediate nodes. -/
def Term.annotatedTypes : Term → List Ty
  | t@(.literal ..) | t@(.boolean ..) | t@(.unit) | t@(.var ..) => [t.ty]
  | t@(.call _ args _ _) | t@(.builtin _ args _) => t.ty :: args.flatMap Term.annotatedTypes
  | t@(.unary _ arg _) => t.ty :: arg.annotatedTypes
  | t@(.binary _ left right _) => t.ty :: (left.annotatedTypes ++ right.annotatedTypes)
  | t@(.branch condition yes no _) => t.ty :: (condition.annotatedTypes ++ yes.annotatedTypes ++ no.annotatedTypes)
  | t@(.pack _ scheme point) => t.ty :: (scheme.annotatedTypes ++ point.annotatedTypes)
  | t@(.letE _ value body) | t@(.unpack _ _ value body) => t.ty :: (value.annotatedTypes ++ body.annotatedTypes)

/-- A final, independently decidable endpoint/type annotation invariant. -/
def CheckedModule.TypesWellFormed (m : CheckedModule) : Prop :=
  ∀ f ∈ m.functions, f.body.ty = f.returnType ∧
    ∀ t ∈ f.returnType :: (f.params.map CheckedParam.ty ++ f.body.annotatedTypes), t.WellFormed

instance (m : CheckedModule) : Decidable m.TypesWellFormed := by
  unfold CheckedModule.TypesWellFormed
  infer_instance

/-- Legacy annotation certificate. Full structural typing and dependency audits
also run at the public checker and code-generation boundaries. This subtype's
property alone is not the Stage 0 checker-soundness theorem. -/
abbrev CertifiedModule := { m : CheckedModule // m.TypesWellFormed }

/-- A failed final audit is a compiler error, never silently trusted metadata. -/
def certifyModule (m : CheckedModule) : Except Diagnostic CertifiedModule :=
  if h : m.TypesWellFormed then .ok ⟨m, h⟩
  else .error { code := "E_INTERNAL_TYPE", message := "typed IR failed final endpoint/type audit" }

end VastitasKernel
