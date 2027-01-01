import VastitasKernel.Effects.Expand

set_option autoImplicit false

/-! Typed operations for the IO surface. No source name, unchecked
callee or template text is interpreted by the native runtime. Capabilities
are checked at each use and erased before lowering. -/
namespace VastitasKernel.Effects

inductive Arithmetic where
  | add | sub | mul | div | eq | ne | lt | le | gt | ge
  deriving Inhabited, BEq

def Arithmetic.ofBinary : BinaryOp → Option Arithmetic
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .eq => some .eq | .ne => some .ne
  | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge
  | .and | .or | .complex _ | .push | .item => none

def Arithmetic.comparison : Arithmetic → Bool
  | .add | .sub | .mul | .div => false
  | _ => true

inductive TextOp where
  | bytes | scalars | boundary | slice | fromBytes | asBytes
  | copyBytes | byteAt | subBytes | filled | byteCapacity | asText | errorKind | rawError
  deriving Inhabited

/-- Closed set of calls to the file runtime. No native symbol is read
from the source or accepted in the wire format. -/
inductive FileOp where
  | open | options | option | read | readExact
  | readToEnd | readToString | write | writeAll | flush
  | seek | rewind | position | seekRelative | copy
  | reader | writer | fillBuf | consume | readUntil
  | readLine | innerReader | innerWriter | recoverWriter | innerError
  | capacity | buffer | fsRead | fsReadToString | fsWrite
  deriving Inhabited

/-- How a value crosses a call of an ordinary function. The two emitters
share the runtime of the exact integers, so an integer, a pair of integers,
an option of such a value and a vector of integers are one object for both.
The ordinary emitter keeps the other values in registers. -/
inductive Passing where
  | object
  /-- `Bool` and `Unit`: a scalar tag here and an `i32` there. -/
  | tag
  | real (format : BinaryFloat.Format)
  | complex (format : BinaryFloat.Format)
  deriving Inhabited, BEq

/-- The types whose values are one object of the exact runtime for both
emitters. An integer of a fixed width is the object of an `Int` where the type
has a sign and of a `Nat` where it has none. A result is the object of its
constructor with the object of its part. -/
def Ty.exactObject : Ty → Bool
  | .int | .nat | .pair _ | .vec .int | .i64 | .i32 | .u8 | .usize | .u64 => true
  | .option element => element.exactObject
  | .result value error => value.exactObject && error.exactObject
  | _ => false

def Passing.ofTy : Ty → Option Passing
  | .bool | .unit => some .tag
  | .real f => some (.real f)
  | .complex f => some (.complex f)
  | type => if type.exactObject then some .object else none

/-- A function of an ordinary module, as its checked declaration names it. -/
structure External where
  owner : String
  path : List String
  name : String
  params : Array Passing
  result : Passing
  deriving Inhabited

inductive Operation where
  /-- Call the code that the ordinary emitter made for a function: the index
  in the table of the module. -/
  | external (index : Nat)
  | file (op : FileOp)
  | scalar (tag : Nat)
  | integer (natural : Bool) (digits : String)
  | string (value : String)
  | real (format : BinaryFloat.Format) (bits : Nat)
  | realNeg (format : BinaryFloat.Format)
  | ofInt (format : BinaryFloat.Format)
  | floor (format : BinaryFloat.Format)
  | complex (format : BinaryFloat.Format)
  | component (format : BinaryFloat.Format) (imaginary : Bool)
  | complexNeg (format : BinaryFloat.Format)
  | complexOp (format : BinaryFloat.Format) (op : Arithmetic)
  | floating (format : BinaryFloat.Format) (op : Arithmetic)
  | setCell | takeCell
  | numeric (natural : Bool) (op : Arithmetic)
  | negate | not | cast
  | equalText | equalBool
  | pair (natural : Bool)
  | project (natural second : Bool)
  | length | get | vector (element : Ty)
  | text (op : TextOp)
  | box (tag : Nat)
  | unbox
  | invoke (callee : Nat)
  | pure
  | fromFn (callee : Nat)
  | bind (callee : Nat)
  | token (optional : Bool)
  | read (bounded batch : Bool)
  | flush
  | showValue (tag : Nat)
  | line (pieces : Array Piece) (tags : Array Nat)
  deriving Inhabited

/-- Test tags from the outside in. The binding denotes the payload at
the matched depth. An empty path with no binding is a wildcard. -/
structure Alternative where
  tags : List Nat
  binding : Option Nat
  ownsFile : Bool
  deriving Inhabited

inductive Term where
  | localVar (slot : Nat)
  | op (code : Operation) (args : Array Term)
  | block (items : Array (Option Nat × Term)) (tail : Term)
  | cases (value : Term) (arms : Array (Alternative × Term))
  | propagate (value : Term) (convertInnerError : Bool)
  | range (slot : Nat) (natural inclusive : Bool) (lower upper body : Term)
  | leave (again : Bool)
  deriving Inhabited

/-- Borrow origins survive pure composition. A host input generation
changes when a read starts. A local cell has its own generation. -/
inductive Origin where
  | stdin
  | parameter (slot : Nat)
  | cell (slot : Nat)
  deriving Inhabited, BEq, Hashable

structure Loan where
  origin : Origin
  version : Nat
  deriving Inhabited, BEq

structure Value where
  ty : Ty
  term : Term
  effects : EffectBound := {}
  loan : Option Loan := none
  deriving Inhabited

def value (ty : Ty) (term : Term) : Value := {ty, term}

structure Procedure where
  /-- Slots are the parameter ordinals before capability erasure. -/
  params : Array Nat
  /-- A bind continuation receives its owned argument in a move cell. -/
  boxedContinuation : Bool
  body : Term
  effects : EffectBound
  origin : Option Origin
  /-- Parameters that a delayed input callback retains. Their supplied
  lifetimes must be independent of the input buffer. -/
  independent : Std.HashSet Nat
  cost : Nat
  span : Span
  deriving Inhabited

structure Module where
  /-- One place for each function of the program, so that the numbers in terms
  stay valid. A function that no body uses has no procedure and no code. -/
  procedures : Array (Option Procedure)
  entry : Option Nat
  delayed : Bool
  /-- The functions of ordinary modules that the procedures call. -/
  externals : Array External := #[]
  deriving Inhabited

def Ty.formatTag : Ty → Option Nat
  | .int | .i64 | .i32 => some 0
  | .nat | .u8 | .usize | .u64 => some 1
  | .bool => some 2
  | .unit => some 3
  | .string | .token => some 4
  | .pair .int => some 5
  | .pair .nat => some 6
  | .real .binary32 => some 7
  | .real .binary64 => some 8
  | _ => none

/-- Stable ErrorKind alternatives in runtime tag order. The last, unnamed
case forces a catch-all arm even when every public name is listed. -/
private def errorKinds : List String :=
  ["NotFound", "PermissionDenied", "ConnectionRefused", "ConnectionReset",
   "HostUnreachable", "NetworkUnreachable", "ConnectionAborted", "NotConnected",
   "AddrInUse", "AddrNotAvailable", "NetworkDown", "BrokenPipe",
   "AlreadyExists", "WouldBlock", "NotADirectory", "IsADirectory",
   "DirectoryNotEmpty", "ReadOnlyFilesystem", "StaleNetworkFileHandle", "InvalidInput",
   "InvalidData", "TimedOut", "WriteZero", "StorageFull",
   "NotSeekable", "QuotaExceeded", "FileTooLarge", "ResourceBusy",
   "ExecutableFileBusy", "Deadlock", "CrossesDevices", "TooManyLinks",
   "InvalidFilename", "ArgumentListTooLong", "Interrupted", "Unsupported",
   "UnexpectedEof", "OutOfMemory", "Other", ""]

/-- The tags agree with cli.Runtime. A nullary alternative is immediate. -/
def Ty.constructors : Ty → List (String × Option Ty)
  | .result a b => [("Ok", some a), ("Err", some b)]
  | .option t => [("None", none), ("Some", some t)]
  | .seekFrom => [("Start", some .u64), ("End", some .i64), ("Current", some .i64)]
  | .ioError => [("UnexpectedEOF", none), ("InvalidUTF8", some .utf8Error),
    ("InvalidInteger", none), ("OutOfRange", none), ("ReadFault", some .nat), ("WriteFault", some .nat),
    ("Os", some .i32), ("Kind", some .errorKind)]
  | .errorKind => errorKinds.map (·, none)
  | .bool => [("false", none), ("true", none)]
  | _ => []

def Ty.element? : Ty → Option Ty
  | .action t | .option t | .vec t | .pair t | .result t _ => some t
  | _ => none

def Ty.failure? : Ty → Option Ty
  | .result _ e => some e
  | _ => none

def Ty.variant (ty : Ty) (token : Tok) : Check (Nat × Option Ty) := do
  let pieces := token.text.splitOn "::"
  let owner := match ty with
    | .result .. => "Result"
    | .option .. => "Option"
    | .ioError => "IOError"
    | .errorKind => "ErrorKind"
    | .seekFrom => "SeekFrom"
    | _ => ""
  let name := pieces.getLast?.getD ""
  let invalid := problem "E_MATCH" s!"'{token.text}' is not a constructor of {ty.display}" token.span
  unless pieces == [name] || pieces == [owner, name] do throw invalid
  let choices := ty.constructors.toArray
  let some i := choices.findIdx? (·.1 == name) | throw invalid
  return (i, choices[i]!.2)

structure Matched where
  tags : List Nat
  var : Option (Tok × Ty)
  deriving Inhabited

def Pattern.elaborate (ty : Ty) : Pattern → Check Matched
  | .var t => do
    if t.text == "_" then
      requireAt (!ty.obligation) t.span "cannot discard a Result or an unexecuted StdIO" "E_UNUSED"
      return ⟨[], none⟩
    return ⟨[], some (t, ty)⟩
  | .alt t arg => do
    let (tag, payload) ← ty.variant t
    match arg, payload with
    | none, none => return ⟨[tag], none⟩
    | some pat, some payload =>
      let inner ← pat.elaborate payload
      return ⟨tag :: inner.tags, inner.var⟩
    | _, _ => throw (problem "E_MATCH" "constructor payload mismatch" t.span)

/-- A finite trie of covered alternatives. A wildcard subsumes every
possible suffix. Inflate only the branch currently being checked. -/
inductive Coverage where
  | empty
  | all
  | node (children : Array Coverage)
  deriving Inhabited

def Coverage.full : Coverage → Bool
  | .all => true
  | _ => false

def Coverage.insert (site : Span) : List Nat → Ty → Coverage → Check Coverage
  | _, _, .all => .error (problem "E_MATCH" "unreachable match arm" site)
  | [], _, _ => .ok .all
  | tag :: tail, ty, prior => do
    let choices := ty.constructors.toArray
    let some choice := choices[tag]? | throw (problem "E_MATCH" "invalid constructor tag" site)
    let children := match prior with
      | .node c => c
      | _ => Array.replicate choices.size .empty
    let child ← insert site tail (choice.2.getD .unit) children[tag]!
    let children := children.set! tag child
    return if children.all (·.full) then .all else .node children

end VastitasKernel.Effects
