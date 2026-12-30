import cli.Runtime.Memory
import Std.Data.HashMap

/-! The instruction vocabulary of the runtime. There is no raw instruction
or user-supplied IR. Values refer to formal arguments or to numbered SSA
definitions. The printer checks each use, including calls in both arms. -/
namespace Vastitas.Runtime.IR

inductive Host where
  | darwin | linux
  deriving BEq, Repr

/-- The first word of these records has a declared pointer type. Ordinary
byte regions have no such field. An offset into a record loses the tag. -/
inductive Shape where
  | bytes | allocation | arena | table | buffer | file | dense | layout | coefficient | diagonal | message | vaList
  deriving BEq, DecidableEq, Repr, Inhabited

def Shape.size : Shape → Nat
  | .bytes | .allocation | .table => 0
  | .arena => 88
  | .buffer | .message | .diagonal | .vaList => 24
  | .layout | .coefficient => 40
  | .file => 48
  | .dense => 64

/-- A fixed extent bounds a record or local array. Regions obtained from
an arena have a dynamic extent established by physical preflight. -/
inductive Ty where
  | void | bit | i8 | i32 | i64 | i128 | f32 | f64 | i64x2 | f32x4 | f64x2
  | ptr (right : Right) (extent : Nat) (shape : Shape := .bytes)
  | object | slot | step
  | layout | coefficient | diagonal | stats
  deriving BEq, DecidableEq, Repr, Inhabited

def ro := Ty.ptr .read 0
def rw := Ty.ptr .modify 0
def wo := Ty.ptr .write 0

def Ty.record (right : Right) (shape : Shape) : Ty := .ptr right shape.size shape
def allocationPtr := Ty.record .modify .allocation
def arenaPtr := Ty.record .modify .arena
def tablePtr := Ty.record .modify .table
def bufferPtr := Ty.record .modify .buffer
def filePtr := Ty.record .modify .file

/-- A descriptor may grant at most its own rights on the pointee. In
particular a read-only dense descriptor never grants a writable view. -/
def Ty.pointee : Ty → Option Ty
  | .ptr .modify _ .arena => some tablePtr
  | .ptr .modify _ .buffer => some allocationPtr
  | .ptr .modify _ .file => some .object
  | .ptr .modify _ .dense => some rw
  | .ptr .read _ .dense | .ptr _ _ .diagonal => some ro
  | .ptr .modify _ .message => some wo
  | _ => none

/-- A record carries its whole ABI extent. Indirect arguments only enter
through the platform ABI or through a local, aligned copy of the record. -/
def Ty.validABI : Ty → Bool
  | .ptr _ _ .bytes => true
  | .ptr _ _ .layout | .ptr _ _ .coefficient | .ptr _ _ .diagonal | .ptr _ _ .vaList => false
  | .ptr _ n shape => n == shape.size
  | .slot | .i64x2 | .f32x4 | .f64x2 => false
  | _ => true

/-- Byte offsets lose the allocation tag, as do loans of the payload. -/
def Ty.canFree : Ty → Bool
  | .ptr .modify _ k => k == .allocation || k == .arena || k == .table || k == .file
  | _ => false

def Ty.size : Ty → Nat
  | .void => 0
  | .bit | .i8 => 1
  | .i32 | .f32 => 4
  | .i128 | .i64x2 | .f32x4 | .f64x2 => 16
  | _ => 8

def Ty.scalar : Ty → Bool
  | .bit | .i8 | .i32 | .i64 | .i128 => true
  | _ => false

def Ty.llvm : Ty → String
  | .void => "void" | .bit => "i1" | .i8 => "i8" | .i32 => "i32" | .i64 => "i64"
  | .i128 => "i128" | .f32 => "float" | .f64 => "double"
  | .i64x2 => "<2 x i64>"
  | .f32x4 => "<4 x float>" | .f64x2 => "<2 x double>" | _ => "ptr"

def Ty.result (t : Ty) : String := match t with
  | .bit => "zeroext i1"
  | .i8 => "zeroext i8"
  | _ => t.llvm

/-- The system ABI passes large records indirectly. Linux x86-64
copies the aggregate on the caller's stack. Darwin arm64 passes a pointer.
The statistics result uses the platform's aggregate return convention. -/
def Ty.param (host : Host) (ty : Ty) : String :=
  match ty, host with
  | .layout, .linux | .coefficient, .linux => "ptr byval([40 x i8]) align 8"
  | .diagonal, .linux => "ptr byval([24 x i8]) align 8"
  | .stats, _ => "ptr sret([64 x i8]) align 8"
  | .i8, _ => "i8 zeroext"
  | _, _ => ty.llvm

def Ty.value : Ty → Ty
  | .coefficient => .record .read .coefficient
  | .layout => .record .read .layout
  | .diagonal => .record .read .diagonal
  | .stats => .ptr .write 64
  | t => t

def Ty.accepts (requested actual : Ty) : Bool :=
  match requested.value, actual.value with
  | .ptr r n k, .ptr s m l => s.allows r && n ≤ m && (k == .bytes || k == l)
  | a, b => a == b

inductive Bin where
  | add | sub | mul | udiv | urem | sdiv | srem
  | shl | lshr | ashr | and | or | xor
  | eq | ne | ult | ule | slt | sle
  | fadd | fsub | fmul | fdiv | oeq | ogt | olt
  deriving BEq, Repr

def Bin.op : Bin → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .udiv => "udiv" | .urem => "urem"
  | .sdiv => "sdiv" | .srem => "srem" | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"
  | .and => "and" | .or => "or" | .xor => "xor"
  | .eq => "icmp eq" | .ne => "icmp ne" | .ult => "icmp ult" | .ule => "icmp ule"
  | .slt => "icmp slt" | .sle => "icmp sle"
  | .fadd => "fadd" | .fsub => "fsub" | .fmul => "fmul" | .fdiv => "fdiv" | .oeq => "fcmp oeq" | .ogt => "fcmp ogt" | .olt => "fcmp olt"

def Bin.result (op : Bin) (t : Ty) : Option Ty :=
  let fp := t == .f32 || t == .f64
  match op with
  | .fadd | .fsub | .fmul | .fdiv => if fp || t == .f32x4 || t == .f64x2 then some t else none
  | .xor => if t.scalar || t == .i64x2 then some t else none
  | .oeq | .ogt | .olt => if fp then some .bit else none
  | .eq | .ne => if t.scalar || t.llvm == "ptr" then some .bit else none
  | .ult | .ule | .slt | .sle => if t.scalar then some .bit else none
  | _ => if t.scalar then some t else none

inductive Convert where
  | sign | zero | narrow | bits | address | floating | integer | single | double
  deriving BEq, Repr

def Convert.op (c : Convert) (a b : Ty) : Option String :=
  match c with
  | .sign | .zero | .narrow => do
    guard (a.scalar && b.scalar)
    let width := fun t => if t == Ty.bit then 1 else 8*t.size
    if c == .narrow then
      guard (width b < width a)
      return "trunc"
    guard (width a < width b)
    return if c == .zero then "zext" else "sext"
  | .bits => if [(Ty.i64,Ty.f64),(.f64,.i64),(.i32,.f32),(.f32,.i32),
                 (.i64x2,.f32x4),(.i64x2,.f64x2)].contains (a,b) then
      some "bitcast" else none
  | .address => if a.llvm == "ptr" && b == .i64 then some "ptrtoint" else none
  | .integer => if a == .f64 && b == .i64 then some "fptosi" else none
  | .floating => if a == .i64 && b == .f64 then some "sitofp" else none
  | .single => if a == .f64 && b == .f32 then some "fptrunc" else none
  | .double => if a == .f32 && b == .f64 then some "fpext" else none

/-- Process-local storage. The backend publishes its snapshot through pthread_once. -/
inductive StreamField where
  | buffer | used | terminal | deferred
  | input | cursor | available | position | ended | readError | skipping | token
  | channel | writeError
  | configuration | configured | compatible | once
  deriving BEq, Inhabited, Repr

def StreamField.name : StreamField → String
  | .input => "@vs_input" | .cursor => "@vs_cursor" | .available => "@vs_available"
  | .position => "@vs_position" | .ended => "@vs_ended" | .skipping => "@vs_skipping"
  | .token => "@vs_token" | .readError => "@vs_read_error"
  | .channel => "@vs_channel" | .writeError => "@vs_output_error"
  | .configuration => "@vg_config"
  | .configured => "@vg_configured"
  | .compatible => "@vg_compatible"
  | .once => "@vg_once"
  | .buffer => "@vs_buffer" | .used => "@vs_used"
  | .terminal => "@vs_terminal" | .deferred => "@vs_deferred"

def StreamField.size : StreamField → Nat
  | .configuration => 256
  | .once => 16
  | .buffer | .input => 65536
  | _ => 8

/-- LP64 payloads of the pinned Lean runtime. The header and object
references are kept outside the byte spans of these views. -/
inductive Payload where
  | word | complex | slice | vector | text | stringData | scalarData
  deriving BEq, Repr

def Payload.span : Payload → Nat × Nat
  | .word => (8,8) | .complex => (8,16) | .slice => (16,16)
  | .vector => (8,16) | .text => (8,24)
  | .stringData => (32,0) | .scalarData => (24,0)

inductive E where
  | arg (index : Nat)
  | localVal (id : Nat)
  | const (ty : Ty) (value : Nat)
  | null (ty : Ty)
  | stream (field : StreamField)
  | fileAlloc
  | fileObject (state : E)
  | fileState (heap : E)
  | backendOnce
  | string (text : String)
  | bin (op : Bin) (x y : E)
  | fneg (x : E)
  | splat (x : E)
  | join64 (lo hi : E)
  | cast (op : Convert) (ty : Ty) (x : E)
  /-- Encode a scalar Lean object. An integer cannot introduce a region. -/
  | box (word : E)
  | rc (heap : E)
  | tag (heap : E)
  | field (heap : E) (second : Bool)
  | payload (kind : Payload) (heap : E)
  | refSlot (heap : E)
  | arraySlot (heap index : E)
  | actionStep (action : E)
  | runStep (step arg : E)
  | pair (first second : E)
  | slot
  | peek (cell : E)
  | mux (test left right : E)
  | addr (base offset : E)
  | tableSlot (table index : E)
  | indirect (record : E) (type : Ty)
  | load (type : Ty) (ptr : E) (promise : Promises := {})
  | stack (length : Nat) (shape : Shape := .bytes)
  | call (name : String) (args : List E)
  | vararg (list : E) (ty : Ty)
  deriving Inhabited

instance (n : Nat) : OfNat E n where ofNat := .const .i64 n
instance : Add E where add := .bin .add
instance : Sub E where sub := .bin .sub
instance : Mul E where mul := .bin .mul
instance : Div E where div := .bin .udiv
instance : Mod E where mod := .bin .urem
instance : AndOp E where and := .bin .and
instance : OrOp E where or := .bin .or
instance : HXor E E E where hXor := .bin .xor
instance : ShiftLeft E where shiftLeft := .bin .shl
instance : ShiftRight E where shiftRight := .bin .lshr

def n := E.const .i64
def n32 := E.const .i32
def n8 := E.const .i8
def p := E.arg
def E.eq := E.bin .eq
def E.ne := E.bin .ne
def E.lt := E.bin .ult
def E.le := E.bin .ule
def E.gt (x y : E) := y.lt x
def E.ge (x y : E) := y.le x
def E.negated (x : E) := x ^^^ E.const .bit 1
def E.word := E.cast .zero .i64
def E.low := E.cast .narrow .i32
def E.byte := E.cast .narrow .i8
def E.bits := E.cast .address .i64
def E.isNull (x : E) := x.bits.eq 0
def E.atByte (x : E) (i : Nat) := if i == 0 then x else E.addr x (n i)
def E.get (x : E) (i : Nat) := E.load .i64 (x.atByte i)
def E.get8 (x : E) (i : Nat) := (E.load .i8 (x.atByte i)).word
def E.get32 (x : E) (i : Nat) := (E.load .i32 (x.atByte i)).word
def E.getPtr (x : E) (t := rw) := E.indirect x t

structure Sig where
  name : String
  result : Ty
  params : List Ty
  variadic : Bool := false
  deriving BEq, Repr, Inhabited

end Vastitas.Runtime.IR
