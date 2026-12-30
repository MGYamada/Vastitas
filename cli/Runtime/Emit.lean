import cli.Runtime.IR

/-! Check the runtime instructions while lowering them. A failing check
discards the entire module. LLVM verifies the resulting SSA graph again. -/
namespace Vastitas.Runtime.IR

private structure Reg where
  type : Ty
  text : String
  id : Option Nat := none
  deriving Inhabited

private structure State where
  host : Host
  sig : Sig
  signatures : Std.HashMap String Sig
  text : String := ""
  here : String := "entry"
  closed : Bool := false
  next : Nat := 0
  values : Std.HashMap Nat Ty := {}
  strings : Std.HashMap String Nat := {}
  fields : List StreamField := []
  globals : String := ""
  claims : List Memory.Claim := []

/-- Programs may use the structured builders below. No public constructor
accepts LLVM text or gives a program access to the checker's state. -/
structure M (α : Type) where
  private mk ::
  private run : StateT State (Except String) α

instance : Monad M where
  pure a := ⟨pure a⟩
  bind m f := ⟨m.run >>= fun a => (f a).run⟩

private instance : MonadStateOf State M where
  get := ⟨get⟩
  set s := ⟨set s⟩
  modifyGet f := ⟨modifyGet f⟩

private instance : MonadExceptOf String M where
  throw msg := ⟨throw msg⟩
  tryCatch m f := ⟨tryCatch m.run fun e => (f e).run⟩

def targetHost : M Host := do return (← get).host

structure Function where
  sig : Sig
  body : M Unit
  internal : Bool := false
  promises : Promises := {}

def fn (name : String) (params : List Ty) (result : Ty) (body : M Unit) : Function :=
  { sig := { name, params, result }, body }

def helper (name : String) (params : List Ty) (result : Ty) (body : M Unit) : Function :=
  { fn name params result body with internal := true }

private def fresh : M Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

private def line (text : String) : M Unit := do
  if (← get).closed then throw "instruction after terminator"
  modify fun s => { s with text := s.text ++ "  " ++ text ++ "\n" }

private def stop (text : String) : M Unit := do
  line text
  modify fun s => { s with closed := true }

private def block (name : String) : M Unit :=
  modify fun s => { s with closed := false, here := name, text := s.text ++ name ++ ":\n" }

private def assign (ty : Ty) (text : String) : M Reg := do
  let id ← fresh
  let name := s!"%v{id}"
  line s!"{name} = {text}"
  modify fun s => { s with values := s.values.insert id ty }
  return ⟨ty,name,some id⟩

private def typed (r : Reg) : String := s!"{r.type.llvm} {r.text}"

private def expect (ty : Ty) (v : Reg) : M Unit := do
  unless ty.accepts v.type do throw s!"expected {repr ty}, got {repr v.type} at {v.text}"

private def memory (v : Reg) (need : Right) (bytes : Nat) (promise : Promises := {}) : M Unit := do
  let .ptr right extent _ := v.type | throw "expected a byte region"
  if v.text == "null" then throw "access through a null pointer"
  let limit := if extent == 0 then none else some extent
  let claim : Memory.Claim := ⟨right, need, limit, bytes, promise⟩
  modify fun s => { s with claims := claim :: s.claims }

private def literal (text : String) : M Reg := do
  let size := text.utf8ByteSize + 1
  let ty := Ty.ptr .read size
  if let some i := (← get).strings[text]? then return ⟨ty,s!"@.s{i}",none⟩
  let i := (← get).strings.size
  let name := s!"@.s{i}"
  let digit := fun b : UInt8 => Char.ofNat <| if b < 10 then b.toNat + 48 else b.toNat + 55
  let hex := text.toUTF8.foldl (fun a b => ((a.push '\\').push (digit (b / 16))).push (digit (b % 16))) ""
  let data := s!"{name} = private constant [{size} x i8] c\"{hex}\\00\", align 1\n"
  modify fun s => { s with strings := s.strings.insert text i, globals := s.globals ++ data }
  return ⟨ty,name,none⟩

private def parameterList (host : Host) (sig : Sig) (names : Bool) : String :=
  let fields := sig.params.mapIdx fun i t => t.param host ++ (if names then s!" %p{i}" else "")
  ", ".intercalate (fields ++ (if sig.variadic then ["..."] else []))

/-- A known-size byte region cannot be passed to a memory intrinsic
with an unbounded size. The dynamic loops have separate preflight. -/
private def span (ptr size : Reg) (right : Right) : M Unit := do
  let .ptr _ n _ := ptr.type | throw "expected a region"
  if let some bytes := size.text.toNat? then
    memory ptr right bytes
  else if n != 0 then
    throw "unbounded transfer on a fixed record"
  else
    memory ptr right 0

/-- Only a local slot with the native size and alignment can supply
the va_list. Taking even a byte offset discards that shape. -/
private def checkVaList (v : Reg) : M Unit := do
  unless (← get).sig.variadic do throw "variadic operation in a fixed signature"
  expect (.record .modify .vaList) v
  memory v .modify Shape.vaList.size

private def callMemory (name : String) (args : List Reg) : M Unit := do
  match name, args with
  | "llvm.memcpy.p0.p0.i64", [dst,src,n,_] =>
    span dst n .write
    span src n .read
  | "llvm.memset.p0.i64", [dst,_,n,_] => span dst n .write
  | "strncpy", [dst,_,n] => span dst n .write
  | "memset_pattern4", [dst,_,n] | "memset_pattern8", [dst,_,n]
  | "memset_pattern16", [dst,_,n] => span dst n .write
  | "llvm.va_start.p0", [v] | "llvm.va_end.p0", [v] => checkVaList v
  -- Preserve the capacity of a local array when the callee takes a
  -- pointer and a separate length, including the internal line helpers.
  | "snprintf", dst :: n :: _ | "vstorage_expect_message", dst :: n :: _ => span dst n .write
  | "vs_format", dst :: n :: _ | "vs_line", dst :: n :: _ => span dst n .modify
  | "read", [_,dst,n] => span dst n .write
  | "llvm.memmove.p0.p0.i64", [dst,src,n,_] =>
    span dst n .write
    span src n .read
  | "write", [_,src,n] | "vs_write", [_,src,n] | "vs_buffer_line", [src,n]
  | "vs_emit", [src,n] => span src n .read
  | "free", [ptr] =>
    unless ptr.type.canFree do throw "free requires an allocation base"
  | "calloc", [count,width] =>
    unless count.text == "1" && width.text == toString Shape.arena.size do
      throw "wrong arena allocation size"
  | _, _ => pure ()

private def applyCall (name : String) (args : List Reg) : M Reg := do
  let some sig := (← get).signatures[name]? | throw s!"unknown runtime callee {name}"
  unless args.length == sig.params.length || (sig.variadic && args.length ≥ sig.params.length) do
    throw s!"arity of {name}"
  let host := (← get).host
  let mut params := #[]
  for arg in args, i in [:args.length] do
    if let some ty := sig.params[i]? then
      expect ty arg
      if ty == .stats then throw "statistics result requires the host ABI"
      params := params.push s!"{ty.param host} {arg.text}"
    else
      unless [Ty.i32, .i64, .f64].contains arg.type || ro.accepts arg.type do
        throw "invalid variadic operand"
      params := params.push (typed arg)
  callMemory name args
  let types := if sig.variadic then s!" ({parameterList host sig false})" else ""
  let text := s!"call {sig.result.result}{types} @{name}({", ".intercalate params.toList})"
  if sig.result == .void then
    line text
    return ⟨.void, "",none⟩
  assign sig.result text

private def sameType (x y : Reg) : M Unit := do
  unless x.type == y.type do throw s!"different types at {typed x} and {typed y}"

/-- Resolve every operand from the current scope. No expression can introduce
a writable pointer by converting an integer or reading a read-only loan. -/
private def lower : E → M Reg
  | .arg i => do
    let some t := (← get).sig.params[i]? | throw s!"missing argument {i}"
    return ⟨t.value,s!"%p{i}",none⟩
  | .localVal i => do
    let some t := (← get).values[i]? | throw s!"out-of-scope value {i}"
    return ⟨t,s!"%v{i}",some i⟩
  | .const t v => do
    unless t.scalar && v < 2^(if t == .bit then 1 else 8*t.size) do throw "integer literal out of range"
    return ⟨t,toString v,none⟩
  | .null t => do
    unless t.llvm == "ptr" && t.validABI && t == t.value && t != .object && t != .step do
      throw "invalid null type"
    return ⟨t,"null",none⟩
  | .string text => literal text
  | .fileAlloc => do
    let base ← applyCall "malloc" [⟨.i64,toString Shape.file.size,none⟩]
    expect allocationPtr base
    assign filePtr s!"getelementptr i8, {typed base}, i64 0"
  | .fileObject state => do
    let data ← lower state
    expect filePtr data
    let s ← get
    unless s.signatures["vs_file_finalize"]? == some (Sig.mk "vs_file_finalize" .void [filePtr] false) &&
        s.signatures["vs_file_visit"]? == some (Sig.mk "vs_file_visit" .void [filePtr,.object] false) do
      throw "missing file external class"
    let obj ← applyCall "lean_alloc_small_object_core" [⟨.i32,"24",none⟩]
    expect .object obj
    -- lean_external_object on LP64. Bytes 4 and 5 belong to the allocator.
    line s!"store i32 1, {typed obj}, align 1"
    for (offset,v) in [(6,⟨Ty.i8,"0",none⟩),(7,⟨.i8,"254",none⟩),
                        (8,⟨ro,"@vs_file_class",none⟩),(16,data)] do
      let ptr ← assign wo s!"getelementptr i8, {typed obj}, i64 {offset}"
      line s!"store {typed v}, {typed ptr}, align 1"
    return obj
  | .fileState heap => do
    let obj ← lower heap
    expect .object obj
    let ptr ← assign ro s!"getelementptr i8, {typed obj}, i64 16"
    assign filePtr s!"load ptr, {typed ptr}, align 8"
  | .backendOnce => do
    let s ← get
    unless s.signatures["vg_initialize"]? == some (Sig.mk "vg_initialize" .void [] false) &&
        s.signatures["pthread_once"]? == some (Sig.mk "pthread_once" .i32 [rw,ro] false) do
      throw "missing backend initializer"
    unless s.fields.contains .once do
      -- Darwin arm64 uses a signature followed by eight opaque bytes.
      -- Linux x86-64 uses a zero-initialized int. Check both in the ABI probe.
      let init := if s.host == .darwin then s!"[2 x i64] [i64 {0x30B1BCBA}, i64 0]" else "i32 0"
      let decl := s!"@vg_once = internal global {init}, align 8\n"
      modify fun s => { s with fields := .once :: s.fields, globals := s.globals ++ decl }
    assign .i32 "call i32 @pthread_once(ptr @vg_once, ptr @vg_initialize)"
  | .stream f => do
    if f == .once then throw "opaque backend once cell"
    unless (← get).fields.contains f do
      let decl := s!"{f.name} = internal global [{f.size} x i8] zeroinitializer, align 8\n"
      modify fun s => { s with fields := f :: s.fields, globals := s.globals ++ decl }
    -- The append cursor of the byte buffer is checked by vs_buffer_line.
    let ty := match f with
      | .input | .buffer => rw
      | .token => Ty.slot
      | _ => .ptr .modify f.size
    return ⟨ty, f.name,none⟩
  | .bin op a b => do
    let x ← lower a
    let y ← lower b
    sameType x y
    let some t := op.result x.type | throw s!"invalid {op.op} on {typed x}"
    assign t s!"{op.op} {typed x}, {y.text}"
  | .fneg a => do
    let x ← lower a
    unless x.type == .f32 || x.type == .f64 do throw "expected floating-point operand"
    assign x.type s!"fneg {typed x}"
  | .join64 lo hi => do
    let x ← lower lo
    let y ← lower hi
    expect .i64 x
    expect .i64 y
    let first ← assign .i64x2 s!"insertelement <2 x i64> zeroinitializer, {typed x}, i32 0"
    assign .i64x2 s!"insertelement {typed first}, {typed y}, i32 1"
  | .splat a => do
    let x ← lower a
    let (t, lanes) ← match x.type with
      | .f32 => pure (Ty.f32x4, 4)
      | .f64 => pure (Ty.f64x2, 2)
      | _ => throw "expected floating-point operand"
    let first ← assign t s!"insertelement {t.llvm} zeroinitializer, {typed x}, i32 0"
    assign t s!"shufflevector {typed first}, {t.llvm} zeroinitializer, <{lanes} x i32> zeroinitializer"
  | .cast op ty a => do
    let x ← lower a
    let some code := op.op x.type ty | throw s!"invalid {repr op} from {typed x} to {repr ty}"
    assign ty s!"{code} {typed x} to {ty.llvm}"
  | .box v => do
    let r ← lower v
    expect .i64 r
    let shifted ← assign .i64 s!"shl {typed r}, 1"
    let tagged ← assign .i64 s!"or {typed shifted}, 1"
    assign .object s!"inttoptr {typed tagged} to ptr"
  | .rc e => do
    let obj ← lower e
    expect .object obj
    assign .i32 s!"load i32, {typed obj}, align 1"
  | .tag e => do
    let obj ← lower e
    expect .object obj
    let ref ← assign ro s!"getelementptr i8, {typed obj}, i64 7"
    assign .i8 s!"load i8, {typed ref}, align 1"
  | .field e second => do
    let obj ← lower e
    expect .object obj
    let ref ← assign ro s!"getelementptr i8, {typed obj}, i64 {if second then 16 else 8}"
    assign .object s!"load ptr, {typed ref}, align 1"
  | .payload kind heap => do
    let obj ← lower heap
    expect .object obj
    let (offset,size) := kind.span
    assign (.ptr .modify size) s!"getelementptr i8, {typed obj}, i64 {offset}"
  | .refSlot heap => do
    let obj ← lower heap
    expect .object obj
    assign .slot s!"getelementptr i8, {typed obj}, i64 8"
  | .arraySlot heap index => do
    let obj ← lower heap
    expect .object obj
    let i ← lower index
    expect .i64 i
    let data ← assign .slot s!"getelementptr i8, {typed obj}, i64 24"
    assign .slot s!"getelementptr ptr, {typed data}, {typed i}"
  | .actionStep action => do
    let obj ← lower action
    expect .object obj
    let addr ← assign ro s!"getelementptr i8, {typed obj}, i64 16"
    assign .step s!"load ptr, {typed addr}, align 1"
  | .runStep step arg => do
    let f ← lower step
    expect .step f
    let x ← lower arg
    expect .object x
    assign .object s!"call ptr {f.text}({typed x})"
  | .pair a b => do
    let x ← lower a
    let y ← lower b
    expect .object x
    expect .object y
    let obj ← applyCall "lean_alloc_small_object_core" [⟨.i32,"24",none⟩]
    expect .object obj
    -- The pinned allocator owns bytes 4 and 5. Tag zero, two pointers.
    line s!"store i32 1, {typed obj}, align 1"
    for (offset,v) in [(6,⟨Ty.i8,"2",none⟩),(7,⟨.i8,"0",none⟩),(8,x),(16,y)] do
      let ptr ← assign wo s!"getelementptr i8, {typed obj}, i64 {offset}"
      line s!"store {typed v}, {typed ptr}, align 1"
    return obj
  | .slot => assign .slot "alloca ptr, align 8"
  | .peek e => do
    let cell ← lower e
    expect .slot cell
    assign .object s!"load ptr, {typed cell}, align 8"
  | .mux c a b => do
    let cond ← lower c
    expect .bit cond
    let x ← lower a
    let y ← lower b
    sameType x y
    assign x.type s!"select {typed cond}, {typed x}, {typed y}"
  | .addr v displacement => do
    let base ← lower v
    let .ptr right extent _ := base.type | throw "address without a region"
    if base.text == "null" then throw "offset from null"
    let off ← lower displacement
    expect .i64 off
    let mut rest := 0
    if extent != 0 then
      let .const .i64 d := displacement | throw "a fixed record needs a static field offset"
      if d ≥ extent then throw "field exceeds the record"
      if base.type.pointee.isSome && d < 8 then throw "offset into a pointer field"
      rest := extent - d
    assign (.ptr right rest) s!"getelementptr i8, {typed base}, {typed off}"
  | .tableSlot table index => do
    let t ← lower table
    let i ← lower index
    expect tablePtr t
    expect .i64 i
    let off ← assign .i64 s!"mul {typed i}, {Shape.buffer.size}"
    assign bufferPtr s!"getelementptr i8, {typed t}, {typed off}"
  | .indirect e t => do
    let x ← lower e
    let some field := x.type.pointee | throw "record has no pointer field"
    unless t.accepts field do throw "invalid indirect access"
    memory x .read 8
    assign t s!"load ptr, {typed x}, align 1"
  | .load t a promise => do
    let x ← lower a
    if t.llvm == "ptr" || t == .void || t == .bit || x.type.pointee.isSome then
      throw "invalid load type"
    memory x .read t.size promise
    assign t s!"load {t.llvm}, {typed x}, align 1"
  | .stack size shape => do
    let fixed := [Shape.layout, .coefficient, .diagonal, .dense, .message, .vaList].contains shape && shape.size == size
    unless 0 < size && size ≤ 8192 && (shape == .bytes || fixed) do
      throw "invalid stack slot"
    assign (.ptr .modify size shape) s!"alloca i8, i64 {size}, align 16"
  | .call name args => do
    let result ← applyCall name (← args.attach.mapM fun a => lower a.val)
    if result.type == .void then throw s!"void value of {name}"
    return result
  | .vararg list ty => do
    let v ← lower list
    checkVaList v
    unless [Ty.object, .i32].contains ty do throw "invalid variadic load"
    assign ty s!"va_arg {typed v}, {ty.llvm}"
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem a.property; omega

/-- Bind once, including calls whose result occurs more than once. -/
def save (e : E) : M E := do
  let ref ← lower e
  return (ref.id.map E.localVal).getD e

def invoke (name : String) (args : List E) : M Unit := do
  let r ← applyCall name (← args.mapM lower)
  unless r.type == .void do throw s!"lost result of {name}"

def put (dest value : E) (promise : Promises := {}) : M Unit := do
  let x ← lower dest
  let y ← lower value
  if let some field := x.type.pointee then expect field y
  else if y.type == .bit || y.type.llvm == "ptr" then throw "invalid store type"
  memory x .write y.type.size promise
  line s!"store {typed y}, {typed x}, align 1"

def set64 (dest : E) (offset : Nat) (value : E) : M Unit := do
  let addr ← lower (dest.atByte offset)
  let y ← lower value
  expect .i64 y
  if addr.type.pointee.isSome then throw "integer in a pointer field"
  memory addr .write 8
  line s!"store {typed y}, {typed addr}, align 1"

def poke (cell value : E) : M Unit := do
  let x ← lower cell
  let y ← lower value
  expect .slot x
  expect .object y
  line s!"store {typed y}, {typed x}, align 8"

def setStep (heap step : E) : M Unit := do
  let obj ← lower heap
  let f ← lower step
  expect .object obj
  expect .step f
  let addr ← assign wo s!"getelementptr i8, {typed obj}, i64 16"
  line s!"store {typed f}, {typed addr}, align 1"

def setRC (heap count : E) : M Unit := do
  let x ← lower heap
  let y ← lower count
  expect .object x
  expect .i32 y
  line s!"store {typed y}, {typed x}, align 1"

/-- Set the header of a fresh Lean object, leaving the allocator bytes alone. -/
def initHeap (heap tag : E) (other : Nat) : M Unit := do
  let obj ← lower heap
  expect .object obj
  let kind ← lower tag
  expect .i8 kind
  let field ← lower (n8 other)
  setRC heap (n32 1)
  for (offset,value) in [(6,field),(7,kind)] do
    let addr ← assign wo s!"getelementptr i8, {typed obj}, i64 {offset}"
    line s!"store {typed value}, {typed addr}, align 1"

/-- Clear the field `m_cs_sz`. Only small objects of the allocator use it. -/
def clearSize (heap : E) : M Unit := do
  let obj ← lower heap
  expect .object obj
  let zero ← lower (n8 0)
  for offset in [4,5] do
    let addr ← assign wo s!"getelementptr i8, {typed obj}, i64 {offset}"
    line s!"store {typed zero}, {typed addr}, align 1"

def ret (value : E) : M Unit := do
  let x ← lower value
  expect (← get).sig.result x
  stop s!"ret {typed x}"

/-- The libc and Lean abort entries do not return. -/
def unreachableCode : M Unit := stop "unreachable"

def done : M Unit := do
  unless (← get).sig.result == .void do throw "missing return value"
  stop "ret void"

private def condJump (test : E) (yes no : String) : M Unit := do
  let c ← lower test
  expect .bit c
  stop s!"br {typed c}, label %{yes}, label %{no}"

private def jump (next : String) : M Unit := stop s!"br label %{next}"

def branch (test : E) (yes no : M Unit) : M Unit := do
  let i ← fresh
  let joinName := s!"join{i}"
  condJump test s!"yes{i}" s!"no{i}"
  let old := (← get).values
  block s!"yes{i}"
  yes
  let left := (← get).closed
  unless left do jump joinName
  modify fun s => { s with values := old }
  block s!"no{i}"
  no
  let right := (← get).closed
  unless right do jump joinName
  modify fun s => { s with values := old }
  unless left && right do block joinName

def whenE (test : E) (body : M Unit) : M Unit := branch test body (pure ())
def reject (test status : E) : M Unit := whenE test (ret status)

/-- Only a non-sticky shared heap reference reaches this operation. Guard
the atomic alignment before making the promise even on a malformed input. -/
def retainShared (heap : E) : M Unit := do
  let x ← lower heap
  expect .object x
  let bits ← assign .i64 s!"ptrtoint {typed x} to i64"
  let some id := bits.id | throw "missing reference address"
  whenE (((E.localVal id) &&& 3).ne 0) do
    invoke "llvm.trap" []
    unreachableCode
  discard <| assign .i32 s!"atomicrmw sub {typed x}, i32 1 monotonic, align 4"

/-- A counted loop with a pretest. Its increment is unflagged. The
induction variable never reaches the body with index = count. -/
def each (count : E) (body : E → M Unit) : M Unit := do
  let n ← lower count
  expect .i64 n
  let i ← fresh
  let old := (← get).values
  let before := (← get).here
  jump s!"head{i}"
  block s!"head{i}"
  let id := (← get).next
  let index ← assign .i64 s!"phi i64 [0, %{before}], [%next{i}, %latch{i}]"
  let test ← assign .bit s!"icmp ult {typed index}, {n.text}"
  stop s!"br {typed test}, label %body{i}, label %done{i}"
  block s!"body{i}"
  body (.localVal id)
  unless (← get).closed do jump s!"latch{i}"
  block s!"latch{i}"
  line s!"%next{i} = add {typed index}, 1"
  jump s!"head{i}"
  modify fun s => { s with values := old }
  block s!"done{i}"

def whileE (test : E) (body : M Unit) : M Unit := do
  let i ← fresh
  let old := (← get).values
  jump s!"check{i}"
  block s!"check{i}"
  condJump test s!"again{i}" s!"end{i}"
  block s!"again{i}"
  body
  unless (← get).closed do jump s!"check{i}"
  modify fun s => { s with values := old }
  block s!"end{i}"

def foreignFn (name : String) (params : List Ty) (result : Ty) : Sig :=
  { name, params, result }

def libc : List Sig := [
  foreignFn "malloc" [.i64] allocationPtr, foreignFn "calloc" [.i64,.i64] arenaPtr,
  foreignFn "realloc" [tablePtr,.i64] tablePtr, foreignFn "free" [rw] .void,
  foreignFn "llvm.memset.p0.i64" [wo,.i8,.i64,.bit] .void,
  foreignFn "llvm.memcpy.p0.p0.i64" [wo,ro,.i64,.bit] .void,
  foreignFn "strlen" [ro] .i64, foreignFn "write" [.i32,ro,.i64] .i64]

def memcpy (out src bytes : E) : M Unit :=
  invoke "llvm.memcpy.p0.p0.i64" [out,src,bytes,.const .bit 0]

def clear (ptr bytes : E) : M Unit :=
  invoke "llvm.memset.p0.i64" [ptr,n8 0,bytes,.const .bit 0]

def checkSignature (sig : Sig) : Except String Unit := do
  unless sig.name.length > 0 && sig.name.toList.all (fun c => c.isAlphanum || c == '_' || c == '.') do
    throw "invalid function name"
  if sig.params.contains .void || sig.result.value != sig.result ||
      !sig.params.all Ty.validABI || !sig.result.validABI then throw "invalid ABI types"
  if sig.params.contains .stats &&
      (sig.params.head? != some .stats || sig.result != .void || sig.params.count .stats != 1) then
    throw "invalid indirect return"

/-- This final check covers both arms of a branch even if only one is
reachable for any particular call. -/
def checkClaims : List Memory.Claim → Except String Unit
  | [] => .ok ()
  | c :: cs =>
    match c.check with
    | .error why => .error s!"{repr why} at {repr c}"
    | .ok () => checkClaims cs

theorem checkClaims_safe {claims : List Memory.Claim} (h : checkClaims claims = .ok ()) :
    ∀ c ∈ claims, c.Valid := by
  induction claims with
  | nil => simp
  | cons c cs ih =>
    cases hc : c.check <;> simp [checkClaims, hc] at h
    exact List.forall_mem_cons.mpr ⟨Memory.Claim.checked hc, ih h⟩

private def checkFunction (f : Function) (start : State) : Except String State := do
  unless f.promises.valid do throw "unsupported LLVM promise"
  let (_,s) ← f.body.run start
  unless s.closed do throw "unterminated function"
  checkClaims s.claims
  return s

/-- On the exact path to the printer, every recorded byte access has
the requested rights, default promises and a valid static bound, if known.
Dynamic spans still require the physical preflight in the routine. -/
private theorem checkFunction_safe {f start s} (h : checkFunction f start = .ok s) :
    f.promises = {} ∧ ∀ c ∈ s.claims, c.Valid := by
  unfold checkFunction Promises.valid at h
  by_cases hp : f.promises = {}
  · refine ⟨hp, ?_⟩
    cases he : f.body.run start with
    | error => simp [hp, he, bind, Except.bind] at h
    | ok result =>
      obtain ⟨_, state⟩ := result
      cases hc : state.closed <;> cases ha : checkClaims state.claims <;>
        simp [hp, he, hc, ha, bind, Except.bind, throw, throwThe, pure, Except.pure] at h
      subst s
      exact checkClaims_safe ha
  · simp [hp, bind, Except.bind, throw, throwThe] at h

/-- The header comes from the same target as the program. An empty header
is useful for the compiler-independent ABI tests with the host's clang. -/
def emit (host : Host) (externals : List Sig) (functions : List Function)
    (header : String := "") : Except String String := do
  let mut signatures := {}
  for sig in externals ++ functions.map (·.sig) do
    checkSignature sig
    if signatures.contains sig.name then throw s!"duplicate function {sig.name}"
    signatures := signatures.insert sig.name sig
  let mut module := header
  if signatures.contains "vs_file_finalize" then
    unless signatures["vs_file_finalize"]? == some (Sig.mk "vs_file_finalize" .void [filePtr] false) &&
        signatures["vs_file_visit"]? == some (Sig.mk "vs_file_visit" .void [filePtr,.object] false) &&
        !signatures.contains "vs_file_class" do throw "invalid file external class"
    module := module ++ "@vs_file_class = internal constant {ptr,ptr} {ptr @vs_file_finalize,ptr @vs_file_visit}, align 8\n"
  for sig in externals do
    module := module ++ s!"declare {sig.result.result} @{sig.name}({parameterList host sig false})\n"
  let mut strings := {}
  let mut fields := []
  for f in functions do
    let state : State := { host, sig := f.sig, signatures, strings, fields }
    match checkFunction f state with
    | .error e => throw s!"{f.sig.name}: {e}"
    | .ok s =>
      let linkage := if f.internal then "internal " else ""
      module := module ++ s.globals ++
        s!"define {linkage}{f.sig.result.result} @{f.sig.name}({parameterList host f.sig true}) \{\nentry:\n" ++
        s.text ++ "}\n"
      strings := s.strings
      fields := s.fields
  return module

end Vastitas.Runtime.IR
