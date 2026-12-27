import VastitasKernel.Effects.Elaborate
import VastitasKernel.LLVM.Syntax

set_option autoImplicit false

/-! Straight-line and branching LLVM for the checked effect language.
All user text resides in length-delimited globals, printed bytewise.
Names of functions, labels and registers come from numeric identities. -/
namespace VastitasKernel.Effects.Native

inductive Kind where
  | void | ptr | i32 | i64
  deriving BEq, Inhabited

def Kind.text : Kind → String
  | .void => "void"
  | .ptr => "ptr"
  | .i32 => "i32"
  | .i64 => "i64"

inductive Symbol where
  | entry
  | function (index : Nat)
  | callback (index : Nat)
  | continuation (index : Nat)
  | host (name : String)
  deriving BEq, Inhabited

def Symbol.text : Symbol → String
  | .entry => "@main"
  | .function i => s!"@function.{i}"
  | .callback i => s!"@callback.{i}"
  | .continuation i => s!"@continuation.{i}"
  | .host name => "@vastitas_" ++ name ++ "_v1"

inductive Ref where
  | arg (id : Nat)
  | reg (id : Nat)
  | global (id : Nat)
  | address (symbol : Symbol)
  | null
  | num (n : Nat)
  deriving Inhabited

def Ref.text : Ref → String
  | .arg i => s!"%a{i}"
  | .reg i => s!"%r{i}"
  | .global i => s!"@data.{i}"
  | .address symbol => symbol.text
  | .null => "null"
  | .num n => toString n

abbrev Args := Array (Kind × Ref)
def ptr (v : Ref) : Kind × Ref := (.ptr, v)
def word (n : Nat) : Kind × Ref := (.i32, .num n)
def size (n : Nat) : Kind × Ref := (.i64, .num n)

structure Signature where
  result : Kind
  params : Array Kind
  deriving BEq, Inhabited

inductive Line where
  | decl (name : Symbol) (type : Signature)
  | constant (id : Nat) (data : String)
  | beginFn (name : Symbol) (args : Array Nat)
  | close
  | call (dest : Nat) (kind : Kind) (fn : Symbol) (args : Args)
  | label (id : Nat)
  | jump (id : Nat)
  | test (id : Nat) (operand : Ref) (tag : Nat)
  | branch (flag yes no : Nat)
  | phi (dest : Nat) (choices : Array (Ref × Nat))
  | ret (kind : Kind) (value : Ref)
  | unreachable
  deriving Inhabited

private def encode (s : String) : String := Id.run do
  let digits := "0123456789ABCDEF".toUTF8
  let hex := fun n => Char.ofNat digits[n]!.toNat
  let mut out := ""
  for byte in s.toUTF8.data do
    out := ((out.push '\\').push (hex (byte.toNat / 16))).push (hex (byte.toNat % 16))
  return out

private def comma (values : Array String) := String.intercalate ", " values.toList

def Line.render : Line → String
  | .decl fn sig =>
    s!"declare {sig.result.text} {fn.text}({comma (sig.params.map (·.text))})"
  | .constant id data =>
    s!"@data.{id} = private constant [{data.utf8ByteSize+1} x i8] c\"{encode data}\\00\""
  | .beginFn fn args =>
    let header := if fn == .entry then "define i32" else "define internal ptr"
    s!"{header} {fn.text}({comma (args.map fun n => s!"ptr %a{n}")}) \{"
  | .close => "}"
  | .call dest kind fn args =>
    let target := if kind == .void then "" else s!"%r{dest} = "
    let params := comma (args.map (fun (k, v) => k.text ++ " " ++ v.text))
    s!"  {target}call {kind.text} {fn.text}({params})"
  | .label i => s!"b{i}:"
  | .jump i => s!"  br label %b{i}"
  | .test i v tag => s!"  %r{i} = icmp eq i32 {v.text}, {tag}"
  | .branch flag yes no => s!"  br i1 %r{flag}, label %b{yes}, label %b{no}"
  | .phi dest choices =>
    let inputs := comma (choices.map fun (v, b) => s!"[ {v.text}, %b{b} ]")
    s!"  %r{dest} = phi ptr {inputs}"
  | .ret kind v => s!"  ret {kind.text} {v.text}"
  | .unreachable => "  unreachable"

structure Image where
  header : LLVM.TargetHeader
  globals : Array Line
  code : Array Line

def Image.bytes (image : Image) : ByteArray := Id.run do
  let mut out := ByteArray.mk image.header.print.toArray
  for lines in #[image.globals, image.code] do
    for line in lines do out := (out ++ line.render.toUTF8).push 10
  return out

structure State where
  counter : Nat := 0
  current : Nat := 0
  size : Nat := 0
  globals : Array Line := #[]
  code : Array Line := #[]
  externals : Std.HashMap String Signature := {}
  callbacks : Std.TreeSet Nat := {}
  continuations : Std.TreeSet Nat := {}

abbrev M := StateT State Check

def fresh : M Nat := do
  let n := (← get).counter
  modify fun s => {s with counter := n+1}
  return n

def maxBytes := 16777216

def emit (line : Line) (global := false) : M Unit := do
  let bytes := (← get).size + line.render.utf8ByteSize + 1
  if bytes > maxBytes then throw (problem "E_LIMIT" "StdIO LLVM module exceeds 16 MiB")
  if global then modify fun s => {s with globals := s.globals.push line, size := bytes}
  else modify fun s => {s with code := s.code.push line, size := bytes}

def constant (s : String) : M Ref := do
  if s.utf8ByteSize*3 > maxBytes then throw (problem "E_LIMIT" "literal exceeds native module size")
  let i ← fresh
  emit (.constant i s) true
  return .global i

def label (i : Nat) : M Unit := do
  emit (.label i)
  modify fun s => {s with current := i}

def call (kind : Kind) (fn : Symbol) (args : Args) : M Ref := do
  if let .host name := fn then
    let sig := Signature.mk kind (args.map (·.1))
    if let some known := (← get).externals[name]? then
      unless known == sig do throw (problem "E_INTERNAL" "runtime signature mismatch")
    else
      modify fun s => {s with externals := s.externals.insert name sig}
      emit (.decl fn sig) true
  let dest ← fresh
  emit (.call dest kind fn args)
  return .reg dest

def effect (name : String) (args : Args := #[]) : M Unit := do
  discard (call .void (.host name) args)

def host (name : String) (args : Args := #[]) : M Ref := call .ptr (.host name) args
def dropRef (v : Ref) : M Unit := effect "release" #[ptr v]

def branch (v : Ref) (tag yes no : Nat) : M Unit := do
  let operand ← call .i32 (.host "io_tag") #[ptr v]
  let flag ← fresh
  emit (.test flag operand tag)
  emit (.branch flag yes no)

private def suffix : Arithmetic → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

private def textSymbol : TextOp → String
  | .bytes => "io_bytes"
  | .scalars => "io_scalars"
  | .boundary => "io_boundary"
  | .slice => "io_slice"
  | .fromBytes => "io_from_bytes"
  | .asBytes => "io_bytes_of"

private def numberSymbol (natural : Bool) (name : String) : String :=
  (if natural then "nat_" else "int_") ++ name

private def operation (op : Operation) (args : Array Ref) : M Ref := do
  let parameters := args.map ptr
  match op with
  | .scalar tag => host "io_scalar" #[word tag]
  | .integer nat digits => host (numberSymbol nat "decimal") #[ptr (← constant digits)]
  | .string s => host "io_text" #[ptr (← constant s), size s.utf8ByteSize, size s.length]
  | .numeric nat code =>
    let sym := numberSymbol nat (suffix code)
    if code.comparison then
      let bit ← call .i32 (.host sym) parameters
      host "io_scalar" #[(.i32, bit)]
    else host sym parameters
  | .negate => host "int_neg" parameters
  | .not => host "io_not" parameters
  | .cast => host "nat_to_int" parameters
  | .equalText => host "io_equal" parameters
  | .equalBool => host "io_equal_bool" parameters
  | .pair nat => host (numberSymbol nat "pair") parameters
  | .project nat second => host (numberSymbol nat (if second then "pair_second" else "pair_first")) parameters
  | .length => host "io_length" parameters
  | .get => host "io_at" parameters
  | .text code => host (textSymbol code) parameters
  | .vector bounded =>
    let mut vector ← host "io_vector" #[word (if bounded then 1 else 0), word args.size]
    for a in args do vector ← host "io_push" #[ptr vector, ptr a]
    return vector
  | .box tag => host "io_box" (#[word tag] ++ parameters)
  | .unbox => host "io_get" parameters
  | .invoke i => call .ptr (.function i) parameters
  | .pure => host "io_make" (#[ptr .null] ++ parameters)
  | .fromFn i =>
    modify fun s => {s with callbacks := s.callbacks.insert i}
    let data ← match args[0]? with
      | none => host "io_scalar" #[word 0]
      | some a => pure a
    host "io_make" #[ptr (.address (.callback i)), ptr data]
  | .bind i =>
    modify fun s => {s with continuations := s.continuations.insert i}
    host "io_make" (#[ptr (.address (.continuation i))] ++ parameters)
  | .token optional =>
    host "io_token" #[word (if optional then 1 else 0), ptr (args[0]?.getD .null)]
  | .read bounded batch =>
    host (if batch then "io_read_vec" else "io_read") (#[word (if bounded then 1 else 0)] ++ parameters)
  | .flush => host "io_flush"
  | .showValue tag => host "io_show" (parameters.push (word tag))
  | .line pieces tags =>
    effect "io_begin"
    for p in pieces do
      match p with
      | .text s => effect "io_literal" #[ptr (← constant s), size s.utf8ByteSize]
      | .field i width binary site =>
        let some v := args[i]? | throw (problem "E_FORMAT" "missing field argument" site)
        let some tag := tags[i]? | throw (problem "E_FORMAT" "missing field type" site)
        effect "io_field" #[ptr v, word tag, word (if binary then 1 else 0), word width]
    host "io_end"

private structure Frame where
  locals : Std.HashMap Nat Ref := {}
  owned : List Ref := []

private def Frame.hold (f : Frame) (v : Ref) : Frame :=
  {f with owned := v :: f.owned}

private def Frame.bind (f : Frame) (slot : Nat) (v : Ref) : Frame :=
  {f with locals := f.locals.insert slot v}

/-- Test a nested tag only after the parent constructor is known. Peeks
borrow the live scrutinee. The selected arm acquires its own result. -/
private def arm (f : Frame) (v : Ref) (alt : Alternative) (fail : Nat) : M Frame := do
  let mut payload := v
  let n := alt.tags.length
  for tag in alt.tags, i in [:n] do
    let matched ← fresh
    branch payload tag matched fail
    label matched
    if i+1 < n || alt.binding.isSome then payload ← host "io_peek" #[ptr payload]
  if let some slot := alt.binding then return f.bind slot payload
  return f

/-- Every normal edge returns an owned object. On the failure edge of ?
the Err itself changes only its static success type. All other references
owned by the enclosing expression are released before returning it. -/
private def lower : Nat → Frame → Term → M Ref
  | 0, _, _ => throw (problem "E_LIMIT" "native expression nesting exceeded")
  | fuel+1, f, term => do
    match term with
    | .localVar n =>
      let some v := f.locals[n]? | throw (problem "E_INTERNAL" "missing local operand")
      effect "retain" #[ptr v]
      return v
    | .op code args =>
      let mut values := #[]
      let mut frame := f
      for arg in args do
        let v ← lower fuel frame arg
        values := values.push v
        frame := frame.hold v
      let result ← operation code values
      for v in values do dropRef v
      return result
    | .block items tail =>
      let mut frame := f
      let mut saved := #[]
      for (slot, item) in items do
        let v ← lower fuel frame item
        if let some n := slot then
          frame := (frame.hold v).bind n v
          saved := saved.push v
        else dropRef v
      let result ← lower fuel frame tail
      for v in saved.reverse do dropRef v
      return result
    | .propagate item =>
      let result ← lower fuel f item
      let ok ← fresh
      let failure ← fresh
      branch result 0 ok failure
      label failure
      for v in f.owned do dropRef v
      emit (.ret .ptr result)
      label ok
      let payload ← host "io_get" #[ptr result]
      dropRef result
      return payload
    | .cases item arms =>
      let v ← lower fuel f item
      let join ← fresh
      let mut inputs := #[]
      for (alt, body) in arms do
        let fail ← fresh
        let localFrame ← arm (f.hold v) v alt fail
        let result ← lower fuel localFrame body
        inputs := inputs.push (result, (← get).current)
        emit (.jump join)
        label fail
      emit .unreachable
      label join
      let dest ← fresh
      emit (.phi dest inputs)
      dropRef v
      return .reg dest

private def procedure (proc : Procedure) (i : Nat) : M Unit := do
  emit (.beginFn (.function i) proc.params)
  label (← fresh)
  let mut frame : Frame := {}
  for slot in proc.params do frame := frame.bind slot (.arg slot)
  let result ← lower (maxDepth*3) frame proc.body
  emit (.ret .ptr result)
  emit .close

private def wrappers (m : Module) : M Unit := do
  for i in (← get).callbacks do
    let some fn := m.procedures[i]? | throw (problem "E_FUNCTION" "missing callback")
    emit (.beginFn (.callback i) #[0])
    label (← fresh)
    let arg := if fn.params.isEmpty then #[] else #[ptr (.arg 0)]
    let result ← call .ptr (.function i) arg
    emit (.ret .ptr result)
    emit .close
  for i in (← get).continuations do
    emit (.beginFn (.continuation i) #[0])
    label (← fresh)
    let payload ← host "io_run" #[ptr (.arg 0)]
    let next ← call .ptr (.function i) #[ptr payload]
    dropRef payload
    let result ← host "io_run" #[ptr next]
    dropRef next
    emit (.ret .ptr result)
    emit .close

private def entry (i : Nat) (delayed : Bool) : M Unit := do
  emit (.beginFn .entry #[])
  label (← fresh)
  effect "initialize"
  if delayed then effect "io_start"
  let start ← call .ptr (.function i) #[]
  let mut value := start
  if delayed then
    value ← host "io_run" #[ptr start]
    dropRef start
  let status ← call .i32 (.host (if delayed then "io_finish" else "exit_status")) #[ptr value]
  emit (.ret .i32 status)
  emit .close

def compile (m : Module) (header : LLVM.TargetHeader) : Check Image := do
  let some main := m.entry | throw (problem "E_MAIN" "an executable effects unit needs main")
  let build : M Unit := do
    for proc in m.procedures, i in [:m.procedures.size] do procedure proc i
    wrappers m
    entry main m.delayed
  let (_, state) ← build.run {size := header.print.length}
  return ⟨header, state.globals, state.code⟩

/-- This equality concerns the bytes of the instruction image. It does
not assert a theorem about LLVM, the runtime ABI or native execution. -/
structure Output (j : Lean.Json) (header : LLVM.TargetHeader) where
  request : ResourceSource.Wire.CheckedEffects j true
  accepted : ResourceSource.Wire.checkEffects j true = .ok request
  image : Image
  lowered : compile request.module header = .ok image
  text : String
  exactBytes : text.toUTF8 = image.bytes

def check (j : Lean.Json) (header : LLVM.TargetHeader) : Check (Output j header) := do
  match accepted : ResourceSource.Wire.checkEffects j true with
  | .error d => throw d
  | .ok req =>
    match lowered : compile req.module header with
    | .error d => throw d
    | .ok image =>
      let some text := String.fromUTF8? image.bytes | throw (problem "E_INTERNAL" "invalid LLVM bytes")
      if exactBytes : text.toUTF8 = image.bytes then return ⟨req, accepted, image, lowered, text, exactBytes⟩
      throw (problem "E_INTERNAL" "LLVM text differs from the checked image")

end VastitasKernel.Effects.Native
