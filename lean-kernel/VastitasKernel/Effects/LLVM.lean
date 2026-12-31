import VastitasKernel.TypeChecker
import VastitasKernel.LLVM.ExactFlowPrint
import VastitasKernel.ComplexDivision

set_option autoImplicit false

/-! Straight-line, branching and bounded range LLVM for the checked effect language.
All user text resides in length-delimited globals, printed bytewise.
Names of functions, labels and registers come from numeric identities. -/
namespace VastitasKernel.Effects.Native

inductive Kind where
  | void | ptr | i32 | i64 | real (format : BinaryFloat.Format)
  /-- The named aggregate of the ordinary emitter. -/
  | complex (format : BinaryFloat.Format)
  deriving BEq, Inhabited

def Kind.text : Kind → String
  | .void => "void"
  | .ptr => "ptr"
  | .i32 => "i32"
  | .i64 => "i64"
  | .real f => LLVM.ExactFlow.realType f
  | .complex f => LLVM.ExactFlow.complexType f

inductive Symbol where
  | entry
  | function (index : Nat)
  | callback (index : Nat)
  | continuation (index : Nat)
  | host (name : String)
  /-- A function of the module that the ordinary emitter made. -/
  | ordinary (index : Nat)
  deriving BEq, Inhabited

def Symbol.text : Symbol → String
  | .entry => "@main"
  | .function i => s!"@function.{i}"
  | .callback i => s!"@callback.{i}"
  | .continuation i => s!"@continuation.{i}"
  | .host name => "@vastitas_" ++ name ++ "_v1"
  | .ordinary i => String.join (LLVM.ExactFlow.fnName i)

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
  /-- The two named aggregates of complex values, as the ordinary emitter
  writes them. -/
  | aggregates
  | constant (id : Nat) (data : String)
  | beginFn (name : Symbol) (args : Array Nat)
  | close
  | call (dest : Nat) (kind : Kind) (fn : Symbol) (args : Args)
  | castBits (dest : Nat) (format : BinaryFloat.Format) (toFloat : Bool) (arg : Ref)
  /-- One component of a complex register. -/
  | component (dest : Nat) (format : BinaryFloat.Format) (value : Ref) (imaginary : Bool)
  /-- A complex register of two real registers. -/
  | aggregate (dest : Nat) (format : BinaryFloat.Format) (real imag : Ref)
  | floating (dest : Nat) (format : BinaryFloat.Format) (op : MidIR.RealOp) (args : Array Ref)
  | combine (dest : Nat) (both : Bool) (a b : Ref)
  | compare (dest : Nat) (format : BinaryFloat.Format) (op : MidIR.Comparison) (a b : Ref)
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
  | .aggregates => String.intercalate "\n" (LLVM.ExactFlow.complexLines.map String.join)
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
  | .castBits i f toFloat v =>
    let fp := LLVM.ExactFlow.realType f
    let raw := "i" ++ toString f.width
    let (src,dst) := if toFloat then (raw,fp) else (fp,raw)
    s!"  %r{i} = bitcast {src} {v.text} to {dst}"
  | .component i f v im =>
    s!"  %r{i} = extractvalue {(Kind.complex f).text} {v.text}, {if im then 1 else 0}"
  | .aggregate i f re im =>
    let z := (Kind.complex f).text
    let part := LLVM.ExactFlow.realType f
    s!"  %half{i} = insertvalue {z} poison, {part} {re.text}, 0\n" ++
    s!"  %r{i} = insertvalue {z} %half{i}, {part} {im.text}, 1"
  | .floating i f op args =>
    let lines := LLVM.ExactFlow.realLines f [s!"  %r{i} = "] 0 i
      (fun n => [args[n]!.text]) op (List.range args.size)
    String.intercalate "\n" (lines.map String.join)
  | .combine i both a b =>
    let op := if both then "and" else "or"
    s!"  %r{i} = {op} i32 {a.text}, {b.text}"
  | .compare i f op a b =>
    s!"  %pred{i} = fcmp {LLVM.ExactFlow.realPredicate op} {LLVM.ExactFlow.realType f} {a.text}, {b.text}\n" ++
    s!"  %r{i} = zext i1 %pred{i} to i32"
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
  /-- The functions of ordinary modules, each with its index in the module of
  the ordinary emitter, and the indices that this module has declared. -/
  callees : Array (External × Nat) := #[]
  declared : Std.HashMap Nat Signature := {}
  aggregates : Bool := false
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

def call (kind : Kind) (fn : Symbol) (args : Args) (output : Option Nat := none) : M Ref := do
  if let .host name := fn then
    let sig := Signature.mk kind (args.map (·.1))
    if let some known := (← get).externals[name]? then
      unless known == sig do throw (problem "E_INTERNAL" "runtime signature mismatch")
    else
      modify fun s => {s with externals := s.externals.insert name sig}
      emit (.decl fn sig) true
  if let .ordinary index := fn then
    let sig := Signature.mk kind (args.map (·.1))
    if let some known := (← get).declared[index]? then
      unless known == sig do throw (problem "E_INTERNAL" "two signatures for one ordinary function")
    else
      if !(← get).aggregates && (sig.result :: sig.params.toList).any (· matches .complex _) then
        modify fun s => {s with aggregates := true}
        emit .aggregates true
      modify fun s => {s with declared := s.declared.insert index sig}
      emit (.decl fn sig) true
  let dest ← match output with | none => fresh | some n => pure n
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
  | .copyBytes => "io_copy_bytes"
  | .byteAt => "io_byte_at"
  | .subBytes => "io_sub_bytes"
  | .filled => "io_filled"
  | .byteCapacity => "io_byte_capacity"
  | .asText => "io_as_text"
  | .errorKind => "io_error_kind"
  | .rawError => "io_raw_error"

private def numberSymbol (natural : Bool) (name : String) : String :=
  (if natural then "nat_" else "int_") ++ name

private def bitsKind (f : BinaryFloat.Format) : Kind := if f == .binary32 then .i32 else .i64

private def unpack (f : BinaryFloat.Format) (v : Ref) : M Ref :=
  call (bitsKind f) (.host ("io_bits" ++ toString f.width)) #[ptr v]

private def pack (f : BinaryFloat.Format) (v : Ref) : M Ref :=
  host ("io_f" ++ toString f.width) #[(bitsKind f,v)]

private def castBits (f : BinaryFloat.Format) (toFloat : Bool) (v : Ref) : M Ref := do
  let i ← fresh
  emit (.castBits i f toFloat v)
  return .reg i

private def fpOp (f : BinaryFloat.Format) (op : MidIR.RealOp) (args : Array Ref) : M Ref := do
  let i ← fresh
  emit (.floating i f op args)
  return .reg i

private def part (f : BinaryFloat.Format) (z : Ref) (im : Bool) : M Ref :=
  call (bitsKind f) (.host ("io_part" ++ toString f.width)) #[ptr z, word im.toNat]

private def joinParts (f : BinaryFloat.Format) (a b : Ref) : M Ref :=
  host ("io_z" ++ toString f.width) #[(bitsKind f,a), (bitsKind f,b)]

private abbrev Parts := ComplexDivision.Complex Ref

private def parts (f : BinaryFloat.Format) (z : Ref) : M Parts := do
  return ⟨← castBits f true (← part f z false), ← castBits f true (← part f z true)⟩

private def joinComplex (f : BinaryFloat.Format) (z : Parts) : M Ref := do
  joinParts f (← castBits f false z.real) (← castBits f false z.imag)

/-- Intermediate real values stay in registers. Only the returned pair of
bit patterns is boxed for the StdIO function ABI. -/
private def complexOp (f : BinaryFloat.Format) (op : Arithmetic) (a b : Ref) : M Ref := do
  let x ← parts f a
  let y ← parts f b
  let step := fun (k : MidIR.Arithmetic) (r s : Ref) => fpOp f (.binary k) #[r,s]
  if op == .eq || op == .ne then
    let k := if op == .eq then MidIR.Comparison.eq else .ne
    let re ← fresh
    let im ← fresh
    let i ← fresh
    emit (.compare re f k x.real y.real)
    emit (.compare im f k x.imag y.imag)
    emit (.combine i (op == .eq) (.reg re) (.reg im))
    return ← host "io_scalar" #[(.i32,.reg i)]
  let z ← match op with
    | .add | .sub => do
      let k := if op == .add then MidIR.Arithmetic.add else .sub
      pure (ComplexDivision.Complex.mk (← step k x.real y.real) (← step k x.imag y.imag))
    | .mul => ComplexDivision.productM (step .add) (step .sub) (step .mul) x y
    | .div => do
      let one ← castBits f true (.num (BinaryFloat.one f).bits.toNat)
      ComplexDivision.graphM one (fun r => fpOp f (.scalar .abs) #[r])
        (step .add) (step .sub) (step .mul) (step .div) x y
    | _ => throw (problem "E_INTERNAL" "unexpected complex comparison")
  joinComplex f z

private def realOp (f : BinaryFloat.Format) (args : Array Ref) (op : Option Arithmetic) : M Ref := do
  let raw ← args.mapM fun v => do castBits f true (← unpack f v)
  let dst ← fresh
  let ar : Sum MidIR.RealOp MidIR.Comparison := match op with
    | none => .inl .neg
    | some .add => .inl (.binary .add) | some .sub => .inl (.binary .sub)
    | some .mul => .inl (.binary .mul) | some .div => .inl (.binary .div)
    | some .eq => .inr .eq | some .ne => .inr .ne
    | some .lt => .inr .lt | some .le => .inr .le
    | some .gt => .inr .gt | some .ge => .inr .ge
  match ar with
  | .inr k =>
    emit (.compare dst f k raw[0]! raw[1]!)
    host "io_scalar" #[(.i32,.reg dst)]
  | .inl arith =>
    emit (.floating dst f arith raw)
    pack f (← castBits f false (.reg dst))

/-- Call a function of the ordinary emitter. It borrows its integers and
pairs, and the caller owns the result, as here. A Boolean and the unit value
are an `i32` there and a scalar here. A real or complex value is in registers
there and a box of its bit patterns here. -/
private def external (index : Nat) (args : Array Ref) : M Ref := do
  let some (callee, symbol) := (← get).callees[index]?
    | throw (problem "E_INTERNAL" "missing function of an ordinary module")
  unless callee.params.size == args.size do throw (problem "E_INTERNAL" "wrong number of arguments")
  let mut passed : Args := #[]
  for kind in callee.params, v in args do
    match kind with
    | .object => passed := passed.push (ptr v)
    | .tag => passed := passed.push (.i32, ← call .i32 (.host "io_tag") #[ptr v])
    | .real f => passed := passed.push (.real f, ← castBits f true (← unpack f v))
    | .complex f =>
      let z ← parts f v
      let i ← fresh
      emit (.aggregate i f z.real z.imag)
      passed := passed.push (.complex f, .reg i)
  match callee.result with
  | .object => call .ptr (.ordinary symbol) passed
  | .tag => host "io_scalar" #[(.i32, ← call .i32 (.ordinary symbol) passed)]
  | .real f => pack f (← castBits f false (← call (.real f) (.ordinary symbol) passed))
  | .complex f =>
    let z ← call (.complex f) (.ordinary symbol) passed
    let re ← fresh
    let im ← fresh
    emit (.component re f z false)
    emit (.component im f z true)
    joinComplex f ⟨.reg re, .reg im⟩

private def fileSymbol : FileOp → String
  | .open => "io_file_open"
  | .options => "io_file_options"
  | .option => "io_file_option"
  | .read => "io_file_read"
  | .readExact => "io_file_read_exact"
  | .readToEnd => "io_file_read_to_end"
  | .readToString => "io_file_read_to_string"
  | .write => "io_file_write"
  | .writeAll => "io_file_write_all"
  | .flush => "io_file_flush"
  | .seek => "io_file_seek"
  | .rewind => "io_file_rewind"
  | .position => "io_file_position"
  | .seekRelative => "io_file_seek_relative"
  | .copy => "io_file_copy"
  | .reader => "io_file_reader"
  | .writer => "io_file_writer"
  | .fillBuf => "io_file_fill_buf"
  | .consume => "io_file_consume"
  | .readUntil => "io_file_read_until"
  | .readLine => "io_file_read_line"
  | .innerReader => "io_file_inner_reader"
  | .innerWriter => "io_file_inner_writer"
  | .recoverWriter => "io_file_recover_writer"
  | .innerError => "io_file_inner_error"
  | .capacity => "io_file_capacity"
  | .buffer => "io_file_buffer"
  | .fsRead => "io_file_fs_read"
  | .fsReadToString => "io_file_fs_read_to_string"
  | .fsWrite => "io_file_fs_write"

private def operation (op : Operation) (args : Array Ref) : M Ref := do
  let parameters := args.map ptr
  match op with
  | .external index => external index args
  | .scalar tag => host "io_scalar" #[word tag]
  | .integer nat digits => host (numberSymbol nat "decimal") #[ptr (← constant digits)]
  | .string s => host "io_text" #[ptr (← constant s), size s.utf8ByteSize, size s.length]
  | .real f bits => pack f (.num bits)
  | .ofInt f =>
    let x ← call (.real f) (.host ("f" ++ toString f.width ++ "_of_int")) parameters
    pack f (← castBits f false x)
  | .floor f =>
    let x ← castBits f true (← unpack f args[0]!)
    host ("floor_f" ++ toString f.width) #[(.real f,x)]
  | .complex f => joinParts f (← unpack f args[0]!) (← unpack f args[1]!)
  | .component f im => pack f (← part f args[0]! im)
  | .complexNeg f =>
    let x ← parts f args[0]!
    joinComplex f ⟨← fpOp f .neg #[x.real], ← fpOp f .neg #[x.imag]⟩
  | .complexOp f op => complexOp f op args[0]! args[1]!
  | .realNeg f => realOp f args none
  | .floating f code => realOp f args (some code)
  | .file code => host (fileSymbol code) parameters
  | .setCell => host "io_set" parameters
  | .takeCell => host "io_take" parameters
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
  | .text .subBytes =>
    host (textSymbol .subBytes) (if parameters.size == 2 then parameters.push (ptr .null) else parameters)
  | .text code => host (textSymbol code) parameters
  | .vector element =>
    let kind := if element == .u8 then 2 else if element == .i64 then 1 else 0
    let mut vector ← host "io_vector" #[word kind, word args.size]
    for a in args do vector ← host "io_push" #[ptr vector, ptr a, word kind]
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

private structure Loop where
  advance : Nat
  exit : Nat
  depth : Nat

private structure Frame where
  locals : Std.HashMap Nat Ref := {}
  owned : List Ref := []
  target : Option Loop := none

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
    if i+1 < n || (alt.binding.isSome && !alt.ownsFile) then payload ← host "io_peek" #[ptr payload]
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
    | .leave again =>
      let some loop := f.target | throw (problem "E_LOOP" "missing loop destination")
      for ref in f.owned.take (f.owned.length - loop.depth) do dropRef ref
      emit (.jump (if again then loop.advance else loop.exit))
      -- Dead continuation for the expression result, including case joins.
      label (← fresh)
      host "io_scalar" #[word 0]
    | .range slot natural inclusive lo hi body =>
      let start ← lower fuel f lo
      let stop ← lower fuel (f.hold start) hi
      let one ← operation (.integer natural "1") #[]
      let entry := (← get).current
      let header ← fresh
      let inside ← fresh
      let advance ← fresh
      let exit ← fresh
      let index ← fresh
      let next ← fresh
      emit (.jump header)
      label header
      emit (.phi index #[(start,entry),(.reg next,advance)])
      let cond ← call .i32 (.host (numberSymbol natural (if inclusive then "le" else "lt")))
        #[ptr (.reg index),ptr stop]
      let flag ← fresh
      emit (.test flag cond 1)
      emit (.branch flag inside exit)
      label inside
      -- The header owns one counter, including on a break or an early ?.
      let nested := (((f.hold stop).hold one).hold (.reg index)).bind slot (.reg index)
      let target := some (Loop.mk advance exit nested.owned.length)
      let result ← lower fuel {nested with target} body
      dropRef result
      emit (.jump advance)
      label advance
      discard (call .ptr (.host (numberSymbol natural "add")) #[ptr (.reg index),ptr one] next)
      dropRef (.reg index)
      emit (.jump header)
      label exit
      dropRef (.reg index)
      dropRef one
      dropRef stop
      host "io_scalar" #[word 0]
    | .propagate item convert =>
      let result ← lower fuel f item
      let ok ← fresh
      let failure ← fresh
      branch result 0 ok failure
      label failure
      for v in f.owned do dropRef v
      if convert then
        let failure ← host "io_inner_failure" #[ptr result]
        dropRef result
        emit (.ret .ptr failure)
      else emit (.ret .ptr result)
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
    let some (some fn) := m.procedures[i]? | throw (problem "E_FUNCTION" "missing callback")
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
    let some (some proc) := m.procedures[i]? | throw (problem "E_FUNCTION" "missing continuation")
    let arg ← if proc.boxedContinuation then do
        let boxed ← host "io_box" #[word 0,ptr payload]
        dropRef payload
        pure boxed
      else pure payload
    let next ← call .ptr (.function i) #[ptr arg]
    dropRef arg
    let result ← host "io_run" #[ptr next]
    dropRef next
    emit (.ret .ptr result)
    emit .close

private def entry (i : Nat) (delayed primitives : Bool) : M Unit := do
  emit (.beginFn .entry #[])
  label (← fresh)
  -- The caller of the ordinary functions starts the runtime that they use.
  effect (if primitives then "initialize_primitives" else "initialize")
  if delayed then effect "io_start"
  let start ← call .ptr (.function i) #[]
  let mut value := start
  if delayed then
    value ← host "io_run" #[ptr start]
    dropRef start
  let status ← call .i32 (.host (if delayed then "io_finish" else "exit_status")) #[ptr value]
  emit (.ret .i32 status)
  emit .close

/-- The module of the ordinary functions that a program calls: for each entry
of `Module.externals` its index there, and whether a function there applies an
indexed primitive. -/
structure Callees where
  symbols : Array Nat := #[]
  primitives : Bool := false

def compile (m : Module) (header : LLVM.TargetHeader) (callees : Callees := {}) : Check Image := do
  let some main := m.entry | throw (problem "E_MAIN" "an executable effects unit needs main")
  unless callees.symbols.size == m.externals.size do
    throw (problem "E_INTERNAL" "the ordinary functions of the program have no module")
  let build : M Unit := do
    for proc in m.procedures, i in [:m.procedures.size] do
      if let some proc := proc then procedure proc i
    wrappers m
    entry main m.delayed callees.primitives
  let (_, state) ← build.run {size := header.print.length, callees := m.externals.zip callees.symbols}
  return ⟨header, state.globals, state.code⟩

/-- This equality concerns the bytes of the instruction image. It does
not assert a theorem about LLVM, the runtime ABI or native execution. -/
structure Output (j : Lean.Json) (header : LLVM.TargetHeader) where
  request : ResourceSource.Wire.TypedProgram j .native
  accepted : ResourceSource.Wire.typeCheck j .native = .ok request
  module : Module
  selected : request.effects = some module
  callees : Callees
  image : Image
  lowered : compile module header callees = .ok image
  text : String
  exactBytes : text.toUTF8 = image.bytes

def emitChecked {j : Lean.Json} {request : ResourceSource.Wire.TypedProgram j .native}
    (accepted : ResourceSource.Wire.typeCheck j .native = .ok request)
    {m : Module} (selected : request.effects = some m) (header : LLVM.TargetHeader)
    (callees : Callees := {}) : Check (Output j header) := do
  match lowered : compile m header callees with
  | .error d => throw d
  | .ok image =>
    let some text := String.fromUTF8? image.bytes | throw (problem "E_INTERNAL" "invalid LLVM bytes")
    if exactBytes : text.toUTF8 = image.bytes then
      return ⟨request, accepted, m, selected, callees, image, lowered, text, exactBytes⟩
    throw (problem "E_INTERNAL" "LLVM text differs from the checked image")

end VastitasKernel.Effects.Native
