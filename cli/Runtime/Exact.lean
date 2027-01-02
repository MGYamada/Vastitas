import cli.Runtime.Emit

/-! Borrowing ABI of ExactFlow. On the pinned 64-bit Lean runtime a scalar
Nat holds 63 bits and a scalar Int holds the low 32 bits of the signed
value. All other integers stay in the runtime's arbitrary precision format.
The result owns a reference even for a projection or repeated pair field. -/
namespace Vastitas.Runtime.Exact
open IR

def obj := Ty.object
def v (name : String) := s!"vastitas_{name}_v1"
def scalar (a : E) := (a.bits &&& 1).ne 0
def unbox (a : E) := a.bits >>> 1
def signed (a : E) := E.cast .sign .i64 (unbox a).low

def imports : List Sig :=
  [foreignFn "llvm.trap" [] .void, foreignFn "lean_initialize_runtime_module" [] .void,
   foreignFn "lean_io_mark_end_initialization" [] .void,
   foreignFn "lean_cstr_to_nat" [ro] obj, foreignFn "lean_cstr_to_int" [ro] obj,
   foreignFn "lean_alloc_small_object_core" [.i32] obj, foreignFn "lean_dec_ref_cold" [obj] .void,
   foreignFn "lean_big_usize_to_nat" [.i64] obj, foreignFn "lean_big_size_t_to_int" [.i64] obj,
   foreignFn "lean_big_int64_to_int" [.i64] obj, foreignFn "lean_int64_of_big_int" [obj] .i64,
   foreignFn "lean_nat_log2" [obj] obj, foreignFn "lean_big_int_to_nat" [obj] obj,
   foreignFn "lean_nat_overflow_mul" [.i64,.i64] obj, foreignFn "lean_int_big_neg" [obj] obj,
   foreignFn "mi_malloc" [.i64] obj, foreignFn "lean_array_push" [obj,obj] obj,
   foreignFn "memcmp" [ro,ro,.i64] .i32, foreignFn "lean_mk_string_unchecked" [ro,.i64,.i64] obj] ++
  ["nat","int"].flatMap fun kind =>
    let ops := if kind == "nat" then ["div","mod"] else ["ediv","emod"]
    (["add","sub","mul"] ++ ops ++ ["eq","lt","le"]).map fun name =>
      foreignFn s!"lean_{kind}_big_{name}" [obj,obj] (if ["eq","lt","le"].contains name then .bit else obj)

def keep (a : E) := invoke (v "retain") [a]
def drop (a : E) := invoke (v "release") [a]

/-- Positive counts belong to one thread. Zero is persistent. Shared
counts use the pinned sticky interval and a relaxed atomic increment of
their magnitude. The allocator aligns heap headers to eight bytes. -/
private def retain := fn (v "retain") [obj] .void do
  let a := p 0
  whenE (scalar a) done
  let count ← save (.rc a)
  whenE (.bin .slt (n32 0) count) do
    setRC a (count + n32 1)
    done
  whenE (count.gt (n32 0x90000000)) (retainShared a)
  done

private def release := fn (v "release") [obj] .void do
  let a := p 0
  whenE (scalar a) done
  let count ← save (.rc a)
  whenE (.bin .slt (n32 1) count) do
    setRC a (count - n32 1)
    done
  whenE (count.ne (n32 0)) (invoke "lean_dec_ref_cold" [a])
  done

private def decimal (kind : String) := fn (v (kind ++ "_decimal")) [ro] obj do
  ret (.call s!"lean_cstr_to_{kind}" [p 0])

private def pair (kind : String) := fn (v (kind ++ "_pair")) [obj,obj] obj do
  keep (p 0)
  keep (p 1)
  ret (.pair (p 0) (p 1))

private def projection (kind : String) (second : Bool) :=
  fn (v (kind ++ if second then "_pair_second" else "_pair_first")) [obj] obj do
    let field ← save (.field (p 0) second)
    keep field
    ret field

/-- An option without a value is the scalar 0. An option with a value is an
object with the tag 1 and that one field, as the runtime of Lean has `Option`.
The argument is the unit value. -/
private def optionNone := fn (v "option_none") [.i32] obj do
  ret (.box 0)

private def optionSome := fn (v "option_some") [obj] obj do
  keep (p 0)
  let out ← save (.call "lean_alloc_small_object_core" [n32 16])
  initHeap out (n8 1) 1
  poke (.refSlot out) (p 0)
  ret out

private def optionIsSome := fn (v "option_is_some") [obj] .i32 do
  ret (.cast .zero .i32 (scalar (p 0)).negated)

/-- The value of the option. For an option without one, the default value of
the payload type, which the second argument selects: 1 is a pair of zeros, 2
is the vector without an item, 3 is the string without a byte, and 0 is the
scalar 0, which is the zero of `Nat` and `Int` and the option without a value. -/
private def optionGet := fn (v "option_get") [obj,.i32] obj do
  whenE (scalar (p 0)) do
    reject ((p 1).eq (n32 0)) (.box 0)
    reject ((p 1).eq (n32 2)) (.call (v "vec_new") [n32 0])
    reject ((p 1).eq (n32 3)) (.call (v "text") [.string "",0,0])
    ret (.pair (.box 0) (.box 0))
  let value ← save (.field (p 0) false)
  keep value
  ret value

/-- A result is an object with one field: the tag 0 with the value for `Ok`,
and the tag 1 with the error for `Err`. The runtime of the macro and IO route
boxes the two constructors in the same way, so a result passes between the
two routes. -/
private def resultBox (name : String) (tag : Nat) := fn (v name) [obj] obj do
  keep (p 0)
  let out ← save (.call "lean_alloc_small_object_core" [n32 16])
  initHeap out (n8 tag) 1
  poke (.refSlot out) (p 0)
  ret out

private def resultIsOk := fn (v "result_is_ok") [obj] .i32 do
  ret (.cast .zero .i32 ((E.tag (p 0)).eq (n8 0)))

/-- The part of a result with the tag `tag`. For a result with the other
tag, the default value of the type of the part, which the second argument
selects as for the payload of an option. -/
private def resultGet (name : String) (tag : Nat) := fn (v name) [obj,.i32] obj do
  whenE ((E.tag (p 0)).ne (n8 tag)) do
    reject ((p 1).eq (n32 0)) (.box 0)
    reject ((p 1).eq (n32 2)) (.call (v "vec_new") [n32 0])
    reject ((p 1).eq (n32 3)) (.call (v "text") [.string "",0,0])
    ret (.pair (.box 0) (.box 0))
  let value ← save (.field (p 0) false)
  keep value
  ret value

/-- The constructors of an `IOError` by the key of the runtime, with the tag
and whether the constructor has a part. The tags follow `IOFault` of the
kernel, and the runtime of the macro and IO route has the same ones. -/
def faults : List (String × Nat × Bool) :=
  [("unexpected_eof", 0, false), ("invalid_utf8", 1, true), ("invalid_integer", 2, false),
   ("out_of_range", 3, false), ("read_fault", 4, true), ("write_fault", 5, true), ("os", 6, true),
   ("kind", 7, true)]

/-- An `IOError` of a constructor. A constructor without a part is the scalar
of its tag, and one with a part is an object with that tag and the part as
its one field. The runtime of the macro and IO route boxes the constructors
in the same way, so an `IOError` passes between the two routes. -/
private def faultBox (key : String) (tag : Nat) (part : Bool) :=
  if part then resultBox ("fault_" ++ key) tag
  else fn (v ("fault_" ++ key)) [] obj do ret (.box (n tag))

/-- The tag of the constructor of an `IOError`, as a `Nat`. The scalar of a
constructor without a part is that `Nat`. -/
private def faultTag := fn (v "fault_tag") [obj] obj do
  reject (scalar (p 0)) (p 0)
  ret (.box (E.tag (p 0)).word)

/-- The part of an `IOError` with the tag `tag`. For another constructor, the
scalar 0, which is the default value of the type of every part. -/
private def faultGet (key : String) (tag : Nat) := fn (v ("fault_get_" ++ key)) [obj] obj do
  reject (scalar (p 0)) (.box 0)
  reject ((E.tag (p 0)).ne (n8 tag)) (.box 0)
  let value ← save (.field (p 0) false)
  keep value
  ret value

/-- The number of the items and the capacity of a vector, after its header. -/
private def vecHeader (x : E) := E.payload .vector x

/-- A vector is an array of the runtime of Lean: the header with the tag 246,
the number of the items, the capacity, and then the items. The argument is
the unit value. The memory comes from `mi_malloc`, as that runtime takes it,
and a failure ends the program. -/
private def vecNew := fn (v "vec_new") [.i32] obj do
  let out ← save (.call "mi_malloc" [n 24])
  whenE out.isNull do
    invoke "llvm.trap" []
    unreachableCode
  clearSize out
  initHeap out (n8 246) 0
  put (vecHeader out) 0
  set64 (vecHeader out) 8 0
  ret out

/-- The vector with one more item at its end. Both arguments are borrowed,
so the runtime copies the items. -/
private def vecPush := fn (v "vec_push") [obj,obj] obj do
  keep (p 0)
  keep (p 1)
  ret (.call "lean_array_push" [p 0,p 1])

private def vecLen := fn (v "vec_len") [obj] obj do
  ret (.box ((vecHeader (p 0)).get 0))

/-- The index as a machine word, or the number of the items `p 1` for an
index that is negative or not below that number. A scalar `Int` has 32 bits,
and a negative one is a large unsigned word. A large integer is below the
number of the items only where that number has more than 31 bits. -/
private def vecIndex := helper "vx_index" [obj,.i64] .i64 do
  let index := p 0
  whenE (scalar index) do
    let i ← save (signed index)
    ret (.mux (i.lt (p 1)) i (p 1))
  reject ((p 1).le 2147483647) (p 1)
  reject ((E.call (v "int_lt") [index,.box 0]).ne (n32 0)) (p 1)
  let size ← save (.call "lean_big_size_t_to_int" [p 1])
  let below ← save (E.call (v "int_lt") [index,size])
  drop size
  reject (below.eq (n32 0)) (p 1)
  ret (.call "lean_int64_of_big_int" [index])

/-- The item at an index as an option, and the option without a value for an
index that is negative or not below the number of the items. -/
private def vecGet := fn (v "vec_get") [obj,obj] obj do
  let size ← save ((vecHeader (p 0)).get 0)
  let i ← save (.call "vx_index" [p 1,size])
  reject (i.ge size) (.box 0)
  let value ← save (E.peek (.arraySlot (p 0) i))
  keep value
  let out ← save (.call "lean_alloc_small_object_core" [n32 16])
  initHeap out (n8 1) 1
  poke (.refSlot out) value
  ret out

/-- The size with the final NUL, the capacity and the number of the scalars
of a string, after its header. -/
private def textHeader (s : E) := E.payload .text s

/-- The bytes of a string. -/
private def textData (s : E) := E.payload .stringData s

/-- A string is the string object of the runtime of Lean: the header with the
tag 249, the size with a final NUL, the capacity, the number of the scalars
and then the bytes. The runtime of the macro and IO route has the same object
for an owned string, so one passes between the two routes. The function
copies `p 1` bytes, which hold `p 2` scalars, and the result owns the string. -/
private def textNew := fn (v "text") [ro,.i64,.i64] obj do
  ret (.call "lean_mk_string_unchecked" [p 0,p 1,p 2])

/-- The number of the bytes of a string, as a `Nat`. -/
private def textBytes := fn (v "text_bytes") [obj] obj do
  ret (.box ((textHeader (p 0)).get 0 - 1))

/-- The number of the scalars of a string, as a `Nat`. -/
private def textScalars := fn (v "text_scalars") [obj] obj do
  ret (.box ((textHeader (p 0)).get 16))

/-- Whether two strings have the same bytes. -/
private def textSame := helper "vx_text_same" [obj,obj] .bit do
  let size ← save ((textHeader (p 0)).get 0)
  reject (size.ne ((textHeader (p 1)).get 0)) (.const .bit 0)
  ret ((E.call "memcmp" [textData (p 0),textData (p 1),size]).eq (n32 0))

/-- The equality of two strings, or its negation. -/
private def textCompare (name : String) (equal : Bool) := fn (v name) [obj,obj] .i32 do
  let same := E.call "vx_text_same" [p 0,p 1]
  ret (.cast .zero .i32 (if equal then same else same.negated))

/-- Whether a byte offset of type `Int` is the start of a scalar or the end
of the string. `vx_index` gives the number after the size for an offset that
is negative or beyond the end. A byte that continues a scalar has the two
high bits `10`. -/
private def textBoundary := fn (v "text_boundary") [obj,obj] .i32 do
  let size ← save ((textHeader (p 0)).get 0 - 1)
  let i ← save (.call "vx_index" [p 1,size + 1])
  reject (i.gt size) (n32 0)
  reject (i.eq size) (n32 1)
  ret (.cast .zero .i32 ((((E.addr (textData (p 0)) i).get8 0) &&& 0xc0).ne 0x80))

private def toInt := fn (v "nat_to_int") [obj] obj do
  let a := p 0
  whenE (scalar a) do
    let val ← save (unbox a)
    reject (val.le 2147483647) a
    ret (.call "lean_big_size_t_to_int" [val])
  keep a
  ret a

def returnInt (num : E) : M Unit := do
  let x ← save num
  reject ((x + 2147483648).le 4294967295) (.box x.low.word)
  ret (.call "lean_big_int64_to_int" [x])

private def neg := fn (v "int_neg") [obj] obj do
  whenE (scalar (p 0)) (returnInt (0 - signed (p 0)))
  ret (.call "lean_int_big_neg" [p 0])

inductive Arithmetic where
  | add | sub | mul | div
  deriving BEq

private def suffix : Arithmetic → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

def tagMask {α : Type} [AndOp α] [OfNat α 1] (a b : α) := a &&& b &&& 1

/-- One mask recognizes exactly the cases selected by two scalar tests. -/
theorem tagMask_iff (a b : BitVec 64) :
    tagMask a b ≠ 0 ↔ a &&& 1 ≠ 0 ∧ b &&& 1 ≠ 0 := by
  simp only [tagMask, ne_eq, BitVec.toNat_eq, BitVec.toNat_and,
    (show (0 : BitVec 64).toNat = 0 by rfl),
    (show (1 : BitVec 64).toNat = 1 by rfl), Nat.and_one_is_mod]
  have h : (a.toNat &&& b.toNat) % 2 = 1 ↔ a.toNat % 2 = 1 ∧ b.toNat % 2 = 1 :=
    Nat.and_mod_two_eq_one
  omega

def maxImmediate : Nat := 2^63 - 1

/-- Both untagged operands fit in 63 bits. The sum fits a word and
the immediate test is exactly the range check for tagging it again. -/
theorem sum_bound (a b : BitVec 64) :
    let v := a.toNat / 2 + b.toNat / 2
    v < 2^64 ∧ (v ≤ maxImmediate ↔ 2*v + 1 < 2^64) ∧ (2*v + 1) / 2 = v := by
  have ha := a.isLt
  have hb := b.isLt
  unfold maxImmediate
  omega

private def bothSmall := (tagMask (p 0).bits (p 1).bits).ne 0

/-- A Nat sum fits 64 bits. Multiplication checks the full product before
narrowing. Neither operation discards the high bits of an overflow. -/
private def nat (op : Arithmetic) := fn (v ("nat_" ++ suffix op)) [obj,obj] obj do
  whenE bothSmall do
    let a ← save (unbox (p 0))
    let b ← save (unbox (p 1))
    match op with
    | .add =>
      let sum ← save (a+b)
      reject (sum.le (n maxImmediate)) (.box sum)
      ret (.call "lean_big_usize_to_nat" [sum])
    | .sub => ret (.box (.mux (a.lt b) 0 (a-b)))
    | .mul =>
      let product ← save (E.cast .zero .i128 a * E.cast .zero .i128 b)
      reject (product.le (.const .i128 maxImmediate)) (.box (.cast .narrow .i64 product))
      ret (.call "lean_nat_overflow_mul" [a,b])
    | .div =>
      reject (b.eq 0) (.box 0)
      ret (.box (a/b))
  ret (.call ("lean_nat_big_" ++ suffix op) [p 0,p 1])

/-- Widen before every operation, including INT32_MIN / -1. Adjust a
negative remainder to give Euclidean division for either divisor sign. -/
private def int (op : Arithmetic) := fn (v ("int_" ++ suffix op)) [obj,obj] obj do
  whenE bothSmall do
    let a ← save (signed (p 0))
    let b ← save (signed (p 1))
    match op with
    | .add => returnInt (a + b)
    | .sub => returnInt (a - b)
    | .mul => returnInt (a * b)
    | .div =>
      reject (b.eq 0) (.box 0)
      let q ← save (.bin .sdiv a b)
      let neg := E.bin .slt (.bin .srem a b) 0
      returnInt (.mux neg (.mux (.bin .slt b 0) (q+1) (q-1)) q)
  let big := if op == .div then "ediv" else suffix op
  ret (.call ("lean_int_big_" ++ big) [p 0,p 1])

private def mixed (leftNat : Bool) :=
  fn (v (if leftNat then "nat_int_div" else "int_nat_div")) [obj,obj] obj do
    let n ← save (.call (v "nat_to_int") [p (if leftNat then 0 else 1)])
    let result ← save (.call (v "int_div") (if leftNat then [n,p 1] else [p 0,n]))
    drop n
    ret result

private def compare (kind name : String) := fn (v (kind ++ "_" ++ name)) [obj,obj] .i32 do
  let reverse := name == "gt" || name == "ge"
  let a := p (if reverse then 1 else 0)
  let b := p (if reverse then 0 else 1)
  let eq := name == "eq" || name == "ne"
  let lt := name == "lt" || name == "gt"
  let result := fun (x : E) => ret (.cast .zero .i32 (if name == "ne" then x.negated else x))
  whenE bothSmall do
    if eq then result (a.eq b)
    else if kind == "nat" then result (.bin (if lt then .ult else .ule) a.bits b.bits)
    else result (.bin (if lt then .slt else .sle) (signed a) (signed b))
  let suffix := if eq then "eq" else if lt then "lt" else "le"
  result (.call s!"lean_{kind}_big_{suffix}" [a,b])

private def start := fn (v "initialize") [] .void do
  invoke "lean_initialize_runtime_module" []
  invoke "lean_io_mark_end_initialization" []
  done

private def exitStatus := fn (v "exit_status") [obj] .i32 do
  let a := p 0
  reject (scalar a) ((unbox a &&& 255).low)
  let low ← save (.call "lean_int_big_emod" [a,.box 256])
  let result ← save (unbox low).low
  drop low
  drop a
  ret result

private def extent := fn (v "extent") [obj] .i64 do
  reject (scalar (p 0)) (signed (p 0))
  ret (.call "lean_int64_of_big_int" [p 0])

/-- Consume the magnitude only. A large Int can become a scalar Nat on
conversion, even though the two heap representations agree. -/
private def magnitude := helper "vs_magnitude" [obj,.bit] obj do
  let a := p 0
  whenE (p 1) do
    keep a
    ret a
  whenE ((E.call (v "int_lt") [a,.box 0]).ne (n32 0)) do
    let abs ← save (.call (v "int_neg") [a])
    reject (scalar abs) abs
    ret (.call "lean_big_int_to_nat" [abs])
  reject (scalar a) a
  keep a
  ret (.call "lean_big_int_to_nat" [a])

def functions (storage : Bool) :=
  [retain,release,toInt,neg,magnitude,mixed true,mixed false,start,exitStatus] ++
  [optionNone,optionSome,optionIsSome,optionGet,vecNew,vecPush,vecLen,vecIndex,vecGet] ++
  [resultBox "result_ok" 0,resultBox "result_err" 1,resultIsOk,resultGet "result_get_ok" 0,
   resultGet "result_get_err" 1] ++
  [textNew,textBytes,textScalars,textSame,textCompare "text_eq" true,textCompare "text_ne" false,textBoundary] ++
  faults.map (fun (key, tag, part) => faultBox key tag part) ++ [faultTag] ++
  (faults.filter (·.2.2)).map (fun (key, tag, _) => faultGet key tag) ++
  (if storage then [extent] else []) ++
  [Arithmetic.add,.sub,.mul,.div].flatMap (fun op => [nat op,int op]) ++
  ["nat","int"].flatMap fun kind =>
    [decimal kind,pair kind,projection kind false,projection kind true] ++
    ["eq","ne","lt","le","gt","ge"].map (compare kind)

end Vastitas.Runtime.Exact
