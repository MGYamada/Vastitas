/-! Runtime operations as LLVM IR that Lean writes from its own instructions.

A function is a tree of instructions. Its pointer parameters state whether the
function may read or write behind them. `check` follows every address to the
parameter that it came from, and compares each access and each external call
with these rights. `main` prints only checked functions. -/
namespace Direct

inductive Ty
  | flag | word32 | word | real | address
  deriving BEq, Repr

def Ty.llvm : Ty → String
  | .flag => "i1" | .word32 => "i32" | .word => "i64" | .real => "double" | .address => "ptr"

/-- What a function may do behind a pointer. An object is opaque: only the
runtime reads it. -/
inductive Right
  | read | write | object
  deriving BEq, Repr

structure Parameter where
  type : Ty
  right : Option Right := none

inductive Operand
  | parameter (index : Nat)
  | result (id : Nat)
  | word (value : Nat)
  | word32 (value : Nat)
  | real (value : Nat)

inductive Expr
  | add (a b : Operand) | sub (a b : Operand) | mul (a b : Operand) | div (a b : Operand)
  | and (a b : Operand) | or (a b : Operand) | shiftLeft (a b : Operand) | shiftRight (a b : Operand)
  | equal (a b : Operand) | less (a b : Operand)
  | narrow (a : Operand)
  /-- The address of an element of eight bytes. -/
  | element (base index : Operand)
  | load (source : Operand)
  /-- The bits of an object reference, and back. -/
  | bits (object : Operand) | object (bits : Operand)
  | call (callee : String) (arguments : List Operand)

inductive Stmt
  | bind (id : Nat) (value : Expr)
  | store (target value : Operand)
  /-- Copy bytes between regions that do not overlap. -/
  | move (target source bytes : Operand)
  | invoke (callee : String) (arguments : List Operand)
  /-- Run `body` for each `index` from 0 to `count`, without `count`. -/
  | loop (index : Nat) (count : Operand) (body : List Stmt)
  | either (condition : Operand) (yes no : List Stmt)
  | ret (value : Option Operand)

structure Function where
  name : String
  parameters : List Parameter
  result : Option Ty
  body : List Stmt

structure External where
  name : String
  parameters : List Parameter
  result : Option Ty

/-- The external functions with the C types of their declarations. -/
def externals : List External :=
  let word32 := ⟨.word32,none⟩
  let object := ⟨.address,some .object⟩
  [ ⟨"cblas_dgemm", [word32, word32, word32, word32, word32, word32, ⟨.real,none⟩, ⟨.address,some .read⟩, word32,
      ⟨.address,some .read⟩, word32, ⟨.real,none⟩, ⟨.address,some .write⟩, word32], none⟩,
    ⟨"lean_nat_big_add", [object, object], some .address⟩,
    ⟨"lean_big_usize_to_nat", [⟨.word,none⟩], some .address⟩ ]

/-! The check -/

/-- A value in scope, with the parameter that an address came from. -/
structure Known where
  type : Ty
  origin : Option (Nat × Right) := none

abbrev Scope := List (Nat × Known)

structure Accesses where
  loads : Nat := 0
  stores : Nat := 0
  moves : Nat := 0
  calls : List String := []
  /-- The values with a definition, in any scope. LLVM IR names each one once in a function. -/
  defined : List Nat := []

abbrev Check := StateT Accesses (Except String)

def known (f : Function) (scope : Scope) : Operand → Except String Known
  | .parameter i => match f.parameters[i]? with
    | some p => .ok ⟨p.type, p.right.map (i,·)⟩
    | none => .error s!"no parameter {i}"
  | .result id => match scope.lookup id with
    | some v => .ok v
    | none => .error s!"value {id} is not in scope"
  | .word v => if v < 2 ^ 64 then .ok ⟨.word,none⟩ else .error "a word has 64 bits"
  | .word32 v => if v < 2 ^ 32 then .ok ⟨.word32,none⟩ else .error "a short word has 32 bits"
  | .real _ => .ok ⟨.real,none⟩

def expect (f : Function) (scope : Scope) (type : Ty) (a : Operand) : Except String Known := do
  let v ← known f scope a
  if v.type == type then return v else throw s!"expected {repr type}, found {repr v.type}"

def permit (f : Function) (scope : Scope) (right : Right) (a : Operand) : Except String Unit := do
  match (← expect f scope .address a).origin with
  | some (i,have_) => unless have_ == right do throw s!"parameter {i} does not permit {repr right}"
  | none => throw "an address without a parameter"

def checkCall (f : Function) (scope : Scope) (callee : String) (arguments : List Operand) :
    Check (Option Ty) := do
  let some e := externals.find? (·.name == callee) | throw s!"unknown function {callee}"
  unless e.parameters.length == arguments.length do throw s!"wrong number of arguments of {callee}"
  for (p,a) in e.parameters.zip arguments do
    match p.right with
    | some right => permit f scope right a
    | none => discard <| expect f scope p.type a
  modify fun s => { s with calls := s.calls ++ [callee] }
  return e.result

def checkExpr (f : Function) (scope : Scope) : Expr → Check Known
  | .add a b | .sub a b | .mul a b | .div a b | .and a b | .or a b | .shiftLeft a b | .shiftRight a b => do
    discard <| expect f scope .word a
    discard <| expect f scope .word b
    return ⟨.word,none⟩
  | .equal a b | .less a b => do
    discard <| expect f scope .word a
    discard <| expect f scope .word b
    return ⟨.flag,none⟩
  | .narrow a => do
    discard <| expect f scope .word a
    return ⟨.word32,none⟩
  | .element base index => do
    let v ← expect f scope .address base
    if v.origin.any (·.2 == .object) then throw "an object has no elements"
    discard <| expect f scope .word index
    return v
  | .load source => do
    permit f scope .read source
    modify fun s => { s with loads := s.loads + 1 }
    return ⟨.real,none⟩
  | .bits a => do
    permit f scope .object a
    return ⟨.word,none⟩
  | .object a => do
    discard <| expect f scope .word a
    return ⟨.address,none⟩
  | .call callee arguments => do
    match ← checkCall f scope callee arguments with
    | some type => return ⟨type,none⟩
    | none => throw s!"{callee} has no result"

def define (id : Nat) : Check Unit := do
  if (← get).defined.contains id then throw s!"value {id} has two definitions"
  modify fun s => { s with defined := id :: s.defined }

mutual
/-- Whether the statements end the function on every path. -/
def checkBody (f : Function) (scope : Scope) : List Stmt → Check Bool
  | [] => return false
  | s :: rest => do
    let (scope,ends) ← checkStmt f scope s
    if ends then
      unless rest.isEmpty do throw "a statement after the end of the function"
      return true
    checkBody f scope rest

def checkStmt (f : Function) (scope : Scope) : Stmt → Check (Scope × Bool)
  | .bind id value => do
    define id
    return ((id, ← checkExpr f scope value) :: scope, false)
  | .store target value => do
    permit f scope .write target
    discard <| expect f scope .real value
    modify fun s => { s with stores := s.stores + 1 }
    return (scope,false)
  | .move target source bytes => do
    permit f scope .write target
    permit f scope .read source
    discard <| expect f scope .word bytes
    modify fun s => { s with moves := s.moves + 1 }
    return (scope,false)
  | .invoke callee arguments => do
    if (← checkCall f scope callee arguments).isSome then throw s!"the result of {callee} is lost"
    return (scope,false)
  | .loop index count body => do
    discard <| expect f scope .word count
    define index
    if ← checkBody f ((index,⟨.word,none⟩) :: scope) body then throw "a loop body ends the function"
    return (scope,false)
  | .either condition yes no => do
    discard <| expect f scope .flag condition
    let yes ← checkBody f scope yes
    let no ← checkBody f scope no
    return (scope, yes && no)
  | .ret value => do
    match value, f.result with
    | none, none => pure ()
    | some v, some type => discard <| expect f scope type v
    | _, _ => throw "the result has another type"
    return (scope,true)
end

def check (f : Function) : Except String Accesses := do
  let rights := f.parameters.all fun p => (p.type == .address) == p.right.isSome
  unless rights do throw "a pointer parameter without a right"
  match ← (checkBody f [] f.body).run {} with
  | (true,accesses) => return accesses
  | (false,_) => throw "the function has no end"

/-! The text of LLVM IR -/

structure Printer where
  text : String := ""
  label : String := "entry"
  next : Nat := 0

abbrev Print := StateM Printer

def Operand.llvm : Operand → String
  | .parameter i => s!"%p{i}"
  | .result id => s!"%v{id}"
  | .word v | .word32 v => toString v
  | .real v => s!"{v}.0"

def line (text : String) : Print Unit := modify fun p => { p with text := p.text ++ "  " ++ text ++ "\n" }

def block (label : String) : Print Unit :=
  modify fun p => { p with text := p.text ++ label ++ ":\n", label }

def fresh : Print Nat := modifyGet fun p => (p.next, { p with next := p.next + 1 })

def callText (callee : String) (arguments : List Operand) : String :=
  match externals.find? (·.name == callee) with
  | none => ""
  | some e =>
    let result := (e.result.map Ty.llvm).getD "void"
    let arguments := (e.parameters.zip arguments).map fun (p,a) => s!"{p.type.llvm} {a.llvm}"
    s!"call {result} @{callee}({", ".intercalate arguments})"

def Expr.llvm : Expr → String
  | .add a b => s!"add i64 {a.llvm}, {b.llvm}" | .sub a b => s!"sub i64 {a.llvm}, {b.llvm}"
  | .mul a b => s!"mul i64 {a.llvm}, {b.llvm}" | .div a b => s!"udiv i64 {a.llvm}, {b.llvm}"
  | .and a b => s!"and i64 {a.llvm}, {b.llvm}" | .or a b => s!"or i64 {a.llvm}, {b.llvm}"
  | .shiftLeft a b => s!"shl i64 {a.llvm}, {b.llvm}" | .shiftRight a b => s!"lshr i64 {a.llvm}, {b.llvm}"
  | .equal a b => s!"icmp eq i64 {a.llvm}, {b.llvm}" | .less a b => s!"icmp ult i64 {a.llvm}, {b.llvm}"
  | .narrow a => s!"trunc i64 {a.llvm} to i32"
  | .element base index => s!"getelementptr inbounds double, ptr {base.llvm}, i64 {index.llvm}"
  | .load source => s!"load double, ptr {source.llvm}, align 8"
  | .bits a => s!"ptrtoint ptr {a.llvm} to i64"
  | .object a => s!"inttoptr i64 {a.llvm} to ptr"
  | .call callee arguments => callText callee arguments

mutual
def printBody (f : Function) : List Stmt → Print Unit
  | [] => pure ()
  | s :: rest => do printStmt f s; printBody f rest

def printStmt (f : Function) : Stmt → Print Unit
  | .bind id value => line s!"%v{id} = {value.llvm}"
  | .store target value => line s!"store double {value.llvm}, ptr {target.llvm}, align 8"
  | .move target source bytes =>
    line s!"call void @llvm.memcpy.p0.p0.i64(ptr align 8 {target.llvm}, ptr align 8 {source.llvm}, i64 {bytes.llvm}, i1 false)"
  | .invoke callee arguments => line (callText callee arguments)
  | .loop index count body => do
    let n ← fresh
    let before := (← get).label
    line s!"%empty{n} = icmp eq i64 {count.llvm}, 0"
    line s!"br i1 %empty{n}, label %done{n}, label %head{n}"
    block s!"head{n}"
    line s!"%v{index} = phi i64 [ 0, %{before} ], [ %next{n}, %latch{n} ]"
    printBody f body
    line s!"br label %latch{n}"
    block s!"latch{n}"
    line s!"%next{n} = add nuw i64 %v{index}, 1"
    line s!"%last{n} = icmp eq i64 %next{n}, {count.llvm}"
    line s!"br i1 %last{n}, label %done{n}, label %head{n}"
    block s!"done{n}"
  | .either condition yes no => do
    let n ← fresh
    line s!"br i1 {condition.llvm}, label %yes{n}, label %no{n}"
    block s!"yes{n}"
    printBody f yes
    unless ends yes do line s!"br label %join{n}"
    block s!"no{n}"
    printBody f no
    unless ends no do line s!"br label %join{n}"
    unless ends yes && ends no do block s!"join{n}"
  | .ret none => line "ret void"
  | .ret (some v) => line s!"ret {(f.result.map Ty.llvm).getD "void"} {v.llvm}"

/-- For a checked body: whether its last statement leaves the function. -/
def ends : List Stmt → Bool
  | [] => false
  | [.ret _] => true
  | [.either _ yes no] => ends yes && ends no
  | _ :: rest => ends rest
end

def Parameter.llvm (p : Parameter) : String := match p.right with
  | some .read => "ptr noalias readonly align 8"
  | some .write => "ptr noalias align 8"
  | _ => p.type.llvm

def Function.llvm (f : Function) : String :=
  let parameters := f.parameters.mapIdx fun i p => s!"{p.llvm} %p{i}"
  let body := ((block "entry" *> printBody f f.body).run {}).2.text
  s!"define {(f.result.map Ty.llvm).getD "void"} @{f.name}({", ".intercalate parameters}) nounwind \{\n{body}}\n"

def External.llvm (e : External) : String :=
  s!"declare {(e.result.map Ty.llvm).getD "void"} @{e.name}({", ".intercalate (e.parameters.map (·.type.llvm))})\n"

/-! The operations -/

private def p := Operand.parameter
private def v := Operand.result
private def n := Operand.word

private def source : Parameter := ⟨.address,some .read⟩
private def target : Parameter := ⟨.address,some .write⟩
private def word : Parameter := ⟨.word,none⟩

/-- Copy the columns of a view, or one block when neither view has a gap.
Parameters: source, target, rows, columns, source leading, target leading. -/
def copy : Function :=
  { name := "direct_copy", parameters := [source, target, word, word, word, word], result := none
    body := [
      .bind 0 (.mul (p 2) (n 8)),
      .bind 1 (.equal (p 4) (p 2)),
      .bind 2 (.equal (p 5) (p 2)),
      .either (v 1)
        [.either (v 2) [.bind 3 (.mul (v 0) (p 3)), .move (p 1) (p 0) (v 3), .ret none] []] [],
      .loop 4 (p 3) [
        .bind 5 (.mul (v 4) (p 4)), .bind 6 (.element (p 0) (v 5)),
        .bind 7 (.mul (v 4) (p 5)), .bind 8 (.element (p 1) (v 7)),
        .move (v 8) (v 6) (v 0)],
      .ret none] }

/-- The loops of a transposed copy, whose element (i,j) is the source's (j,i). -/
def transposeLoops (first : Nat) (source target rows columns sourceLeading targetLeading : Operand) : Stmt :=
  let r i := v (first + i)
  .loop first columns [
    .bind (first + 1) (.mul (r 0) targetLeading), .bind (first + 2) (.element target (r 1)),
    .bind (first + 3) (.element source (r 0)),
    .loop (first + 4) rows [
      .bind (first + 5) (.mul (r 4) sourceLeading), .bind (first + 6) (.element (r 3) (r 5)),
      .bind (first + 7) (.load (r 6)),
      .bind (first + 8) (.element (r 2) (r 4)), .store (r 8) (r 7)]]

def transpose : Function :=
  { name := "direct_transpose", parameters := [source, target, word, word, word, word], result := none
    body := [transposeLoops 0 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5), .ret none] }

/-- Pack the transposed left operand in the scratch region and call OpenBLAS.
Parameters: left, right, scratch, output, order. The scratch region is written
here and read by OpenBLAS, so the packing has a function of its own. -/
def multiply : Function :=
  { name := "direct_multiply", parameters := [source, source, target, word], result := none
    body := [
      .bind 0 (.narrow (p 3)),
      .invoke "cblas_dgemm" [.word32 102, .word32 111, .word32 111, v 0, v 0, v 0, .real 1, p 0, v 0, p 1, v 0,
        .real 0, p 2, v 0],
      .ret none] }

/-- The status of `vstorage_prepare_dense` for elements of eight bytes.
Parameters: capacity, offset, rows, columns, leading. -/
def view : Function :=
  let narrow := n 0x7fffffff
  let limit := n 0x7fffffffffffffff
  let refuse (condition status : Nat) : Stmt := .either (v condition) [.ret (some (.word32 status))] []
  { name := "direct_view", parameters := [word, word, word, word, word], result := some .word32
    body := [
      .bind 0 (.less narrow (p 2)), refuse 0 4, .bind 1 (.less narrow (p 3)), refuse 1 4,
      .bind 2 (.less narrow (p 4)), refuse 2 4, .bind 3 (.equal (p 4) (n 0)), refuse 3 4,
      .bind 4 (.less (p 4) (p 2)), refuse 4 4, .bind 5 (.less (p 0) (p 1)), refuse 5 4,
      .bind 6 (.equal (p 3) (n 0)), refuse 6 0,
      .bind 7 (.div (.word (0x7fffffffffffffff / 8)) (p 3)), .bind 8 (.less (v 7) (p 2)), refuse 8 5,
      .bind 9 (.equal (p 2) (n 0)), refuse 9 0,
      .bind 10 (.and (p 1) (n 7)), .bind 11 (.less (n 0) (v 10)), refuse 11 4,
      .bind 12 (.sub (p 3) (n 1)), .bind 13 (.mul (p 4) (n 8)),
      .bind 14 (.div limit (v 13)), .bind 15 (.less (v 14) (v 12)), refuse 15 5,
      .bind 16 (.mul (p 2) (n 8)), .bind 17 (.mul (v 12) (v 13)),
      .bind 18 (.sub limit (v 16)), .bind 19 (.less (v 18) (p 1)), refuse 19 5,
      .bind 20 (.sub (v 18) (p 1)), .bind 21 (.less (v 20) (v 17)), refuse 21 5,
      .bind 22 (.add (p 1) (v 16)), .bind 23 (.add (v 22) (v 17)), .bind 24 (.less (p 0) (v 23)), refuse 24 4,
      .ret (some (.word32 0))] }

/-- The sum of two natural numbers. Both references are borrowed. An odd
reference holds a number below 2^63 in its upper bits. -/
def addition (together : Bool) : Function :=
  let object : Parameter := ⟨.address,some .object⟩
  let big (id : Nat) := [.bind id (.call "lean_nat_big_add" [p 0, p 1]), .ret (some (v id))]
  -- Keep the original two branches as a separately measured control.
  let test : List Stmt := if together then [
      .bind 0 (.bits (p 0)), .bind 3 (.bits (p 1)), .bind 1 (.and (v 0) (v 3)),
      .bind 2 (.and (v 1) (n 1)), .bind 4 (.equal (v 2) (n 0)),
      .either (v 4) (big 14) []]
    else [
      .bind 0 (.bits (p 0)), .bind 1 (.and (v 0) (n 1)), .bind 2 (.equal (v 1) (n 0)),
      .either (v 2) (big 14) [],
      .bind 3 (.bits (p 1)), .bind 4 (.and (v 3) (n 1)), .bind 5 (.equal (v 4) (n 0)),
      .either (v 5) (big 15) []]
  { name := if together then "direct_nat_add" else "separate_nat_add"
    parameters := [object, object], result := some .address
    body := test ++ [
      .bind 6 (.shiftRight (v 0) (n 1)), .bind 7 (.shiftRight (v 3) (n 1)), .bind 8 (.add (v 6) (v 7)),
      .bind 9 (.less (n 0x7fffffffffffffff) (v 8)),
      .either (v 9) [.bind 10 (.call "lean_big_usize_to_nat" [v 8]), .ret (some (v 10))] [],
      .bind 11 (.shiftLeft (v 8) (n 1)), .bind 12 (.or (v 11) (n 1)), .bind 13 (.object (v 12)),
      .ret (some (v 13))] }

def natAdd := addition true
def functions : List Function := [copy, transpose, multiply, view, natAdd, addition false]

/-! A change of an address, a right, a type or a call is refused. -/

private def refused (f : Function) : Bool := !(check f).isOk
private def withBody (f : Function) (body : List Stmt) : Function := { f with body }

#guard functions.all (!refused ·)
#guard refused { copy with parameters := [source, source, word, word, word, word] }
#guard refused { transpose with parameters := [target, target, word, word, word, word] }
#guard refused { multiply with parameters := [source, source, source, word] }
#guard refused (withBody transpose [transposeLoops 0 (p 1) (p 0) (p 2) (p 3) (p 4) (p 5), .ret none])
#guard refused (withBody copy [.move (p 1) (p 0) (p 1), .ret none])
#guard refused (withBody copy [.bind 0 (.object (p 2)), .bind 1 (.load (v 0)), .ret none])
#guard refused (withBody copy [.loop 0 (p 2) [.bind 1 (.element (p 0) (v 0))], .bind 2 (.load (v 1)), .ret none])
#guard refused (withBody copy [.bind 0 (.add (p 2) (p 3)), .bind 0 (.add (p 2) (p 3)), .ret none])
#guard refused (withBody copy [.bind 0 (.equal (p 2) (p 3)),
  .either (v 0) [.bind 1 (.add (p 2) (p 3)), .ret none] [.bind 1 (.add (p 2) (p 3)), .ret none]])
#guard refused (withBody copy [.move (p 1) (p 0) (p 2)])
#guard refused (withBody copy [.ret none, .ret none])
#guard refused (withBody copy [.ret (some (p 2))])
#guard refused (withBody copy [.invoke "malloc" [p 2], .ret none])
#guard refused (withBody multiply [.invoke "cblas_dgemm" [p 0, p 1, p 2], .ret none])
#guard refused (withBody multiply [
  .invoke "cblas_dgemm" [.word32 102, .word32 111, .word32 111, p 3, p 3, p 3, .real 1, p 0, p 3, p 1, p 3,
    .real 0, p 2, p 3], .ret none])
#guard refused (withBody natAdd [.bind 0 (.load (p 0)), .ret (some (p 0))])

/-- Print the module, or with `accesses` one line for each function. -/
def _root_.main (arguments : List String) : IO Unit := do
  for f in functions do
    let accesses ← IO.ofExcept ((check f).mapError fun e => s!"{f.name}: {e}")
    if arguments == ["accesses"] then
      IO.println s!"{f.name} {accesses.loads} {accesses.stores} {accesses.moves} {",".intercalate accesses.calls}"
    else IO.print f.llvm
  unless arguments == ["accesses"] do
    for e in externals do IO.print e.llvm
    IO.println "declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)"

end Direct
