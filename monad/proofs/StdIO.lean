import monad.proofs.Input

/-! Executable semantics for a single execution of main. Host failures are
inputs to the model. StateM sequences actions, including actions whose
result is an error. Only the explicit Result layer propagates failures. -/

set_option autoImplicit false
namespace Vastitas.MonadIO

inductive Stream where
  | stdout | stderr
  deriving BEq, Repr

structure Failure where
  code : Nat
  /-- Already visible bytes of a partial write. -/
  sent : Nat := 0
  deriving BEq

inductive Event where
  | write (stream : Stream) (bytes : ByteArray)
  | notify (stream : Stream) (code : Nat)
  deriving BEq

structure World where
  input : StdIn := {}
  buffer : String := ""
  pending : Option Nat := none
  /-- One response per nonempty host write. Unspecified writes succeed. -/
  responses : List (Option Failure) := []
  events : Array Event := #[]
  deriving BEq

abbrev StdIO := StateM World

variable {α β γ : Type}

/-- Equality for all input and fault schedules. This also compares internal
buffer states, a sufficient condition for the modeled observations. -/
def Equivalent (m n : StdIO α) : Prop := ∀ w, m.run w = n.run w

theorem left_identity (x : α) (k : α → StdIO β) :
    Equivalent (pure x >>= k) (k x) := fun _ => rfl

theorem right_identity (m : StdIO α) : Equivalent (m >>= pure) m :=
  fun _ => rfl

theorem associativity (m : StdIO α) (k : α → StdIO β) (f : β → StdIO γ) :
    Equivalent ((m >>= k) >>= f) (m >>= fun x => k x >>= f) := fun _ => rfl

theorem bind_error (e : IOError) (k : Result α → StdIO β) :
    Equivalent (pure (.error e) >>= k) (k (.error e)) := left_identity _ _

def fromInput (action : StdIn → α × StdIn) : StdIO α := fun w =>
  let (value, input) := action w.input
  (value, { w with input })

private def write (stream : Stream) (text : String) : StdIO (Option Nat) := do
  if text.isEmpty then return none
  let w ← get
  let failure := w.responses.head?.join
  let bytes := text.toUTF8
  let visible := match failure with
    | none => bytes
    | some f => bytes.extract 0 f.sent
  set { w with
    responses := w.responses.drop 1
    events := w.events.push (.write stream visible) }
  return failure.map (·.code)

private def notify (stream : Stream) (code : Nat) : StdIO (Result α) := do
  modify fun w => { w with events := w.events.push (.notify stream code) }
  return .error (.writeFault code)

/-- The host owns the ordering barrier. Never retry a partial write or
charge its failure to the caller's stderr capability. -/
private def drain : StdIO Unit := do
  let w ← get
  if w.pending.isSome || w.buffer.isEmpty then return
  let pending ← write .stdout w.buffer
  modify fun s => { s with buffer := "", pending }

private def checkPending : StdIO (Result Unit) := do
  if let some code := (← get).pending then
    modify fun w => { w with pending := none }
    return ← notify .stdout code
  return .ok ()

def flush : StdIO (Result Unit) := do
  drain
  checkPending

def println (text : String) : StdIO (Result Unit) := do
  if let .error e ← checkPending then return .error e
  modify fun w => { w with buffer := (w.buffer ++ text).push '\n' }
  return .ok ()

/-- Minimum width includes the sign. The format parser checks the width
before execution. Both bases use the magnitude of an unbounded integer. -/
def formatInteger (n : Int) (binary : Bool) (width : Nat) : String :=
  let digits := Nat.toDigits (if binary then 2 else 10) n.natAbs
  let sign := if n < 0 then "-" else ""
  sign ++ String.ofList (List.replicate (width - sign.length - digits.length) '0' ++ digits)

def showValue [ToString α] (value : α) (label : String) : StdIO (Result α) := do
  drain
  if let some code ← write .stderr (label ++ " = " ++ toString value ++ "\n") then
    return ← notify .stderr code
  return .ok value

theorem pending_before_print (w : World) (code : Nat) (h : w.pending = some code)
    (text : String) : (println text).run w =
      (.error (.writeFault code), { w with
        pending := none
        events := w.events.push (.notify .stdout code) }) := by
  cases w with
  | mk input buffer pending responses events =>
    change pending = some code at h
    subst pending
    rfl

def exitStatus (code : Int) (failed : Bool) : Nat :=
  let status := (code % 256).toNat
  if failed && status == 0 then 1 else status

theorem preserve_nonzero (code : Int) (h : (code % 256).toNat ≠ 0) (failed : Bool) :
    exitStatus code failed = (code % 256).toNat := by simp [exitStatus, h]

/-- Only the host adds a final flush. No intermediate bind does so. -/
def execute (main : StdIO Int) (initial : World) : Nat × World :=
  let (code, w) := main.run initial
  let (result, final) := flush.run w
  (exitStatus code result.toOption.isNone, final)

end Vastitas.MonadIO
