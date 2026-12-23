import cli.Files
import cli.Verification.Texts

/-! What the proofs of the public source program read and write: the traces of
the capture worker, whose proposals the kernel checks, and the chain of
modules. -/
namespace Vastitas.Host.Verification

/-- The trace of one file, with a proposal on each line. A trace is read a line
at a time. -/
structure Trace where
  /-- The name in rejections. -/
  what : String
  /-- The next line without its line feed, none at the end. -/
  line : IO (Option String)
  close : IO Unit := pure ()

/-- A trace whose bytes arrive in blocks, an empty one at the end. Every line
ends with a line feed and has no carriage return. -/
def Trace.of (what : String) (block : IO ByteArray) (close : IO Unit := pure ()) : IO Trace := do
  let rest ← IO.mkRef (ByteArray.empty, 0)
  let line := do
    let (data,start) ← rest.swap (.empty, 0)
    let mut data := data
    let mut start := start
    let mut stop := Json.lineFeed data start
    while stop ≥ data.size do
      let next ← context block fun _ => s!"cannot read a {what}"
      if next.isEmpty then
        if start < data.size then fail s!"{what} line without a final newline"
        return none
      if start > 0 then
        data := data.extract start data.size
        start := 0
      let scanned := data.size
      data := next.copySlice 0 data scanned next.size false
      stop := Json.lineFeed data scanned
    let text := data.extract start stop
    rest.set (data, stop + 1)
    if text.data.contains 13 then fail s!"carriage return in a {what}"
    let some text := String.fromUTF8? text | fail s!"{what} is not UTF-8"
    return some text
  return { what, line, close }

/-- The trace in a file. The caller closes it. -/
def Trace.ofFile (what : String) (path : Path) : IO Trace := do
  let fd ← context (Files.openInput path) fun _ => s!"cannot read a {what}"
  Trace.of what (Files.readUpTo fd 65536) (Process.close fd)

def Trace.row (t : Trace) : IO (Option Json) := do
  let some line ← t.line | return none
  some <$> IO.ofExcept (Json.parse line)

/-- An integer of a trace from `lo` to `hi`. -/
def position (j : Json) (lo hi : Nat) : Option Nat := j.nat?.filter fun n => lo ≤ n && n ≤ hi

/-- Where the generator of the public source program gets its traces and puts
its modules. -/
structure Context where
  /-- The module of the proof of the stage model. -/
  model : String
  /-- Open the trace of this name, which rejections call by the second one. -/
  trace : String → String → IO Trace
  write : Module → IO Unit

/-- The state is the module that the next one imports. A module is handed on
as soon as it is complete. -/
abbrev Emit := ReaderT Context (StateT String IO)

instance : MonadLift Gen Emit := ⟨fun x => (IO.ofExcept x : IO _)⟩

/-- Hand on a module. Its text imports the module before it. -/
def emit (name : String) (text : String → String) : Emit Unit := do
  (← read).write (name, text (← get))
  set name

def withTrace (name what : String) (use : Trace → Emit α) : Emit α := do
  let trace ← (← read).trace name what
  try use trace finally trace.close

end Vastitas.Host.Verification
