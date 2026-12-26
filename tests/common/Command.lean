import cli.Process
import tests.common.Document
import tests.common.Scratch

/-! The programs that a test runs. They start through the process module of the
compiler, which `tests/process.lean` tests. It gives a child no descriptor of
another child, and it tells a signal from an exit status. -/
namespace Vastitas.Test

open System (FilePath)

structure Output where
  /-- The wait status. -/
  status : UInt32
  stdout : ByteArray
  stderr : ByteArray

namespace Output

/-- The exit status, unless a signal ended the program. -/
def code (o : Output) : Option Nat :=
  if o.status &&& 127 == 0 then some (o.status >>> 8 &&& 255).toNat else none
def success (o : Output) : Bool := o.status == 0
def out (o : Output) : String := Host.lossy o.stdout
def err (o : Output) : String := Host.lossy o.stderr

instance : Repr Output := ⟨fun o _ =>
  s!"{Host.Process.status o.status}\nstdout:\n{o.out}\nstderr:\n{o.err}"⟩

end Output

structure Command where
  program : String
  /-- An argument need not be UTF-8. -/
  arguments : Array ByteArray := #[]
  /-- `NAME=VALUE`, or `NAME` for a variable that the program does not get. -/
  updates : Array String := #[]
  directory : Option FilePath := none
  input : ByteArray := .empty

namespace Command

def new [ToString α] (program : α) : Command := { program := toString program }
def arg [ToString α] (c : Command) (argument : α) : Command :=
  { c with arguments := c.arguments.push (toString argument).toUTF8 }
def raw (c : Command) (argument : ByteArray) : Command := { c with arguments := c.arguments.push argument }
def args (c : Command) (arguments : Array String) : Command :=
  { c with arguments := c.arguments ++ arguments.map String.toUTF8 }
def env [ToString α] (c : Command) (name : String) (value : α) : Command :=
  { c with updates := c.updates.push s!"{name}={value}" }
def without (c : Command) (name : String) : Command := { c with updates := c.updates.push name }
/-- Run the program in a directory. -/
def within (c : Command) (directory : FilePath) : Command := { c with directory }
def stdin (c : Command) (input : ByteArray) : Command := { c with input }

/-- The command, after a Python script in the same process has changed what the
program inherits. -/
def prepared (c : Command) (script : String) : Command :=
  let start := "signal.signal(signal.SIGPIPE, signal.SIG_DFL)\nos.execvp(sys.argv[1], sys.argv[1:])"
  { c with
    program := "python3"
    arguments := #["-c", s!"import os, signal, sys\n{script}\n{start}", c.program].map String.toUTF8 ++ c.arguments }

/-- The command without the environment of the test, for the variables that it
sets itself. -/
def isolated (c : Command) : Command :=
  { c with
    program := "/usr/bin/env"
    arguments := (#["-i"] ++ c.updates.filter (·.contains '=') ++ #[c.program]).map String.toUTF8 ++ c.arguments
    updates := #[] }

/-- Run the program, for `seconds` at most. -/
def output (c : Command) (seconds : Option Nat := none) (place : String := by exact here%) :
    IO Output := do
  let words := #[c.program.toUTF8] ++ c.arguments
  let limit := Host.Process.kernelLimit
  match ← (Host.Process.capture words (.complete limit) (c.updates.map String.toUTF8)
      ((c.directory.map (·.toString.toUTF8)).getD .empty) c.input (seconds.map (1000 * ·))).toBaseIO with
  | .ok o => return ⟨o.status, o.stdout, o.stderr⟩
  | .error .timeout => throw <| IO.userError s!"{place}: {c.program} still runs after {seconds.getD 0} s"
  | .error e => throw <| IO.userError s!"{place}: {c.program} {c.arguments.map Host.lossy}: {repr e}"

end Command

/-- `PATH` with a directory before the others. -/
def searchPath (first : FilePath) : IO String :=
  return System.SearchPath.toString ([first] ++ System.SearchPath.parse ((← IO.getEnv "PATH").getD ""))

/-- The program must have succeeded. -/
def success (output : Output) (place : String := by exact here%) : IO Unit :=
  unless output.success do
    Harness.fail place s!"stdout:\n{output.out}\nstderr:\n{output.err}"

/-- The SHA-256 digest that Python computes, independently of `cli/Sha256.lean`. -/
def sha256 (data : ByteArray) : IO String := do
  let code := "import hashlib, sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())"
  let output ← (((Command.new "python3").args #["-c", code]).stdin data).output
  success output
  return output.out.trimmed

/-- What a built program did (#836): its exit status, which is the `Int` result
of `main` modulo 256, and both output streams. -/
structure Run where
  status : Nat
  stdout : String := ""
  stderr : String := ""
  deriving BEq, Repr

/-- A program that exits with `status` and writes nothing. -/
def exits (status : Nat) : Run := { status }

/-- A program that stops before a storage operation, at a test of a size that
only the run knows. `code` is `E_RUNTIME_EXTENT` or `E_RUNTIME_GUARD`. -/
def stops (code : String) : Run :=
  let reason := match code with
    | "E_RUNTIME_EXTENT" => "extent is negative or exceeds the signed native size range"
    | "E_RUNTIME_GUARD" => "extent, layout or shape preflight failed"
    | _ => "no refusal of a running program has this code"
  { status := 1, stderr := s!"{code}: {reason}\n" }

/-- A program that exits with 0 and writes `lines` on standard error, each with
a line feed: the `label = value` lines of its `show!` (#840). -/
def shows (lines : Array String) : Run :=
  { status := 0, stderr := String.join (lines.toList.map (· ++ "\n")) }

/-- What the program of `output` did. It must have exited, not stopped at a
signal. -/
def ran (output : Output) (place : String := by exact here%) : IO Run := do
  let status ← output.code.mustOr s!"{place}: {Host.Process.status output.status}\nstderr:\n{output.err}"
  return { status, stdout := ← utf8 output.stdout place, stderr := output.err }

end Vastitas.Test
