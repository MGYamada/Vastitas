import tests.common.Command

/-! Rendered diagnostics: their codes, their messages and the assertions on
them. -/
namespace Vastitas.Test

private def codeCharacter (c : Char) : Bool := c.isUpper || c.isDigit || c == '_'

/-- The diagnostic codes in rendered compiler or executable output, in order.
A diagnostic line is `<path>:<line>:<column>: CODE: message`, `CODE: message`
or `<prefix>: CODE: message` (for example Lean's `uncaught exception:`).
Each line contributes at most its first code. Notes, which can quote other
codes, usage text and message continuations contribute none. -/
def diagnosticCodes (stderr : String) : Array String :=
  let lines := stderr.textLines.filter fun line => !line.startsWith "note: " && !line.contains ": note: "
  lines.filterMap fun line =>
    (#[0] ++ (line.offsets ": ").map (· + 2)).findSome? fun start =>
      let rest := line.cut start
      let code := (rest.takeWhile codeCharacter).toString
      if code.utf8ByteSize > 2 && code.startsWith "E_" && (rest.cut code.utf8ByteSize).startsWith ": " then
        some code
      else none

/-- The rendered diagnostics without the `<path>:<line>:<column>: ` location of
each line, so that a test can speak about the messages alone. -/
def messageText (rendered : String) : String :=
  let digits := fun (text : String) => (text.takeWhile Char.isDigit).utf8ByteSize
  let message := fun (line : String) => (line.offsets ":").findSome? (fun at' =>
    let rest := line.cut (at' + 1)
    let row := digits rest
    if row == 0 || !(rest.cut row).startsWith ":" then none
    else
      let rest := rest.cut (row + 1)
      let column := digits rest
      if column > 0 && (rest.cut column).startsWith ": " then some (rest.cut (column + 2)) else none) |>.getD line
  (rendered.textLines.map message).joined "\n"

/-- The decimal character codes of `text` joined by `_`: how an internal
declaration symbol of the kernel encodes a package source. -/
def symbolEncoding (text : String) : String :=
  (text.characters.map fun c => toString c.toNat).joined "_"

/-- Diagnostics name declarations as the source does: `text` holds no internal
declaration symbol of the kernel (`ns_f_` and a length) and no run of eight or
more decimal numbers joined by `_`, which is how such a symbol encodes the
source of a package. Every rejection that a test checks with these functions
passes here. -/
def assertSourceNames (text : String) (place : String := by exact here%) : IO Unit := do
  let symbol := ((text.pieces "ns_f_").drop 1).any (·.startsWith Char.isDigit)
  let runs := text.pieces fun (c : Char) => !(c.isDigit || c == '_')
  let encoded := runs.any fun run => ((run.pieces "_").filter (· != "")).size ≥ 8
  if symbol || encoded then
    Harness.fail place s!"a diagnostic names a declaration by an internal symbol or an encoded path:\n{text}"

/-- The first diagnostic code in rendered output must be `code`. -/
def assertFirstCode (stderr code : String) (place : String := by exact here%) : IO Unit := do
  let codes := diagnosticCodes stderr
  unless codes[0]? == some code do
    Harness.fail place s!"expected first diagnostic {code}; found {codes}\nstderr:\n{stderr}"
  assertSourceNames (messageText stderr) place

/-- `output` must be a failure whose first diagnostic code is exactly `code`. A
match of a part would let `E_TYPE` accept `E_RESOURCE_TYPE` and an unrelated
parse error accept any expected rejection. Returns the standard error. -/
def expectCode (output : Output) (code : String) (place : String := by exact here%) : IO String := do
  if output.success then
    Harness.fail place s!"expected {code}, but the command succeeded\nstdout:\n{output.out}\nstderr:\n{output.err}"
  assertFirstCode output.err code place
  return output.err

/-- Like `expectCode`, for `expected` written as `CODE` or `CODE: message
prefix`: the code must match exactly and the whole text must appear. -/
def expectDiagnostic (output : Output) (expected : String) (place : String := by exact here%) :
    IO String := do
  let stderr ← expectCode output ((expected.splitOnce? ":").map (·.1) |>.getD expected) place
  unless stderr.contains expected do Harness.fail place s!"expected {expected.quote}: {stderr}"
  return stderr

end Vastitas.Test
