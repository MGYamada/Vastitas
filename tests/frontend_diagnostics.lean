import tests.common

/-! Replay source → frontend diagnostic cases from
`fixtures/frontend-diagnostics.json` through the CLI. The backend is absent,
so each expectation concerns the frontend alone. The cases are plain data
that a Lean-native frontend (#152) can replay unchanged. -/
namespace Vastitas.Test.FrontendDiagnostics

open Lean (Json toJson)
open System (FilePath)

def check (input : String) (source : String) : IO String := do
  let s ← Scratch.empty "frontend diagnostics"
  let mut command ← cli
  command := command.arg "check" |>.env "VASTITAS_KERNEL" (s.path / "absent backend")
  match input with
  | "flat" => command := command.arg (← s.write "case.vast" source)
  | "package" =>
    discard <| s.write "Vastitas.toml" "[package]\nedition = \"2026\"\nname = 'case'\nversion = '0.1.0'\nroot = 'case.vast'\n"
    discard <| s.write "case.vast" source
    command := command.arg "--manifest-path" |>.arg (s.path / "Vastitas.toml")
  | _ => throw <| IO.userError s!"unknown input kind {input}"
  let output ← command.output
  expect! !output.success, "the absent backend was not reported"
  utf8 output.stderr

-- Diagnostics must not carry terminal controls, bidirectional controls or other
-- invisible format characters from the source.
def printable (diagnostics : String) : Bool :=
  let formats := #[(0x00AD, 0x00AD), (0x061C, 0x061C), (0x200B, 0x200F), (0x202A, 0x202E),
    (0x2060, 0x206F), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xE0000, 0xE0FFF)]
  diagnostics.toList.all fun ch =>
    ch == '\n' || !(ch.isControl || formats.any fun (first, last) => first ≤ ch.toNat && ch.toNat ≤ last)

@[test] def source_cases_produce_the_recorded_frontend_diagnostics : IO Unit := do
  let text ← read ((← root) / "tests/fixtures/frontend-diagnostics.json")
  let fixture ← parseJson text
  let cases ← fixture["cases"].items
  expect! !cases.isEmpty
  let mut failures := #[]
  for (index, case) in cases.enumerated do
    let source ← case["source"].text
    let diagnostics ← check (← case["input"].text) source
    let first := diagnostics.textLines[0]?.getD ""
    let unexpected ← match case["code"].text? with
      | none => pure <| if first.contains "E_BACKEND" then none else some "frontend rejected it"
      | some code =>
        let location := s!"case.vast:{case["line"].compress}:{case["column"].compress}: {code}: "
        let message ← case["message"].text
        pure <| if first.contains location && first.contains message then none
          else some "unexpected first diagnostic"
    let problem := unexpected
      <|> (if printable diagnostics then none else some "diagnostics contain control or format characters")
      <|> (if source.isAscii && first.contains "use ASCII" then
        some "an ASCII source gets the advice to use ASCII" else none)
    if let some reason := problem then
      failures :=
          failures.push
              s!"case {index} (#{case["issue"].compress}): {reason}\nsource: {source.quote}\nexpected: {case["code"].compress} {case["line"].compress}:{case["column"].compress} {case["message"].compress}\nactual: {diagnostics.quote}"
  expect! failures.isEmpty, failures.joined "\n\n"

end Vastitas.Test.FrontendDiagnostics
