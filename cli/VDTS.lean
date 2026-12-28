import cli.Checker
import cli.Sha256
import cli.VDTSTemplate

/-! VDTS proof experiment. Reparse the projection with the ordinary
frontend. The Lean checker rechecks its wire request and matches the returned
executable Core against the theorem's exact syntactic premise. -/
namespace Vastitas.VDTS
open Frontend Frontend.Parser

private structure Goal where
  pre : String
  post : String
  sign : String
  n : Nat
  start : Nat
  body : Span

private def number (e : Expr) : Parser Nat := do
  if let .integer digits := e.kind then
    if digits.length ≤ 32 then
      if let some n := digits.toNat? then return n
  throw ⟨"E_TYPE", "expected a decimal Int literal (up to 32 digits)", e.span⟩

private def operand (x : String) (post : Bool) (e : Expr) : Parser String := do
  if let .variable v := e.kind then
    if v == x then return "x"
    if post && v == "result" then return "result"
    throw ⟨"E_NAME", "only the parameter and (in ensures) result are in scope", e.span⟩
  return s!"({← number e} : Int)"

private partial def predicate (x : String) (post : Bool) (e : Expr) : Parser String := do
  match e.kind with
  | .boolean b => return if b then "True" else "False"
  | .binary "&&" a b => return s!"({← predicate x post a} ∧ {← predicate x post b})"
  | .binary op a b =>
    let op ← match op with
      | "<" => pure "<"
      | "<=" => pure "≤"
      | ">" => pure ">"
      | ">=" => pure "≥"
      | "==" => pure "="
      | _ => throw ⟨"E_TYPE", "expected an Int comparison", e.span⟩
    return s!"({← operand x post a} {op} {← operand x post b})"
  | _ => throw ⟨"E_TYPE", "expected a Bool predicate", e.span⟩

private def clause (x : String) (post : Bool) : Parser String := do
  discard (expect "{")
  let p ← predicate x post (← expressionFragment)
  discard (expect "}")
  return p

private def goal : Parser Goal := do
  discard (expect "fn")
  let name ← bindingName
  discard (expect "(")
  let param ← bindingName
  let x := param.value
  if x == "result" || name.value == x || name.value == "main" then
    throw ⟨"E_NAME", "expected a unary helper with a fresh parameter", param.span⟩
  for t in [":", "Int", ")", "->", "Int"] do discard (expect t)
  let start := (← previous).stop
  let pre ← if ← consume "requires" then clause x false else pure "True"
  discard (expect "ensures")
  let post ← clause x true
  let b ← block
  let bad : Diagnostic := ⟨"E_UNSUPPORTED", "expected parameter + literal or parameter - literal", b.span⟩
  unless b.statements.isEmpty do throw bad
  let .binary sign left right := b.result.kind | throw bad
  let .variable v := left.kind | throw bad
  unless v == x && (sign == "+" || sign == "-") do throw bad
  let n ← number right
  discard (expect "by")
  discard (expect "grind")
  unless (← peek).kind == .eof do throw ⟨"E_PARSE", "only by grind is supported", (← peek).span⟩
  return ⟨pre, post, sign, n, start, b.span⟩

private def project (inputs : Inputs) (g : Goal) : IO ByteArray := do
  let file := inputs.files[0]!
  let bytes := file.text.toUTF8
  let raw := bytes.extract 0 g.start ++ " ".toUTF8 ++ bytes.extract g.body.start g.body.stop
  let some text := String.fromUTF8? raw | Host.fail "E_INPUT: invalid projection"
  let entry := { file with text, path := "vdts.vast".toUTF8 }
  let module ← match Frontend.parse limits #[entry.toSource] with
    | .ok m => pure m
    | .error es => Host.fail ("\n".intercalate (es.toList.map inputs.diagnostic))
  let pkg : Package := { source := flatPackage, name := "legacy_flat", version := "1.0.0",
                         edition, modules := #[module] }
  inputs.accept (Wire.request ⟨"vdts.vast", entry, #[entry], #[pkg], true⟩)

private def generate (g : Goal) (request source : ByteArray) : String :=
  let op := if g.sign == "+" then "add" else "sub"
  let conclusion := g.post.replace "result" s!"(x {g.sign} {g.n})"
  let pinned := template.replace "@commit@" Host.Toolchain.commit
  let program := ((((((pinned.replace "@op@" op).replace "@sign@" g.sign).replace "@n@"
    (toString g.n)).replace "@pre@" g.pre).replace "@post@" g.post).replace "@goal@" conclusion)
  "-- source SHA256 " ++ Host.Sha256.digest source ++ "\n" ++
    program.replace "@request@" (reprStr (Host.lossy request))

def run (path : Host.Path) (replay : Option Host.Path) : IO Unit := do
  let inputs ← Inputs.add {} none path (← Inputs.canonical path)
  if inputs.bytes > 4096 then Host.fail "E_LIMIT: VDTS input exceeds 4096 bytes"
  let src := inputs.files[0]!.toSource
  let g ← inputs.accept (whole limits src false goal)
  let request ← project inputs g
  let program := generate g request src.text.toUTF8
  if let some file := replay then
    let saved ← Inputs.add {} none file (← Inputs.canonical file)
    unless saved.files[0]!.text == program do Host.fail "E_REPLAY: proof differs from regenerated proof"
  let id ← Host.Embedded.identity
  let root := Host.join id.directory "lean-kernel"
  let modules := Host.join root ".lake/build/lib/lean"
  let env := #["LEAN_PATH=".toUTF8 ++ modules, "LEAN_NUM_THREADS=1".toUTF8]
  let args := #["lean", "-DwarningAsError=true", "--stdin"].map String.toUTF8
  let .ok out ← (Host.Process.capture args (.complete 65536) env root program.toUTF8 (some 30000)).toBaseIO
    | Host.fail "E_UNPROVED: Lean unavailable or exceeded resource limit"
  let report := Host.lossy out.stdout
  let expected := "'VDTS.certified' depends on axioms: [propext, Classical.choice, Quot.sound]"
  unless out.status == 0 && report.trimAscii.toString == expected ++ "\nVDTS_CORE_OK" do
    Host.fail s!"E_UNPROVED: Lean did not confirm the proof\n{report}{Host.lossy out.stderr}"
  if replay.isNone then Host.Files.writeAll 1 program.toUTF8
  IO.eprintln "VDTS accepted (Core, by grind)"

end Vastitas.VDTS
