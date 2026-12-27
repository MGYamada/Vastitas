import VastitasPublicTest.SingletonFixtures
import VastitasKernel.ResourceProtocol
import VastitasKernel.LLVM.Emission
import VastitasKernel.RegressionRequest

/-! The observations of `show!` on the wire and in the LLVM module (#836). The public decoder and checker accept observations
only on the entry point `main`, only on its
top-level statements in order, and only of values that `show!` writes. A
`println!` can stand in a loop or an `if` there, and nowhere else.
The entry point returns the exit status of `main` and writes each value each
time that it binds it. -/
namespace VastitasKernel.ResourceSource.Wire.ObservationRegression
open Lean

private def span : Json := Json.mkObj [
  ("start", toJson (0 : Nat)), ("end", toJson (1 : Nat)),
  ("line", toJson (1 : Nat)), ("column", toJson (1 : Nat))]
private def withField (j : Json) (key : String) (value : Json) : Json :=
  Json.mkObj ((key, value) :: ((j.getObj?.toOption.getD {}).toArray.toList.filter (·.1 != key)))
private def named (name : String) : Json := Json.mkObj [("kind", toJson "named"), ("name", toJson name)]
private def integer (value : String) : Json := Json.mkObj [
  ("kind", toJson "integer"), ("value", toJson value), ("span", span)]
private def var (name : String) : Json := Json.mkObj [
  ("kind", toJson "variable"), ("name", toJson name), ("span", span)]
private def call (callee : String) (arguments : List Json) : Json := Json.mkObj [
  ("kind", toJson "call"), ("callee", toJson callee), ("args", toJson arguments), ("span", span)]
private def binary (op : String) (left right : Json) : Json := Json.mkObj [
  ("kind", toJson "binary"), ("op", toJson op), ("left", left), ("right", right), ("span", span)]
private def letE (name : String) (value : Json) (annotation : Json := Json.null) : Json := Json.mkObj [
  ("kind", toJson "let"), ("name", toJson name), ("annotation", annotation), ("value", value), ("span", span)]
private def fn (name : String) (statements : List Json) (result : Json)
    (observations : Option (List Json) := none) : Json :=
  let ty := if name == "main" then Json.mkObj [
      ("kind", toJson "stdio"), ("action", toJson "from_fn"), ("result", named "Int"),
      ("stdout", toJson "out"), ("stderr", toJson "log")] else named "Int"
  let function := Json.mkObj [
    ("name", toJson name), ("params", toJson ([] : List Json)), ("return_type", ty),
    ("body", Json.mkObj [("statements", toJson statements), ("result", result), ("span", span)]),
    ("public", toJson false), ("span", span)]
  match observations with
  | some observations => withField function "observations" (toJson observations)
  | none => function
private def observation (statement : Nat) (label : String) : Json := Json.mkObj [
  ("statement", toJson statement), ("label", toJson label)]
private def mod (functions : List Json) (path : List String := []) : Json := Json.mkObj [
  ("path", toJson path), ("public", toJson true), ("span", span),
  ("imports", toJson ([] : List Json)), ("generics", toJson ([] : List Json)),
  ("methods", toJson ([] : List Json)), ("functions", toJson functions)]
private def input (modules : List Json) (version : Nat := RegressionRequest.currentProtocol) : Json :=
  RegressionRequest.package "show" modules version "1.0.0"

/-- `let a = show!(20 + 22); let n: Nat = show!(7); let b = show!(a < 50);
let u = show!(()); let p = show!(pair(a, -3)); a - 342`. -/
private def statements : List Json := [
  letE "a" (binary "+" (integer "20") (integer "22")),
  letE "n" (integer "7") (named "Nat"),
  letE "b" (binary "<" (var "a") (integer "50")),
  letE "u" (Json.mkObj [("kind", toJson "unit"), ("span", span)]),
  letE "p" (call "pair" [var "a", Json.mkObj [
    ("kind", toJson "unary"), ("op", toJson "-"), ("operand", integer "3"), ("span", span)]])]
private def shown : List Json := [observation 0 "20 + 22", observation 1 "7",
  observation 2 "a < 50", observation 3 "()", observation 4 "pair(a, -3)"]
private def observed (observations : Option (List Json) := some shown) : Json :=
  fn "main" statements (binary "-" (var "a") (integer "342")) observations
private def helper : Json := fn "helper" [] (integer "1")
private def print (value : Json) : Json := letE "$println_0" value
private def printed (statement : Nat) : Json := Json.mkObj [("statement", toJson statement), ("label", Json.null)]
private def block (statements : List Json) (result : Json := Json.mkObj [("kind", toJson "unit"), ("span", span)]) :
    Json := Json.mkObj [("statements", toJson statements), ("result", result), ("span", span)]
private def conditional (yes no : Json) : Json := Json.mkObj [("kind", toJson "if"),
  ("condition", binary "==" (integer "0") (integer "0")), ("then_branch", yes), ("else_branch", no), ("span", span)]
/-- `for name in 0..3 { … }` -/
private def range (name : String) (body : Json) : Json := Json.mkObj [("kind", toJson "for"), ("name", toJson name),
  ("first", integer "0"), ("last", integer "3"), ("inclusive", toJson false), ("body", body), ("span", span)]
/-- `for i in 0..3 { if 0 == 0 { println!(i); } else { } }` -/
private def loop : Json := range "i" (block [conditional (block [print (var "i")]) (block [])])
private def value (statements : List Json) : Json := conditional (block statements (integer "1")) (block [] (integer "2"))

private def code {α : Type} (result : Except Diagnostic α) : String :=
  match result with | .ok _ => "ok" | .error diagnostic => diagnostic.code

#eval show IO Unit from do
  let rejected : List (String × Json × String) := [
    ("an observation in a pure main", input [mod [withField observed "return_type" (named "Int")]], "E_EFFECT"),
    ("an observation in a pure helper", input [mod [observed none,
      fn "helper" [letE "x" (integer "1") (named "Int")] (var "x") (some [observation 0 "1"])]], "E_EFFECT"),
    ("main of another module", input [mod [observed none], mod [observed] ["inner"]], "E_MAIN"),
    ("no such statement", input [mod [observed (some [observation 5 "x"])]], "E_PROTOCOL"),
    ("statements out of order", input [mod [observed (some [observation 1 "7", observation 0 "20 + 22"])]], "E_PROTOCOL"),
    ("a statement twice", input [mod [observed (some [observation 0 "a", observation 0 "a"])]], "E_PROTOCOL"),
    ("an empty list", input [mod [observed (some [])]], "E_PROTOCOL"),
    ("a foreign observation field", input [mod [observed (some [withField (observation 0 "a") "type" (toJson "Int")])]],
      "E_PROTOCOL"),
    ("a function value", input [mod [helper, fn "main" [letE "f" (var "helper")] (integer "0")
      (some [observation 0 "helper"])]], "E_TYPE"),
    ("a line outside main", input [mod [observed none, fn "helper" [loop] (integer "0")]], "E_UNSUPPORTED"),
    ("a line in a value", input [mod [fn "main" [letE "x" (value [print (integer "1")])] (var "x")]], "E_UNSUPPORTED"),
    ("a line in an operand of the result", input [mod [fn "main" []
      (binary "+" (value [print (integer "1")]) (integer "1")) (some [printed 0])]], "E_UNSUPPORTED"),
    ("a line without a record", input [mod [fn "main" [loop] (integer "0")]], "E_PROTOCOL"),
    ("a line in the result without a record", input [mod [fn "main" [] (value [print (integer "1")])]], "E_PROTOCOL"),
    ("a record of a loop that writes nothing", input [mod [fn "main" [range "i" (block [])] (integer "0")
      (some [printed 0])]], "E_PROTOCOL"),
    ("a label on a loop", input [mod [fn "main" [loop] (integer "0") (some [observation 0 "i"])]], "E_UNSUPPORTED"),
    ("a function value in a loop", input [mod [helper, fn "main" [range "i" (block [print (var "helper")])]
      (integer "0") (some [printed 0])]], "E_TYPE")]
  let mut failures := #[]
  for (name, json, expected) in rejected do
    for requireMain in [false, true] do
      let actual := code (check json requireMain)
      unless actual == expected do
        failures := failures.push s!"{name}, entry={requireMain}: expected {expected}, got {actual}"
  unless failures.isEmpty do throw (IO.userError ("\n".intercalate failures.toList))
  -- The LLVM reader must bind the stream, type and borrowed register.
  let header : LLVM.TargetHeader :=
    { triple := ⟨"aarch64-apple-darwin".toUTF8.data.toList, by decide⟩
      dataLayout := ⟨"e-m:o-i64:64-n32:64-S128".toUTF8.data.toList, by decide⟩ }
  let .ok (.program artifact ir _) := LLVM.Emission.check (RegressionRequest.physical "observed") header true
    | throw (IO.userError "observation regression: missing LLVM flow")
  unless artifact.model.outputs.toList.map Prod.snd == [some "20 + 22", some "7", some "a < 50",
      some "()", some "pair(a, -3)"] do
    throw (IO.userError "observation regression: wrong LLVM output order")
  for changed in [ir.replace "ptr @show1" "ptr null", ir.replace "i32 0, ptr %b1v0" "i32 1, ptr %b1v0",
      ir.replace "ptr %b1v0, i32 0" "ptr %b1v1, i32 0"] do
    if changed == ir || (LLVM.ExactFlow.parse changed.toUTF8.data.toList).isSome then
      throw (IO.userError "observation regression: LLVM output mutation was not rejected")
  let .ok accepted := check (RegressionRequest.physical "observed") false
    | throw (IO.userError "observation regression: the observed program is rejected")
  unless accepted.checked.observations.map (·.label) == [some "20 + 22", some "7", some "a < 50", some "()",
      some "pair(a, -3)"] do
    throw (IO.userError "observation regression: the checked observations differ from the wire")
  -- Each line of a loop, of an `if` and of the result has its own block.
  match check (RegressionRequest.physical "lines") true with
  | .error diagnostic => throw (IO.userError s!"observation regression: lines in loops: {diagnostic.message}")
  | .ok accepted =>
    unless accepted.checked.observations.map (·.label) == some "3" :: List.replicate 5 none do
      throw (IO.userError "observation regression: a line has no output")
  let .ok (.program artifact _ _) := LLVM.Emission.check (RegressionRequest.physical "lines") header true
    | throw (IO.userError "observation regression: missing LLVM flow with loops")
  unless (artifact.model.outputs.toList.map Prod.snd).countP (·.isNone) == 5 do
    throw (IO.userError "observation regression: a line has no block")
  let written (ir : String) : Nat := (ir.splitOn "call void @vastitas_print_v1(").length - 1
  unless written ir == 5 do
    throw (IO.userError "observation regression: a value is written more than once")
  -- The checked label must agree with the source. Independently test
  -- that the LLVM printer quotes even arbitrary bytes as constant data.
  let sample := RegressionRequest.physical "quoted"
  let m := RegressionRequest.rootModule sample
  let .ok functions := m.getObjValAs? (Array Json) "functions" | throw (IO.userError "missing observed main")
  let label := "\"); call void @exit(i32 9); (\"\\"
  let changed := functions[0]!.setObjVal! "observations" (toJson [observation 0 label])
  let forged := RegressionRequest.withRootModule sample (m.setObjVal! "functions" (.arr #[changed]))
  unless (check forged true).toOption.isNone do
    throw (IO.userError "observation regression: a forged label was accepted")
  let ir := String.join (LLVM.ExactFlow.outputGlobal (0, some label))
  unless (ir.splitOn label).length == 1 &&
      (ir.splitOn "private constant [31 x i8] c\"\\22\\29\\3B\\20\\63\\61").length == 2 do
    throw (IO.userError s!"observation regression: a label is not data:\n{ir}")
  -- Without observations the program writes nothing.
  let .ok (.program artifact ir _) := LLVM.Emission.check (RegressionRequest.physical "plain") header true
    | throw (IO.userError "observation regression: the plain program is not lowered")
  unless artifact.model.outputs.isEmpty && written ir == 0 && artifact.model.entryValue.isSome do
    throw (IO.userError s!"observation regression: the plain entry point writes a value:\n{ir}")
  IO.println s!"observations: {rejected.length * 2 + 4} wire and entry-point cases passed"

end VastitasKernel.ResourceSource.Wire.ObservationRegression
