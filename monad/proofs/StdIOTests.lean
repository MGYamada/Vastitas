import monad.proofs.StdIO

namespace Vastitas.MonadIO.Tests

private def input (text : String) : StdIn := { bytes := text.toUTF8 }

private def fails {α : Type} (r : Result α) (e : IOError) : Bool :=
  match r with
  | .error error => error == e
  | .ok _ => false

#guard (input " \r\n\u0085\u202f").nextToken.1.toOption == some none
#guard fails (input "").readToken.1 .unexpectedEOF
#guard (input "A B").readTokenInto "old" |>.2.1 == "A"
#guard (input "A").nextToken.2.nextTokenInto "old" |>.2.1 == "old"
#guard (input "あ\u3000い").readToken.2.readToken.1.toOption == some "い"
#guard (input "\ufeffabc").readToken.1.toOption == some "\ufeffabc"

private def broken : StdIn :=
  { bytes := "a".toUTF8 ++ ⟨#[0xff,0x80]⟩ ++ "b\u300042".toUTF8 }

#guard fails (broken.nextTokenInto "old").1 (.invalidUTF8 ⟨1⟩)
#guard (broken.nextTokenInto "old").2.1 == "old"
#guard (broken.nextToken.2.readVec StdIn.int 0).2 == broken.nextToken.2
#guard (broken.nextToken.2.read StdIn.int).1.toOption == some 42

private def cut : StdIn := { bytes := ⟨#[0xe3,0x81]⟩ }
#guard fails cut.readToken.1 (.invalidUTF8 ⟨0⟩)
#guard ({ cut with bytes := cut.bytes.push 0x82 }).readToken.1.toOption == some "あ"
#guard fails ({ cut with faultAtEnd := some 4 }).readToken.1 (.readFault 4)
#guard fails ({ cut with bytes := ⟨#[0xff]⟩, faultAtEnd := some 4 }).nextToken.2.readToken.1
  (.readFault 4)

private def fault : StdIn := { input "12" with faultAtEnd := some 5 }
#guard fails (fault.read StdIn.int).1 (.readFault 5)
#guard (fault.readVec StdIn.int 0).1.toOption == some #[]
#guard fails (fault.nextToken.2.readVec StdIn.int 1).1 (.readFault 5)
#guard (fault.nextToken.2.readTokenInto "old").2 == ("old", fault.nextToken.2)

#guard ["1a", "-", "+12", "１２", "1_2"].all fun s => fails (StdIn.int s) .invalidInteger
#guard (StdIn.int "-123456789012345678901234567890").toOption == some (-123456789012345678901234567890)
#guard (StdIn.i64 "-9223372036854775808").toOption == some Int64.minValue
#guard (StdIn.i64 "9223372036854775807").toOption == some Int64.maxValue
#guard fails (StdIn.i64 "9223372036854775808") .outOfRange
#guard fails (StdIn.i64 "-9223372036854775809") .outOfRange
#guard ((input "-1 2 3").readVec StdIn.int 2).1.toOption == some #[-1, 2]
#guard ((input "-1 2 3").readVec StdIn.int 2).2.readToken.1.toOption == some "3"
#guard fails ((input "-1 bad 3").readVec StdIn.int 3).1 .invalidInteger
#guard ((input "-1 bad 3").readVec StdIn.int 3).2.readToken.1.toOption == some "3"
#guard fails ((input "-1").readVec StdIn.int 2).1 .unexpectedEOF

-- Check the values and the unread suffix independently. Keep just one
-- vector plus the original bytes, even for the largest sample.
private def sameReads (count : Nat) : Bool := Id.run do
  let mut text := ""
  for i in [:count] do text := (text.push (if i % 2 == 0 then '5' else '3')).push ' '
  let initial := input (text.push '7')
  let (result, rest) := initial.readVec StdIn.int count
  let .ok values := result | return false
  if values.size != count then return false
  let mut single := initial
  for x in values do
    let (v, next) := single.read StdIn.int
    if v.toOption != some x then return false
    single := next
  return single.pos == rest.pos && (rest.read StdIn.int).1.toOption == some 7

#guard [0, 1, 1000, 100000, 1000000].all sameReads

-- Err reaches finish. Inside program, the Result layer stops on the first failure.
private def program : ExceptT IOError StdIO Int := do
  let x ← ExceptT.mk (fromInput (·.read StdIn.int))
  let y ← ExceptT.mk (showValue x "x")
  ExceptT.mk (println (formatInteger y true 8))
  return 0

private def finish : Result Int → StdIO Int
  | .ok n => pure n
  | .error _ => pure 7

private def run (s : String) (responses : List (Option Failure) := []) :=
  execute (program.run >>= finish) { input := input s, responses }

#guard (run "5").1 == 0
#guard (run "5").2.events == #[.write .stderr "x = 5\n".toUTF8, .write .stdout "00000101\n".toUTF8]
#guard formatInteger (-5) true 8 == "-0000101"
#guard formatInteger (-5) false 6 == "-00005"
#guard formatInteger 0 true 0 == "0"
#guard formatInteger 123456 false 2 == "123456"
#guard (execute (println (formatInteger 123 false 729) >>= fun _ => pure 0) {}).2.events ==
  #[.write .stdout ((String.ofList (List.replicate 726 '0')) ++ "123\n").toUTF8]
#guard (run "bad").1 == 7 && (run "bad").2.events.isEmpty
#guard (run "5" [some ⟨3, 1⟩]).2.events ==
  #[.write .stderr "x".toUTF8, .notify .stderr 3]
#guard (run "5" [none, some ⟨4, 0⟩]).1 == 1
#guard exitStatus 256 true == 1 && exitStatus (-1) true == 255 && exitStatus 7 true == 7

private def buffered : World := { buffer := "A\n", responses := [some ⟨9,1⟩] }
private def shown := (showValue 42 "42").run buffered
#guard shown.1.toOption == some 42 && shown.2.pending == some 9
#guard shown.2.events == #[.write .stdout "A".toUTF8, .write .stderr "42 = 42\n".toUTF8]
#guard (execute (pure 0) shown.2).1 == 1 && (execute (pure 7) shown.2).1 == 7
#guard (execute (pure 7) buffered).1 == 7
#guard fails (flush.run shown.2).1 (.writeFault 9)
#guard fails ((println "B").run shown.2).1 (.writeFault 9)
#guard (execute (pure 0) ((println "B").run shown.2).2).2.events ==
  shown.2.events.push (.notify .stdout 9)
#guard (execute (pure 0) ((println "B").run shown.2).2).1 == 0
#guard let both := (showValue 42 "42").run { buffered with responses := [some ⟨9,1⟩, some ⟨8,0⟩] }
       fails both.1 (.writeFault 8) && both.2.pending == some 9

end Vastitas.MonadIO.Tests
