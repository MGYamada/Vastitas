import cli.Main

open Vastitas.CLI

private def accepts (args : Array String) (req : Request) : Bool :=
  match parse (args.map String.toUTF8) with
  | .ok (.run actual) => actual == req
  | _ => false

private def rejects (args : Array String) : Bool :=
  (parse (args.map String.toUTF8)).toOption.isNone

#guard accepts #["check", "--lib", "a", "source", "--lib", "b"]
  { mode := "check", input := some 3, libraries := #[2, 5] }
#guard accepts #["build", "-o", "out", "--manifest-path", "m", "--openblas-prefix", "p",
    "--native-cc", "cc", "--expect-function-revision", "r"]
  { mode := "llvm-build", output := some 2, manifest := some 4, openblas := some 6,
    nativeCC := some 8, expectedRevision := some 10 }
#guard accepts #["check", "a", "--mode", "fast", "--data-layout", "l", "--target-triple", "t"]
  { mode := "llvm-proof-input", verification := some "fast", input := some 1,
    layout := some 5, triple := some 7 }
#guard accepts #["build", "--mode=official", "a", "--llvm-preview", "-o", "out"]
  { mode := "llvm-build", input := some 2, verification := some "official", output := some 5 }
#guard accepts #["check", "a", "--print-function-revision"]
  { mode := "function-revision", input := some 1 }
#guard accepts #["audit-lean", "f"] { mode := "audit-lean", input := some 1 }
#guard accepts #["build", "-o", "x", "a", "--mode=fast"]
  { mode := "llvm-build", output := some 2, input := some 3, verification := some "fast" }
#guard accepts #["build", "a", "-o", "x"]
  { mode := "llvm-build", input := some 1, output := some 3 }
#guard rejects #["build", "a", "--llvm-preview", "--llvm-preview", "-o", "x"]
#guard rejects #["check", "--lib", "a", "--manifest-path", "m"]
#guard rejects #["check", "a", "--mode=official", "--llvm-proof-input",
  "--data-layout", "l", "--target-triple", "t"]
#guard rejects #["check", "a", "--mode=fast", "--mode", "fast"]
#guard rejects #["check", "--lib", "--help"]
#guard rejects #["build", "a", "-o", "out", "--native-cc", ""]
#guard rejects #["check", "a", "--print-function-revision", "--expect-function-revision", "r"]
