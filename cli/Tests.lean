import cli.Main
import cli.Frontend.Tests
import cli.Frontend.MacroTests
import cli.Tests.Generator
import cli.Tests.Runtime
import cli.Verification.Tests

open Vastitas.CLI

private def accepts (args : Array String) (req : Request) : Bool :=
  match parse (args.map String.toUTF8) with
  | .ok (.run actual) => actual == req
  | _ => false

private def rejects (args : Array String) : Bool :=
  (parse (args.map String.toUTF8)).toOption.isNone

private def file (input : String) (libraries : Array String := #[]) : Program :=
  .files input.toUTF8 (libraries.map String.toUTF8)

#guard accepts #["check", "--lib", "a", "source", "--lib", "b"]
  { mode := "check", program := file "source" #["a", "b"] }
#guard accepts #["check", "--dep", "monad=./monad", "source", "--lib", "a", "--dep", "std=./stdlib"]
  { mode := "check", program := file "source" #["a"],
    dependencies := #["monad=./monad".toUTF8, "std=./stdlib".toUTF8] }
#guard accepts #["build", "-o", "out", "--manifest-path", "m", "--openblas-prefix", "p",
    "--native-cc", "cc", "--expect-function-revision", "r"]
  { mode := "llvm-build", program := .package "m".toUTF8, output := some "out".toUTF8,
    openblas := some "p".toUTF8, nativeCC := some "cc".toUTF8, expectedRevision := some "r".toUTF8 }
#guard accepts #["check", "a", "--mode", "fast", "--data-layout", "l", "--target-triple", "t"]
  { mode := "llvm-proof-input", verification := some .fast, program := file "a", target := some ⟨"t", "l"⟩ }
#guard accepts #["build", "--mode=official", "a", "--llvm-preview", "-o", "out"]
  { mode := "llvm-build", program := file "a", verification := some .official, output := some "out".toUTF8 }
#guard accepts #["check", "a", "--print-function-revision"]
  { mode := "function-revision", program := file "a" }
#guard accepts #["check", "--dep", "monad=./monad", "source", "--lib", "a", "--dep", "std=./stdlib"]
  { mode := "check", program := file "source" #["a"],
    dependencies := #["monad=./monad".toUTF8, "std=./stdlib".toUTF8] }
#guard accepts #["build", "-o", "x", "a", "--mode=fast"]
  { mode := "llvm-build", output := some "x".toUTF8, program := file "a", verification := some .fast }
#guard accepts #["build", "a", "-o", "x"]
  { mode := "llvm-build", program := file "a", output := some "x".toUTF8 }
#guard accepts #["check", "--native", "a", "--expect-function-revision", "r"]
  { mode := "native-check", program := file "a", expectedRevision := some "r".toUTF8 }
#guard (parse #["audit-lean".toUTF8, "f".toUTF8]).toOption == some (.audit "f".toUTF8)
#guard (parse #["--version".toUTF8]).toOption == some .version
#guard [#[], #["--help"], #["build", "-h"]].all fun args =>
  (parse (args.map String.toUTF8)).toOption == some .help
#guard rejects #["check", "a", "--mode=slow", "--data-layout", "l", "--target-triple", "t"]
#guard rejects #["audit-lean"]
#guard rejects #["check", "a", "--native", "--print-function-revision"]
#guard rejects #["check", "a", "--native", "--llvm-preview", "--data-layout", "l", "--target-triple", "t"]
#guard rejects #["check", "a", "--native", "--target-triple", "t", "--data-layout", "l"]
#guard rejects #["build", "a", "--native", "-o", "x"]
#guard rejects #["build", "a", "--llvm-preview", "--llvm-preview", "-o", "x"]
#guard rejects #["check", "--dep", "monad=./monad", "--manifest-path", "m"]
#guard rejects #["check", "source", "--dep"]
#guard rejects #["check", "--lib", "a", "--manifest-path", "m"]
#guard rejects #["check", "a", "--mode=official", "--llvm-proof-input",
  "--data-layout", "l", "--target-triple", "t"]
#guard rejects #["check", "a", "--mode=fast", "--mode", "fast"]
#guard rejects #["check", "--lib", "--help"]
#guard rejects #["build", "a", "-o", "out", "--native-cc", ""]
#guard rejects #["check", "a", "--print-function-revision", "--expect-function-revision", "r"]

open Vastitas.Host

#guard Kernel.subprocessError "lean" false (.limit Process.toolLimit) ==
  "E_BUILD: lean wrote more than 64 KiB to standard output"
#guard Kernel.subprocessError "kernel" true (.limit Process.kernelLimit) ==
  "E_BACKEND: kernel wrote more than 256 MiB to standard output"
#guard Kernel.subprocessError "tool" false (.limit 1025) ==
  "E_BUILD: tool wrote more than 1025 bytes to standard output"

#eval show IO Unit from do
  for label in ["E_BUILD: cannot write LLVM handoff",
                "E_LEAN_AUDIT: cannot write the nanoda configuration"] do
    for (cause,expected) in [(interruptMessage, "E_INTERRUPTED: compilation interrupted"),
                            ("disk full", label ++ ": disk full")] do
      let result ← (context (fail cause : IO Unit) (fun _ => label)).toBaseIO
      let .error e := result | throw (IO.userError "lost write error")
      unless toString e == expected do throw e

-- Audit is conditional on both exact identities, the reviewed policy and
-- a single complete success line with a representable declaration count.
private def versionLine := "Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit " ++
  Toolchain.commit ++ ", Release)\n"
#guard Audit.identity versionLine "arm64-apple-darwin"
#guard !Audit.identity (versionLine.replace Toolchain.release "4.34.1") "arm64-apple-darwin"
#guard !Audit.identity (versionLine.replace Toolchain.commit "0000") "arm64-apple-darwin"
#guard !Audit.identity (versionLine.replace "Release" "Debug") "arm64-apple-darwin"
#guard !Audit.identity versionLine "x86_64-unknown-linux-gnu"
#guard !Audit.identity (versionLine ++ "extra\n") "arm64-apple-darwin"
#guard Json.quote "a\"b\\c\nd" == "\"a\\\"b\\\\c\\nd\""
#guard Audit.checkedDeclarations "Checked 12 declarations with no errors\n".toUTF8 == some 12
#guard Audit.checkedDeclarations "Checked 0 declarations with no errors\n".toUTF8 == some 0
#guard ["", "Checked 1 declarations with no errors", "Checked +1 declarations with no errors\n",
    "Checked 1 declarations with no errors\nmore\n",
    "Checked 1 declarations with no errors, skipping exported but unpermitted axioms [\"x\"]\n",
    "Checked 18446744073709551616 declarations with no errors\n"].all
    fun text => (Audit.checkedDeclarations text.toUTF8).isNone
#guard Audit.render "bad \x1b[2J name\u202e\nnext" == "bad \\u{1b}[2J name\\u{202e}\nnext"
#guard (Audit.render (String.ofList (List.replicate 5000 'x'))).length == 2000

#guard ["/", "../", "a/..", "b/.", ""].all fun p => !Files.namesFile p.toUTF8
#guard Files.namesFile "dir/dst".toUTF8 && leaf "dir/dst".toUTF8 == "dst".toUTF8 && parent "dir/dst".toUTF8 == "dir".toUTF8
#guard ["Vastitas.toml", "a/Vastitas.toml", "a/Vastitas.toml/", "a/Vastitas.toml//.", "Vastitas.toml/./"].all fun p =>
  fileName p.toUTF8 == "Vastitas.toml".toUTF8
#guard ["", "/", ".", "//./"].all fun p => fileName p.toUTF8 == .empty
#guard fileName "a/..".toUTF8 == "..".toUTF8 && fileName "Vastitas.toml.".toUTF8 == "Vastitas.toml.".toUTF8
#guard Files.remaining (64 * 1024 * 1024 - 3) == 3
#guard Files.remaining (64 * 1024 * 1024) == 0
#guard Files.remaining 0 == 16 * 1024 * 1024
private def fileId (name : String) (dev ino : UInt64) : Files.Identity := ⟨name.toUTF8,dev,ino⟩
#guard Files.aliases (fileId "src" 1 2) (fileId "link" 1 2)
#guard Files.aliases (fileId "src" 1 2) (fileId "src" 2 3)
#guard !Files.aliases (fileId "src" 1 2) (fileId "dst" 2 2)
#guard (Process.Sink.add {} (.complete 2) "abc".toUTF8).isNone
#guard (Process.Sink.add {} (.complete 3) "abc".toUTF8).isSome
#guard ((Process.Sink.add {} (.tail 2) "abcdef".toUTF8).getD {}).finish (.tail 2) ==
  "[4 earlier bytes omitted]\nef".toUTF8

-- One short wait at the final EOF, even if the child closed its pipes
-- long before exiting. Live pipes and cleanup keep the normal interval.
#guard Process.idleTimeoutMs true false 0 0 0 == 1
#guard Process.idleTimeoutMs false false 0 0 0 == 10
#guard Process.idleTimeoutMs true true 0 0 0 == 10
#guard Process.idleTimeoutMs true false 3 0 0 == 10
#guard Process.idleTimeoutMs true false 0 4 0 == 10
#guard Process.idleTimeoutMs true false 0 0 5 == 10

private def envelope (version : Nat) (ok : Bool) : Bool :=
  let id : Kernel.Identity := ⟨"0123456789abcdef".toUTF8, "4.35.0".toUTF8⟩
  match Kernel.verdict .empty .empty id (some id) 10 version (some ok) 0 .empty with
  | .accepted => true
  | _ => false

#guard envelope 10 true && !envelope 9 true && !envelope 10 false

-- Never inspect or signal an unowned group after reaping its leader.
#eval show IO Unit from do
  let afterReap : IO Bool := throw (IO.userError "no child")
  let checked ← IO.mkRef false
  let members : IO Bool := do checked.set true; pure true
  if ← Process.maySignal afterReap members then throw (IO.userError "signal after reap")
  unless ← Process.maySignal (pure false) members do throw (IO.userError "live leader missed")
  if ← checked.get then throw (IO.userError "unexpected group lookup")
  if ← Process.maySignal (pure true) (pure false) then throw (IO.userError "empty group")
  unless ← Process.maySignal (pure true) members do throw (IO.userError "descendant missed")
  unless ← checked.get do throw (IO.userError "missing group lookup")

section
open Vastitas.Contract
private def dupEnv : Slot → List Int
  | .input => [1, 0, 0]
  | .output => [0, 1, 1]

#guard !(Formula.permutation .input .output).eval dupEnv
#guard (Formula.permutation .input .output).eval (fun s => match s with
  | .input => [1, 0, 0]
  | .output => [0, 0, 1])
#guard rejects #["contract", "compare", "only-one.spec"]
end

section
open Vastitas.VDTS
#guard acceptedReport "'VDTS.certified' does not depend on any axioms\nVDTS_CORE_OK\n"
#guard acceptedReport "'VDTS.certified' depends on axioms: [Quot.sound, propext]\nVDTS_CORE_OK\n"
#guard !acceptedReport "'VDTS.certified' depends on axioms: [sorryAx]\nVDTS_CORE_OK\n"
#guard !acceptedReport "'VDTS.correct' depends on axioms: [propext]\nVDTS_CORE_OK\n"
#guard !acceptedReport "'VDTS.certified' depends on axioms: [propext]\n"
#guard !acceptedReport "'VDTS.certified' depends on axioms: [propext]\nVDTS_CORE_OK\nextra"
private def coreReport := "'VDTS.certified' depends on axioms: [propext]\nVDTS_CORE_OK\n"
#guard acceptedLLVMReport (coreReport ++
  "'VDTS.llvmCertified' depends on axioms: [Classical.choice, Quot.sound]\nVDTS_LLVM_OK\n")
#guard !acceptedLLVMReport (coreReport ++
  "'VDTS.llvmCertified' depends on axioms: [sorryAx]\nVDTS_LLVM_OK\n")
#guard !acceptedLLVMReport coreReport
#guard rejects #["vdts", "compile", "input.vdts"]
#guard rejects #["vdts", "compile", "input.vdts", "--target-triple", "t", "--data-layout", "l", "--extra"]
end
