import cli.LLVM

/-! `vastitas-llvm` calls the pinned LLVM without the compiler. The checks of
the native toolchain use it on modules that they supply themselves. -/
open Vastitas.Host

private def run : List String → IO Unit
  | ["describe"] => do
    let ⟨triple, layout⟩ ← LLVM.hostTarget
    let level := ((repr LLVM.optimization).pretty.splitOn ".").getLast!
    IO.println s!"llvm={LLVM.version}\ntriple={triple}\nlayout={layout}\ncodegen={level}"
  | [mode, authorized, handoff, output] => do
    unless mode == "emit" || mode == "emit-runtime" do fail "unknown object mode"
    let expected ← try IO.FS.readBinFile authorized
      catch _ => fail "cannot read authorized fixture bytes"
    LLVM.emitObject expected handoff.toUTF8 output.toUTF8 (runtime := mode == "emit-runtime")
  | _ => fail "usage: vastitas-llvm describe | (emit|emit-runtime) AUTHORIZED.ll HANDOFF.ll OUTPUT.o"

def main (args : List String) : IO UInt32 := do
  try run args; return 0
  catch e => IO.eprintln s!"E_LLVM_QUALIFICATION: {e}"; return 1
