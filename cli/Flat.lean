import cli.Flat.Resolve
import cli.Flat.Wire

/-! The only flat frontend entry point. Physical files occupy disjoint byte
ranges separated by one unused byte. Never concatenate their source text. -/
namespace Vastitas.Flat

def sources (paths : Array ByteArray) (texts : Array String) : Except Diagnostic (Array Source) := do
  if paths.size != texts.size then
    throw ⟨"E_INPUT", "each compilation input needs one source path", {}⟩
  let mut files := Array.emptyWithCapacity paths.size
  let mut offset := 0
  for path in paths, text in texts do
    files := files.push (Source.mk path text offset)
    offset := offset + text.utf8ByteSize + 1
  return files

def compile (protocol : Nat) (limits : Limits) (paths : Array ByteArray) (texts : Array String) :
    Except (Array Diagnostic) (ByteArray × Bool) := do
  let files ← (sources paths texts).mapError fun e => #[e]
  let m ← parse limits files
  let observed := m.functions.any (!·.observations.isEmpty)
  let root := files[0]!.path
  let some bytes := Wire.request protocol (Host.lossy root) files m limits.bytes
    | throw #[⟨"E_LIMIT",
        s!"the request of the program exceeds {limits.bytes} bytes, the largest request that the kernel reads", {}⟩]
  return (bytes, observed)

end Vastitas.Flat
