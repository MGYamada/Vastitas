import cli.Flat.Resolve
import cli.Flat.Wire

/-! The only flat frontend entry point. Physical files occupy disjoint byte
ranges separated by one unused byte. Never concatenate their source text. -/
namespace Vastitas.Flat

def sources (paths texts : Array ByteArray) : Except Diagnostic (Array Source) := do
  if paths.size != texts.size then
    throw ⟨"E_INPUT", "each compilation input needs one source path", {}⟩
  let mut files := Array.emptyWithCapacity paths.size
  let mut offset := 0
  for path in paths, bytes in texts do
    let some text := String.fromUTF8? bytes
      | throw ⟨"E_INPUT", "source text must be UTF-8", { start := offset, stop := offset }⟩
    files := files.push (Source.mk path text offset)
    offset := offset + bytes.size + 1
  return files

def compile (protocol : Nat) (limits : Limits) (paths texts : Array ByteArray) :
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
