import cli.Files
import cli.Frontend.Syntax
import cli.Json

/-! The transport of function revisions. Lean's kernel decides their equality,
identities and selections. The driver keeps the bytes of each value. -/
namespace Vastitas.Host.Revision

def maxReceipt := 16 * 1024 * 1024

/-- The last field of a request that expects a revision. -/
private def key := ",\"expected_function_revision\":".toUTF8

/-- Read the expected revision of `path`, add it to the request, and return the
file too, which the output must not replace. The kernel sees repeated names,
the spellings of numbers and anything else that is not valid in the file. -/
def attach (request : ByteArray) (path : Path) : IO (ByteArray × Files.Protected) := do
  let canonical ← context (realpath path) fun _ =>
    s!"E_INPUT: cannot resolve function revision {shown path}"
  let space := Frontend.limits.bytes - (request.size + key.size)
  let (text,id) ← Files.readBounded path canonical (.revision space)
  let some value := (Json.Raw.of text).toOption.filter (·.isObject)
    | fail "E_FUNCTION_REVISION: expected one JSON object"
  let value := value.bytes
  unless request[request.size-1]? == some '}'.toUInt8 do fail "E_PROTOCOL: invalid package envelope"
  let body := request.size - 1
  -- Reserve the full size once, even to add one field to a large request.
  let joined := request.copySlice 0 (.emptyWithCapacity (body + key.size + value.size + 1)) 0 body
  return ((joined ++ key ++ value).push '}'.toUInt8,
    { canonical, id, path := canonical, kind := "function revision" })

/-- The checked revision that `check --print-function-revision` prints. -/
def printed (receipt : Option Json.Raw) : IO ByteArray := do
  let some receipt := receipt.filter (·.isObject)
    | fail "E_PROTOCOL: backend omitted checked function revision"
  let text := receipt.bytes
  if text.size ≥ maxReceipt then
    fail "E_LIMIT: function revision exceeds the 16 MiB receipt limit"
  return text.push '\n'.toUInt8

/-- The text of the proof input before and after the request. The kernel's
receipt holds the fields of the revision without its input, which equals the
request. The nested values stay as they are spelled. -/
def proofInput (llvm : Json) (receipt : Option Json.Raw) : IO (ByteArray × ByteArray) := do
  let some receipt := receipt | fail "E_PROTOCOL: missing LLVM revision fields"
  let .ok fields := receipt.fields | fail "E_PROTOCOL: invalid LLVM revision fields"
  let names := fields.map (·.1)
  if names.contains "input" || !names.contains "schema" then
    fail "E_PROTOCOL: invalid factored LLVM revision"
  let head := "{\"llvm\":".toUTF8 ++ llvm.bytes ++ ",\"revision\":{\"input\":".toUTF8
  let mut tail := ByteArray.empty
  for (name,value) in fields.qsort (·.1 < ·.1) do
    tail := tail ++ s!",{Json.quote name}:".toUTF8 ++ value.bytes
  return (head, tail ++ "}}\n".toUTF8)

end Vastitas.Host.Revision
