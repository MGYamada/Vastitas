import Lean.Data.Json
import VastitasKernel.Program

namespace VastitasKernel.JsonDecode
open Lean

def str (j : Json) (key : String) : Except String String :=
  j.getObjValAs? String key

def field (j : Json) (key : String) : Except String Json :=
  j.getObjVal? key

def array (j : Json) (key : String) : Except String (List Json) := do
  pure (← (← field j key).getArr?).toList

def optionalArray (j : Json) (key : String) : Except String (List Json) := do
  match j.getObjVal? key with
  | .error _ => return []
  | .ok value => return (← value.getArr?).toList

/-- Structured path components. A component never contains `:`, so joining
components with `::` for a string lookup always splits back into the same list. -/
def segments (j : Json) (key : String) : Except String (List String) := do
  let parts ← (← array j key).mapM Json.getStr?
  -- `toList.contains` rather than `String.contains`, whose recursion over
  -- positions the kernel cannot evaluate (#1039).
  if parts.any fun part => part.isEmpty || part.toList.contains ':' then
    throw s!"'{key}' path components must be nonempty and contain no ':'"
  return parts

/-- `name.splitOn "::"` by structural recursion on the characters, so the
kernel can evaluate it (#1039). Both characters of the separator are `:`, so a
partial match never hides the start of another one, and the greedy scan below
splits exactly where `String.splitOn` does (`JsonDecodeRegression` compares
them). -/
def splitPath (name : String) : List String :=
  go name.toList []
where
  go : List Char → List Char → List String
    | [], acc => [String.ofList acc.reverse]
    | ':' :: ':' :: rest, acc => String.ofList acc.reverse :: go rest []
    | c :: rest, acc => go rest (c :: acc)

def fields (j : Json) (allowed : List String) : Except String Unit := do
  -- Visit keys in map order without materializing an array at every node
  -- when the kernel replays a source decoder (#1069).
  for (key, _) in (← j.getObj?) do
    if !allowed.contains key then throw s!"unknown protocol field '{key}'"

def decodeSpan (j : Json) : Except String Span := do
  let s ← field j "span"
  fields s ["start", "end", "line", "column"]
  let start ← s.getObjValAs? Nat "start"
  let finish ← s.getObjValAs? Nat "end"
  let line ← s.getObjValAs? Nat "line"
  let column ← s.getObjValAs? Nat "column"
  if start > finish || line == 0 || column == 0 then
    throw "invalid source span"
  pure { start, «end» := finish, line, column }

end VastitasKernel.JsonDecode
