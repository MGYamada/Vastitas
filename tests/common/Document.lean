import tests.common.Text

/-! JSON documents of the tests. `document["name"][0]` is null where the
document has no such part. A `Place` is a part of a document that a test
changes. -/
namespace Lean.Json

instance : GetElem Json String Json fun _ _ => True := ⟨fun j key _ => (j.getObjVal? key).toOption.getD .null⟩
instance : GetElem Json Nat Json fun _ _ => True := ⟨fun j i _ => (j.getArrVal? i).toOption.getD .null⟩

instance : Vastitas.Test.Harness.Shown Json := ⟨Json.compress⟩
instance : Repr Json := ⟨fun j _ => j.compress⟩

def text? : Json → Option String
  | .str s => some s
  | _ => none
def items? : Json → Option (Array Json)
  | .arr xs => some xs
  | _ => none
def flag? : Json → Option Bool
  | .bool b => some b
  | _ => none
def nat? (j : Json) : Option Nat := j.getNat?.toOption
def int? (j : Json) : Option Int := j.getInt?.toOption
def number? (j : Json) : Option Float := j.getNum?.toOption.map (·.toFloat)
def fields? : Json → Option (Std.TreeMap String Json)
  | .obj fields => some (.ofList fields.toList)
  | _ => none

def isObject (j : Json) : Bool := j.fields?.isSome
def isArray (j : Json) : Bool := j.items?.isSome

private def as (kind place : String) (j : Json) (read : Json → Option α) : IO α :=
  (read j).mustOr s!"{place}: not {kind}: {j.compress}"

def text (j : Json) (place : String := by exact here%) : IO String := j.as "a string" place text?
def items (j : Json) (place : String := by exact here%) : IO (Array Json) := j.as "an array" place items?
def flag (j : Json) (place : String := by exact here%) : IO Bool := j.as "a Boolean" place flag?
def nat (j : Json) (place : String := by exact here%) : IO Nat := j.as "a natural number" place nat?
def int (j : Json) (place : String := by exact here%) : IO Int := j.as "an integer" place int?
def number (j : Json) (place : String := by exact here%) : IO Float := j.as "a number" place number?
def fields (j : Json) (place : String := by exact here%) : IO (Std.TreeMap String Json) :=
  j.as "an object" place fields?

/-- The part with this key or index. -/
class Key (α : Type) where
  find : Json → α → Option Json

instance : Key String := ⟨fun j key => (j.getObjVal? key).toOption⟩
instance : Key Nat := ⟨fun j i => (j.getArrVal? i).toOption⟩

def get? [Key α] (j : Json) (key : α) : Option Json := Key.find j key

/-- The part at a JSON pointer. -/
def pointer? (j : Json) (path : String) : Option Json :=
  ((path.pieces "/").drop 1).foldlM (init := j) fun j step =>
    match j with
    | .arr _ => step.toNat?.bind fun i => j.get? i
    | _ => j.get? step

def pointer (j : Json) (path : String) (place : String := by exact here%) : IO Json :=
  (j.pointer? path).mustOr s!"{place}: no value at {path}"

/-- The text with one item to a line, as the tracked fixtures hold it. -/
partial def indented (j : Json) (indent : String := "") : String :=
  let deeper := indent ++ "  "
  let list (first last : String) (items : List String) :=
    if items.isEmpty then first ++ last
    else s!"{first}\n{",\n".intercalate (items.map (deeper ++ ·))}\n{indent}{last}"
  match j with
  | .arr items => list "[" "]" (items.toList.map (·.indented deeper))
  | .obj fields => list "{" "}" (fields.toList.map fun (key, value) => s!"{(Json.str key).compress}: {value.indented deeper}")
  | j => j.compress

end Lean.Json

namespace Vastitas.Test

open Lean (Json)

def parseJson (text : String) (place : String := by exact here%) : IO Json :=
  match Json.parse text with
  | .ok j => return j
  | .error e => throw <| IO.userError s!"{place}: {e}: {text.cut 0 400}"

def utf8 (bytes : ByteArray) (place : String := by exact here%) : IO String :=
  (String.fromUTF8? bytes).mustOr s!"{place}: the bytes are not UTF-8"

def parseBytes (bytes : ByteArray) (place : String := by exact here%) : IO Json := do
  parseJson (← utf8 bytes place) place

inductive Step where
  | key (name : String)
  | index (i : Nat)
  deriving Repr

/-- A part of a document that can change. -/
structure Place where
  root : IO.Ref Json
  path : List Step := []

namespace Place

def of (j : Json) : IO Place := return { root := ← IO.mkRef j }

instance : GetElem Place String Place fun _ _ => True := ⟨fun p key _ => { p with path := p.path ++ [.key key] }⟩
instance : GetElem Place Nat Place fun _ _ => True := ⟨fun p i _ => { p with path := p.path ++ [.index i] }⟩

private def look (j : Json) : List Step → Json
  | [] => j
  | .key name :: rest => look j[name] rest
  | .index i :: rest => look j[i] rest

/-- A field can be new, and an item cannot. -/
private def change (f : Json → Except String (Json × α)) (j : Json) : List Step → Except String (Json × α)
  | [] => f j
  | .key name :: rest => do
    let fields ← match j with
      | .obj fields => pure fields
      | .null => pure ∅
      | _ => throw s!"no field {name} in {j.compress.cut 0 200}"
    let (value, result) ← change f ((fields.get? name).getD .null) rest
    return (.obj (fields.insert name value), result)
  | .index i :: rest => do
    let .arr items := j | throw s!"no item {i} in {j.compress.cut 0 200}"
    let some item := items[i]? | throw s!"no item {i} of {items.size}"
    let (value, result) ← change f item rest
    return (.arr (items.set! i value), result)

private def edit (p : Place) (f : Json → Except String (Json × α)) : IO α := do
  match change f (← p.root.get) p.path with
  | .ok (j, result) => p.root.set j; return result
  | .error e => throw <| IO.userError e

private def list (f : Array Json → Except String (Array Json × α)) : Json → Except String (Json × α)
  | .arr items => do let (items, result) ← f items; return (.arr items, result)
  | j => throw s!"not an array: {j.compress.cut 0 200}"

def get (p : Place) : IO Json := return look (← p.root.get) p.path
def set (p : Place) (value : Json) : IO Unit := p.edit fun _ => .ok (value, ())
def modify (p : Place) (f : Json → Json) : IO Unit := do p.set (f (← p.get))
/-- The value, with null left in its place. -/
def take (p : Place) : IO Json := p.edit fun j => .ok (.null, j)

/-- The parts of an array. -/
def items (p : Place) : IO (Array Place) := do
  return (Array.range (← (← p.get).items).size).map (p[·])

/-- The parts of an object. -/
def values (p : Place) : IO (Array Place) := do
  return (← (← p.get).fields).keysArray.map (p[·])

/-- The items of an array or the values of an object, and nothing else. -/
def parts (p : Place) : IO (Array Place) := do
  match ← p.get with
  | .arr items => return (Array.range items.size).map (p[·])
  | .obj fields => return fields.keysArray.map (p[·])
  | _ => return #[]

/-- The first part for which `test` holds, a part before what it contains. -/
partial def first? (p : Place) (test : Json → Bool) : IO (Option Place) := do
  if test (← p.get) then return some p
  (← p.parts).findSomeM? (·.first? test)

/-- The part at a JSON pointer, which must be there. -/
def pointer (p : Place) (path : String) : IO Place := do
  discard <| (← p.get).pointer path
  let mut at' := p
  for step in (path.pieces "/").drop 1 do
    at' ← match ← at'.get, step.toNat? with
      | .arr _, some i => pure at'[i]
      | _, _ => pure at'[step]
  return at'

/-- The field at a JSON pointer. It can be new in an object that is there. -/
def field (p : Place) (path : String) : IO Place := do
  let (parent, name) ← (path.splitLast? "/").mustOr s!"no field in {path}"
  return (← p.pointer parent)[name]

def last (p : Place) : IO Place := do
  let items ← p.items
  items.back?.mustOr "no last item"

def push (p : Place) (value : Json) : IO Unit := p.edit <| list fun items => .ok (items.push value, ())
def extend (p : Place) (values : Array Json) : IO Unit := p.edit <| list fun items => .ok (items ++ values, ())
def pop (p : Place) : IO Json := p.edit <| list fun items =>
  match items.back? with
  | some item => .ok (items.pop, item)
  | none => .error "no last item"
def insert (p : Place) (i : Nat) (value : Json) : IO Unit := p.edit <| list fun items =>
  if i ≤ items.size then .ok (items.extract 0 i ++ #[value] ++ items.extract i, ()) else .error s!"no place {i}"
/-- Remove an item, and return it. -/
def remove (p : Place) (i : Nat) : IO Json := p.edit <| list fun items =>
  match items[i]? with
  | some item => .ok (items.extract 0 i ++ items.extract (i + 1), item)
  | none => .error s!"no item {i} of {items.size}"
def reverse (p : Place) : IO Unit := p.edit <| list fun items => .ok (items.reverse, ())
def swap (p : Place) (i j : Nat) : IO Unit := p.edit <| list fun items =>
  if i < items.size && j < items.size then .ok (items.swapIfInBounds i j, ()) else .error s!"no items {i} and {j}"
def truncate (p : Place) (n : Nat) : IO Unit := p.edit <| list fun items => .ok (items.take n, ())
def clear (p : Place) : IO Unit := p.edit fun
  | .arr _ => .ok (.arr #[], ())
  | .obj _ => .ok (.obj ∅, ())
  | _ => .error "neither an array nor an object"
/-- Put the items into the order of their keys. -/
def sortBy [Ord β] (p : Place) (key : Json → β) : IO Unit := p.edit <| list fun items =>
  .ok ((items.toList.mergeSort fun a b => (compare (key a) (key b)).isLE).toArray, ())
def retain (p : Place) (keep : Json → Bool) : IO Unit := p.edit <| list fun items => .ok (items.filter keep, ())

/-- Remove a field, and return it if there was one. -/
def erase (p : Place) (name : String) : IO (Option Json) := p.edit fun
  | .obj fields => .ok (.obj (fields.erase name), fields.get? name)
  | j => .error s!"not an object: {j.compress.cut 0 200}"

end Place
end Vastitas.Test
