import cli.Verification.Terms

/-! Long texts as trees of short literals. The kernel then reduces only short
UTF-8 encodings. -/
namespace Vastitas.Host.Verification

/-- The characters of a leaf of `literalTree`. -/
def literalLeafChars := 24

/-- Balanced halves down to short leaves. The left half comes first. -/
def literalTree [Monad m] (leaf : String → m α) (join : α → α → m α) (chars : Array Char) : m α :=
  if h : chars.size ≤ literalLeafChars then leaf (String.ofList chars.toList)
  else do
    have : 24 < chars.size := Nat.lt_of_not_le h
    let left ← literalTree leaf join (chars.extract 0 (chars.size / 2))
    join left (← literalTree leaf join (chars.extract (chars.size / 2) chars.size))
termination_by chars.size
decreasing_by all_goals (simp only [Array.size_extract]; omega)

/-- A string literal as a balanced append of short leaves, which keep
reductions of UTF-8 encodings bounded. -/
def stringLiteral (text : String) : String :=
  literalTree (m := Id) leanString (fun a b => s!"({a} ++ {b})") text.toList.toArray

/-- The characters of a leaf of `sizedNodes`. -/
def textCharsPerLeaf := 128

/-- Pieces of `count` characters, the last one shorter. -/
def pieces (text : String) (count : Nat) : Array String := Id.run do
  let b := text.toUTF8
  let piece := fun start stop => String.fromUTF8! (b.extract start stop)
  let mut out := #[]
  let mut start := 0
  let mut chars := 0
  for h : i in [:b.size] do
    if b[i] &&& 0xc0 != 0x80 then
      if chars == count then
        out := out.push (piece start i)
        start := i
        chars := 0
      chars := chars + 1
  return if start < b.size then out.push (piece start b.size) else out

/-- Leaves of at most `textCharsPerLeaf` characters, and then each level of
balanced joins. The result is the root, none for an empty text. -/
def sizedNodes [Monad m] [Inhabited α] (leaf : String → m α) (join : α → α → m α) (text : String) :
    m (Option α) := do
  let mut level ← (pieces text textCharsPerLeaf).mapM leaf
  while level.size > 1 do
    let mut parents := #[]
    for i in [:level.size / 2] do
      parents := parents.push (← join level[2 * i]! level[2 * i + 1]!)
    if level.size % 2 == 1 then parents := parents.push level.back!
    level := parents
  return level[0]?

/-! ## Shared pieces -/

/-- Definitions of pieces. Equal leaves and equal joins are one piece. The
pieces are numbered in the order of their definitions. -/
structure Pool (α : Type) where
  parts : Array α := #[]
  leaves : Std.HashMap String Nat := {}
  joins : Std.HashMap (Nat × Nat) Nat := {}
  lines : Array String := #[]
  /-- The lines of the complete modules, each with the number of pieces that
  were defined when it was complete. -/
  batches : Array (Nat × Array String) := #[]

abbrev Build (α : Type) := StateM (Pool α)

namespace Build

def line (text : String) : Build α Unit := modify fun p => { p with lines := p.lines.push text }

private def add (part : α) (lines : Array String) : Build α Nat := modifyGet fun p =>
  let index := p.parts.size
  (index, { p with parts := p.parts.push part, lines := p.lines ++ lines })

/-- The piece of a leaf. `define` gets the number of a new one. -/
def leaf (define : Nat → α × Array String) (text : String) : Build α Nat := do
  if let some part := (← get).leaves[text]? then return part
  let count := (← get).parts.size
  let (part,lines) := define count
  let index ← add part lines
  modify fun p => { p with leaves := p.leaves.insert text index }
  return index

/-- The piece of two joined pieces. -/
def join [Inhabited α] (define : Nat → α → α → α × Array String) (left right : Nat) :
    Build α Nat := do
  if let some part := (← get).joins[(left,right)]? then return part
  let a := (← get).parts[left]!
  let b := (← get).parts[right]!
  let count := (← get).parts.size
  let (part,lines) := define count a b
  let index ← add part lines
  modify fun p => { p with joins := p.joins.insert (left,right) index }
  return index

/-- A module holds about this many lines of definitions. Elaboration keeps
the declarations of a module until its process ends. -/
def linesPerModule := 128

/-- Complete a module when enough lines are pending, or any at the end. -/
def flush (last := false) : Build α Unit := modify fun p =>
  if p.lines.size ≥ linesPerModule || (last && !p.lines.isEmpty) then
    { p with batches := p.batches.push (p.parts.size, p.lines), lines := #[] }
  else p

end Build

/-- The characters kept at both ends of a scanned text: the longest trigger
of a scan. -/
def window := 8

/-- Both ends of a scanned text. The last characters are in reverse order. -/
structure Ends where
  first : List Char
  last : List Char
  deriving Inhabited

def Ends.of (text : String) : Ends :=
  let chars := text.toList
  ⟨chars.take window, chars.reverse.take window⟩

def Ends.append (a b : Ends) : Ends :=
  ⟨(a.first ++ b.first).take window, (b.last ++ a.last).take window⟩

/-- Both ends as two lists of literals. -/
def Ends.literals (e : Ends) : String := s!"{charsLiteral e.first} {charsLiteral e.last}"

end Vastitas.Host.Verification
