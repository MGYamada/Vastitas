import tests.Harness

/-! Text and sequences in the words of the tests. A place in a text is a
number of bytes from its start, as in a span of a diagnostic. -/

/-- The first line of the term that a default argument belongs to. A failure
then names the call and not the helper. -/
syntax (name := hereTerm) "here%" : term

open Lean in
@[term_elab hereTerm] def elabHere : Elab.Term.TermElab := fun _ _ => do
  let file := ((s!"/{← getFileName}".splitOn "/tests/").getLast?).getD ""
  let line := ((← getFileMap).toPosition ((← getRef).getPos?.getD 0)).line
  return mkStrLit s!"tests/{file}:{line}"

/-- The value, which must be there. -/
def Option.must (value : Option α) (place : String := by exact here%) : IO α :=
  match value with
  | some value => return value
  | none => throw <| IO.userError s!"{place}: no value"

/-- The value, or a failure with `message`. -/
def Option.mustOr (value : Option α) (message : String) : IO α :=
  match value with
  | some value => return value
  | none => throw <| IO.userError message

/-- A character of the control category (`Cc`). -/
def Char.isControl (c : Char) : Bool := c.toNat < 0x20 || 0x7f ≤ c.toNat && c.toNat < 0xa0

namespace String

def isAscii (s : String) : Bool := s.toList.all fun c => c.toNat < 0x80

/-- The bytes from `start` to `stop`. -/
def cut (s : String) (start : Nat) (stop : Nat := s.utf8ByteSize) : String :=
  Pos.Raw.extract s ⟨start⟩ ⟨stop⟩

variable {ρ : Type} {σ : Slice → Type}

section
variable [∀ s, Std.Iterator (σ s) Id (Slice.Pattern.SearchStep s)] [∀ s, Std.IteratorLoop (σ s) Id Id]

/-- The start of the first match. -/
def offset? (s : String) (pattern : ρ) [Slice.Pattern.ToForwardSearcher pattern σ] : Option Nat :=
  (s.find? pattern).map (·.offset.byteIdx)

/-- The parts between the matches. -/
def pieces (s : String) (pattern : ρ) [Slice.Pattern.ToForwardSearcher pattern σ] : Array String :=
  (s.split pattern).toArray.map (·.toString)
end

/-- The starts of the matches of a text. -/
def offsets (s pattern : String) : Array Nat := Id.run do
  let mut at' := 0
  let mut found := #[]
  for piece in (s.pieces pattern).pop do
    at' := at' + piece.utf8ByteSize
    found := found.push at'
    at' := at' + pattern.utf8ByteSize
  return found

/-- How often a text occurs. -/
def count (s pattern : String) : Nat := (s.offsets pattern).size

/-- The start of the last match of a text. -/
def lastOffset? (s pattern : String) : Option Nat := (s.offsets pattern).back?

/-- Replace the first match alone. -/
def replaceFirst (s pattern replacement : String) : String :=
  match s.offset? pattern with
  | some start => s.cut 0 start ++ replacement ++ s.cut (start + pattern.utf8ByteSize)
  | none => s

/-- The parts before and after the first match. -/
def splitOnce? (s pattern : String) : Option (String × String) :=
  (s.offset? pattern).map fun start => (s.cut 0 start, s.cut (start + pattern.utf8ByteSize))

/-- The parts before and after the last match. -/
def splitLast? (s pattern : String) : Option (String × String) :=
  (s.lastOffset? pattern).map fun start => (s.cut 0 start, s.cut (start + pattern.utf8ByteSize))

/-- The rest after a prefix. -/
def after? (s pre : String) : Option String := (s.dropPrefix? pre).map (·.toString)

/-- The rest before a suffix. -/
def before? (s post : String) : Option String := (s.dropSuffix? post).map (·.toString)

/-- The lines without their ends. A line feed at the end begins no line. -/
def textLines (s : String) : Array String :=
  let lines := s.pieces "\n"
  let lines := if lines.back? == some "" then lines.pop else lines
  lines.map fun line => (line.before? "\r").getD line

def trimmed (s : String) : String := s.trimAscii.toString
def trimmedStart (s : String) : String := s.trimAsciiStart.toString
def trimmedEnd (s : String) : String := s.trimAsciiEnd.toString

/-- The parts between white space. -/
def words (s : String) : Array String := (s.pieces Char.isWhitespace).filter (· != "")

def characters (s : String) : Array Char := s.toList.toArray

/-- Each character with its place. -/
def charOffsets (s : String) : Array (Nat × Char) := Id.run do
  let mut at' := 0
  let mut found := #[]
  for c in s.toList do
    found := found.push (at', c)
    at' := at' + c.utf8Size
  return found

def times (s : String) (n : Nat) : String := String.join (List.replicate n s)

end String

/-- Spaces after the text, for `width` characters in all. -/
def String.wide (s : String) (width : Nat) : String := s.pushn ' ' (width - s.length)

/-- The decimal digits after zeros, `width` in all. -/
def Nat.padded (n width : Nat) : String :=
  let digits := toString n
  "".pushn '0' (width - digits.length) ++ digits

/-- A number that is not negative, with `n` digits after the point. -/
def Float.decimals (x : Float) (n : Nat) : String :=
  let digits := (x * (10 ^ n : Nat).toFloat).round.toUInt64.toNat
  if n == 0 then s!"{digits}" else s!"{digits / 10 ^ n}.{(digits % 10 ^ n).padded n}"

namespace Array

/-- Each item after its index. -/
def enumerated (xs : Array α) : Array (Nat × α) := xs.zipIdx.map fun (x, i) => (i, x)

def joined (xs : Array String) (separator : String) : String := separator.intercalate xs.toList

instance [Ord α] [Ord β] : Ord (α × β) := lexOrd

/-- In ascending order. -/
def sorted [Ord α] (xs : Array α) : Array α := (xs.toList.mergeSort fun a b => (compare a b).isLE).toArray

def dropWhile (p : α → Bool) (xs : Array α) : Array α := (xs.toList.dropWhile p).toArray

/-- The items without the repetitions of a neighbour. -/
def deduplicated [BEq α] (xs : Array α) : Array α :=
  xs.foldl (init := #[]) fun out x => if out.back? == some x then out else out.push x

/-- The neighbours, `n` at a time. -/
def windows (xs : Array α) (n : Nat) : Array (Array α) :=
  (Array.range (xs.size + 1 - n)).map fun i => xs.extract i (i + n)

/-- The items in groups of `n`, of which the last can be shorter. -/
def chunks (xs : Array α) (n : Nat) : Array (Array α) :=
  (Array.range ((xs.size + n - 1) / n)).map fun i => xs.extract (i * n) (i * n + n)

end Array
