import cli.Verification.Pieces

/-! The definitions of the long physical texts, each with a proof of its size
in bytes. Equal pieces are defined once. A source text without a trigger also
carries the proof that its scan finds nothing. -/
namespace Vastitas.Host.Verification

/-- A text of at most this many characters is a literal in the module that
uses it. -/
def inlineTextChars := 1024

def scanner := "VastitasOracle.CertificatePublicSource"

/-- The physical texts with proofs of their sizes, each with the name of its
binding. -/
structure Bindings where
  order : Array (String × String) := #[]
  names : Std.HashMap String String := {}

def Bindings.insert (b : Bindings) (text name : String) : Bindings :=
  if b.names.contains text then b
  else { order := b.order.push (text,name), names := b.names.insert text name }

private structure Part where
  name : String
  sized : String
  size : Nat
  ends : Ends
  deriving Inhabited

private def define (scanning : Bool) (size : Nat) (ends : Ends) (term : String) (index : Nat) :
    Part × Array String :=
  let name := s!"part{index}"
  let (kind,sized) := if scanning then (s!"CheckedSizedText {size} {ends.literals}", name ++ ".sized")
    else (s!"\{s : String // s.utf8ByteSize = {size}}", name)
  (⟨name,sized,size,ends⟩, #[s!"def {name} : {kind} := {term}"])

private def leaf (scanning : Bool) (text : String) (index : Nat) : Part × Array String :=
  let arguments := s!"{leanString text} {packedChars text} (by with_unfolding_all rfl)"
  define scanning text.utf8ByteSize (Ends.of text) (index := index) <|
    if scanning then s!"checkedSizedLiteral {arguments} (by decide)" else s!"sizedLiteral {arguments}"

private def join (scanning : Bool) (index : Nat) (a b : Part) : Part × Array String :=
  define scanning (a.size + b.size) (a.ends.append b.ends) (index := index) <|
    if scanning then s!"appendCheckedSizedText {a.name} {b.name} (by decide)"
    else s!"appendSizedText {a.sized} {b.sized}"

private def sizedTexts := "def sizedLiteral (s : String) (cs : List Char) (spelling : s = String.ofList cs) :
    {t : String // t.utf8ByteSize = (cs.map Char.utf8Size).sum} := ⟨s, by
  subst s
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [← List.singleton_append, String.ofList_append, String.utf8ByteSize_append,
      ← String.singleton_eq_ofList, String.utf8ByteSize_singleton, ih]
    rfl⟩

def appendSizedText {m n : Nat}
    (a : {s : String // s.utf8ByteSize = m}) (b : {s : String // s.utf8ByteSize = n}) :
    {s : String // s.utf8ByteSize = m + n} :=
  ⟨a.val ++ b.val, by rw [String.utf8ByteSize_append, a.property, b.property]⟩"

private def checkedTexts := s!"structure CheckedSizedText (n : Nat) (first last : List Char) where
  sized : \{s : String // s.utf8ByteSize = n}
  checked : {scanner}.Checked sized.val first last

def checkedSizedLiteral (s : String) (cs : List Char) (spelling : s = String.ofList cs)
    (scanned : {scanner}.clear cs = true) :
    CheckedSizedText (cs.map Char.utf8Size).sum (cs.take 8) (cs.reverse.take 8) :=
  ⟨sizedLiteral s cs spelling, {scanner}.leaf spelling scanned⟩

def appendCheckedSizedText \{m n : Nat} \{af al bf bl : List Char}
    (a : CheckedSizedText m af al) (b : CheckedSizedText n bf bl)
    (boundary : {scanner}.clear (al.reverse ++ bf) = true) :
    CheckedSizedText (m + n) ((af ++ bf).take 8) ((bl ++ al).take 8) :=
  ⟨appendSizedText a.sized b.sized, {scanner}.append a.checked b.checked boundary⟩"

/-- Define one text and the theorem of its scan, which has the number `scan`. -/
private def bind (binding : String) (scan : Option Nat) (text : String) : Build Part Unit := do
  let root ← sizedNodes
    (fun piece => do let i ← Build.leaf (leaf scan.isSome piece) piece; Build.flush; return i)
    (fun a b => do let i ← Build.join (join scan.isSome) a b; Build.flush; return i) text
  -- An empty text has no binding.
  let some root := root | return
  let part := (← get).parts[root]!
  Build.line s!"def {binding} := {part.sized}"
  if let some ordinal := scan then
    Build.line (s!"theorem sourceQuiet{ordinal} : AssemblyText.mayHaveExactHeaders {binding}.val = " ++
      s!"false := {scanner}.noExactHeaders {part.name}.checked")
  Build.flush

/-- The bodies of the modules that define the bound texts, in the order of
their dependencies. `scans` numbers the source texts whose scans the pieces
prove. These come first: a piece that a manifest shares keeps its proof. -/
def textModules (texts : Bindings) (scans : Std.HashMap String Nat) : Array String :=
  let (scanned,others) := texts.order.partition fun (text,_) => scans.contains text
  let build : Build Part Unit := do
    for (text,binding) in scanned ++ others do bind binding scans[text]? text
    Build.flush (last := true)
  let start := #[unpackChars, sizedTexts] ++ if scanned.isEmpty then #[] else #[checkedTexts]
  if texts.order.isEmpty then #[] else
  (build.run { lines := start }).2.batches.map (lines ·.2)

end Vastitas.Host.Verification
