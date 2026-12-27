import cli.Files
import cli.Frontend.TokenTree

/-! The one table of the files that a compilation reads. Byte offsets give
each file its own interval of the unit. Lines and columns stay local to the
file, so that the kernel returns its spans without knowing a path. -/
namespace Vastitas.Frontend

open Host (shown shownText)

/-- A path on the disk. A `Path` is one of the source language. -/
abbrev FilePath := Host.Path

/-- Source whose bodies are checked with access to pre-expansion tokens. -/
structure Surface where
  owner : String
  path : Array String
  tokens : Array Macro.Entry

/-- The request names a file by its `path`: as the command spells it, or by
the label of its package and its place in the package. A request therefore
does not depend on where the packages lie. -/
structure File extends Source where
  /-- The path that diagnostics show. -/
  location : FilePath
  canonical : FilePath
  id : Host.FileId
  /-- The places of the geometry roles of a manifest. -/
  roles : Array (String × Span) := #[]
  surface : Option Surface := none
  /-- Generated module table and manifest of a flat unit with dependencies.
  These have no filesystem identity and are never installation inputs. -/
  synthetic : Bool := false
  deriving Inhabited

def File.protected (f : File) : Host.Files.Protected :=
  { canonical := f.canonical, id := f.id, path := f.location, kind := "input file" }

structure Inputs where
  files : Array File := #[]
  /-- The bytes of all files. -/
  bytes : Nat := 0
  deriving Inhabited

namespace Inputs

def canonical (path : FilePath) : IO FilePath :=
  Host.context (Host.realpath path) fun _ => s!"E_INPUT: cannot read {shown path}"

/-- Read one more file. The limits hold for the whole compilation. An input
that is the output, which the compiler replaces, is refused at once. -/
def add (inputs : Inputs) (output : Option Host.Files.Identity) (location canonical : FilePath)
    (label : FilePath := location) : IO Inputs := do
  let { files, bytes } := inputs
  let (data, id) ← Host.Files.readBounded location canonical (.source files.size bytes)
  let text ← match Host.decode data with
    | .ok text => pure text
    | .error e => Host.fail s!"E_INPUT: cannot read {shown location}: {e}"
  -- Each earlier file owns one more byte, which separates the spans.
  let file := { path := label, text, offset := bytes + files.size, location, canonical, id }
  if let some output := output then Host.Files.protect output #[file.protected]
  return { files := files.push file, bytes := bytes + data.size }

/-- Whether a path has a name with the extension of a source file. Separators
and `.` after the name do not count, as in the name of a manifest (#1180). -/
def named (path : FilePath) : Bool :=
  let name := Host.fileName path
  name.size > 5 && name.extract (name.size - 5) name.size == ".vast".toUTF8

def last (inputs : Inputs) : File := inputs.files.back!

def setLast (inputs : Inputs) (change : File → File) : Inputs :=
  { inputs with files := inputs.files.modify (inputs.files.size - 1) change }

/-- The file whose interval holds an offset of the unit. -/
def fileAt (inputs : Inputs) (offset : Nat) : File :=
  (inputs.files.findRev? (·.offset ≤ offset)).getD default

/-- One line. The message can name a package as its manifest does, so that it
is shown like the path. -/
def diagnostic (inputs : Inputs) (e : Diagnostic) : String :=
  let file := inputs.fileAt e.span.start
  let message := s!"{e.code}: {shownText e.message}"
  -- A whole-request error has no user source location in the generated
  -- manifest or module table. Never direct the user to a virtual path.
  if file.synthetic then message
  else s!"{shown file.location}:{e.span.line}:{e.span.column}: {message}"

def refuse (inputs : Inputs) (e : Diagnostic) : IO α := Host.fail (inputs.diagnostic e)

def accept (inputs : Inputs) (result : Except Diagnostic α) : IO α :=
  match result with
  | .ok a => return a
  | .error e => inputs.refuse e

end Inputs
end Vastitas.Frontend
