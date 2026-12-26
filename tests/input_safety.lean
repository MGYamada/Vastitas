import tests.common

/-! Reject blocking/special inputs and bounded expansion before invoking Lean. -/
namespace Vastitas.Test.InputSafety

open Lean (Json toJson)
open System (FilePath)

/-- A file name that a terminal would obey (#718): clear the screen, ring the
bell, start a forged diagnostic line, the one-character control sequence
introducer, a tab and a right-to-left override. Files under such names are
created in the scratch directory of a test only. -/
def HOSTILE : String := "x\x1b[2J\x07\nE_FORGED: \u009b2J\t\u202e"

/-- `HOSTILE` as a TOML basic string spells it. -/
def SPELLED : String := "x\\u001b[2J\\u0007\\nE_FORGED: \\u009b2J\\t\\u202e"

/-- `HOSTILE` as the compiler shows it. -/
def NAMED : String := "x<U+001B>[2J<U+0007><U+000A>E_FORGED: <U+009B>2J<U+0009><U+202E>"

def bounded (command : Command) : IO Output := command.output (some 30)

def reject (s : Scratch) (args : Array String) (expected : String) : IO String := do
  let output ← bounded
      ((← cli).within s.path |>.args args |>.env "VASTITAS_KERNEL" (s.path / "absent backend"))
  let error ← expectDiagnostic output expected
  expect! !error.contains "E_BACKEND", s!"validation reached the backend: {error}"
  return error

@[test] def namespace_references_in_a_large_source_comment_do_not_spend_the_resolution_budget : IO Unit := do
  let s ← Scratch.empty "root source namespace budget"
  let text := s!"//{"::".times 4000001}\nfn main() -> Int \{ 42 }"
  discard <| s.write "main.vast" text
  success (← (← s.cli).args #["check", "main.vast"] |>.output)

@[test] def blocking_and_device_sources_are_rejected_without_reading : IO Unit := do
  let s ← Scratch.empty "special inputs"
  fifo (s.path / "pipe.vast")
  symlink "/dev/zero" (s.path / "device.vast")
  IO.FS.createDir (s.path / "directory.vast")
  for path in #["pipe.vast", "device.vast", "directory.vast"] do
    discard <| reject s #["check", path] "E_INPUT: input must be a regular file"
  discard <| s.write "main.vast" "fn main() -> Int { 0 }"
  discard <| reject s #["check", "main.vast", "--lib", "pipe.vast"]
      "E_INPUT: input must be a regular file"
  fifo (s.path / "Vastitas.toml")
  discard <| reject s #["check", "--manifest-path", "Vastitas.toml"]
      "E_INPUT: input must be a regular file"
  IO.FS.removeFile (s.path / "Vastitas.toml")
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='special'\nversion='0.1.0'\nroot='main.vast'\n"
  discard <| s.write "main.vast" "mod pipe; fn main() -> Int { 0 }"
  discard <| reject s #["check", "--manifest-path", "Vastitas.toml"]
      "E_INPUT: input must be a regular file"

@[test] def special_outputs_and_their_symlinks_are_preserved : IO Unit := do
  let s ← Scratch.empty "special outputs"
  discard <| s.write "main.vast" "fn main() -> Int { 0 }"
  fifo (s.path / "pipe")
  symlink "pipe" (s.path / "pipe-link")
  symlink "/dev/null" (s.path / "device-link")
  symlink "missing" (s.path / "dangling-link")
  let socket := "import socket; socket.socket(socket.AF_UNIX).bind('socket')"
  success (← (Command.new "python3").within s.path |>.args #["-c", socket] |>.output)
  for path in #["pipe", "pipe-link", "device-link", "dangling-link", "socket", "/dev/null"] do
    let file := s.path / path
    let before ← fileInfo file (follow := false)
    discard <| reject s #["build", "main.vast", "-o", path]
        "E_OUTPUT: output must name a regular file"
    let after ← fileInfo file (follow := false)
    expect! before.id == after.id && before.mode == after.mode, path
  expect! (← fileInfo (s.path / "pipe")).mode &&& 0o170000 == 0o010000

@[test] def oversized_regular_input_is_rejected_before_parsing : IO Unit := do
  let s ← Scratch.empty "input size"
  emptyFile (s.path / "large.vast") (16 * 1024 * 1024 + 1)
  discard <| reject s #["check", "large.vast"] "E_LIMIT: input"

/-- #740: a source file of 11.9 MB, within the limits on inputs, makes a
request of 1.14 GB, beyond the largest request that the kernel reads. The
frontend reports the limit of the program before it starts the kernel,
and it never holds the request. Ignored because the frontend still builds
the whole program and counts its request: about 3 GB of memory and 30
seconds in a debug build. `cli/Frontend/Tests.lean` checks the
bound with a small one. -/
@[test ignore "builds a request of more than 1 GiB"]
def request_bound_is_a_limit_of_the_program : IO Unit := do
  let s ← Scratch.empty "request size"
  let sum := (Array.replicate 120 "0").joined "+"
  let mut source := "fn main() -> Int {\n"
  for index in [0:47000] do
    source := source ++ s!"let x{index} = {sum};\n"
  source := source ++ "0\n}\n"
  expect! source.utf8ByteSize < 16 * 1024 * 1024
  discard <| s.write "big.vast" source
  let output ← (← cli).within s.path
      |>.args #["check", "big.vast"]
      |>.env "VASTITAS_KERNEL" (s.path / "absent backend")
      |>.output
  let error ← expectCode output "E_LIMIT"
  expect! error.contains
        "big.vast:1:1: E_LIMIT: the request of the program exceeds 1073741824 bytes",
    error
  expect! !error.contains "E_BACKEND", error

@[test] def reused_source_bytes_are_charged_for_each_logical_module : IO Unit := do
  let s ← Scratch.empty "total input size"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='large'\nversion='0.1.0'\nroot='main.vast'\n"
  discard <| s.write "main.vast" "mod a; mod b; mod c; mod d;"
  let text := s!"//{"x".times (16 * 1024 * 1024 - 2)}"
  discard <| s.write "a.vast" text
  for name in #["b.vast", "c.vast", "d.vast"] do
    symlink "a.vast" (s.path / name)
  let error ← reject s #["check", "--manifest-path", "Vastitas.toml"] "E_LIMIT"
  expect! error.contains "64 MiB compilation input budget", error

@[test] def symlink_module_fanout_is_bounded_across_the_package_closure : IO Unit := do
  let s ← Scratch.empty "module fanout"
  discard <| s.write "Vastitas.toml"
      "[package]\nedition = \"2026\"\nname='fanout'\nversion='0.1.0'\nroot='L0/mod.vast'\n"
  for depth in [0:14] do
    discard <| s.write s!"L{depth}/mod.vast" (if depth == 13 then "" else "mod a; mod b;")
    if depth < 13 then
      for name in #["a", "b"] do
        symlink (s!"../L{depth + 1}" : FilePath) (s.path / s!"L{depth}/{name}")
  discard <| reject s #["check", "--manifest-path", "Vastitas.toml"]
      "E_LIMIT: package closure exceeds 4096 logical modules"

-- #557: the 8,192-input-file bound is exact and is enforced before the backend.
@[test] def input_file_count_is_bounded_before_the_backend : IO Unit := do
  let s ← Scratch.empty "input count"
  discard <| s.write "main.vast" "fn main() -> Int { 42 }"
  for index in [0:8192] do
    discard <| s.write s!"libs/l{index}.vast" ""
  let arguments := fun (libraries : Nat) => Id.run do
    let mut arguments := #["check", "main.vast"]
    for index in [0:libraries] do
      arguments := arguments.push "--lib"
      arguments := arguments.push s!"libs/l{index}.vast"
    return arguments
  -- main.vast plus 8,191 libraries is exactly the bound.
  let accepted ← bounded ((← cli).within s.path |>.args (arguments 8191))
  success accepted
  let error ← reject s (arguments 8192) "E_LIMIT"
  expect! error.contains "compilation inputs exceed 8192 files", error

/-- A manifest chooses its root and dependency paths, and TOML escapes can
spell any character in them (#680). An `E_INPUT` error names a control
character by its code point: the path stays readable, and neither a
terminal control nor a forged line reaches stderr. -/
@[test] def manifest_paths_in_errors_carry_no_terminal_controls : IO Unit := do
  let s ← Scratch.empty "manifest controls"
  -- As TOML escapes: clear the screen, home the cursor, ring the bell, start
  -- a line, and the one-character control sequence introducer.
  let hostile := r"x\u001b[2J\u001b[H\u0007\nE_FORGED: \u009b2J"
  let named := "x<U+001B>[2J<U+001B>[H<U+0007><U+000A>E_FORGED: <U+009B>2J"
  let package := fun (name : String) (body : String) => do
    discard <| s.write s!"{name}/main.vast" "fn main() -> Int { 0 }"
    discard <| s.write s!"{name}/Vastitas.toml"
        s!"[package]\nedition = \"2026\"\nname = \"probe\"\nversion = \"0.1.0\"\n{body}\n"
  package "root" s!"root = \"{hostile}.vast\""
  package "dependency" s!"root = \"main.vast\"\n[dependencies]\ndep = \{ path = \"{hostile}\" }"
  -- A root that exists, under a name with a control character.
  package "existing" r#"root = "x\u001b[2J.txt""#
  discard <| s.write "existing/x\x1b[2J.txt" ""
  let MISSING := "E_INPUT: cannot read "
  let EXTENSION := "E_INPUT: module filename must have the .vast extension: "
  for (name, start, path) in #[
    ("root", MISSING, s!"/root/{named}.vast: No such file or directory"),
    ("dependency", MISSING, s!"/dependency/{named}/Vastitas.toml: No such file or directory"),
    ("existing", EXTENSION, "/existing/x<U+001B>[2J.txt\n")] do
    let output ← bounded
        ((← cli).within s.path
            |>.args #["check", "--manifest-path"]
            |>.arg s!"{name}/Vastitas.toml"
            |>.env "VASTITAS_KERNEL" (s.path / "absent backend"))
    let stderr ← expectCode output "E_INPUT"
    expect! stderr.startsWith start, s!"{stderr.quote}"
    expect! stderr.contains path, s!"{stderr.quote}"
    -- The scratch directory's own name, spaces included, is not rewritten.
    let scratch ← s.path.fileName.must
    expect! stderr.contains scratch, s!"{stderr.quote}"
    -- The only control byte or character is the newline that ends the line.
    let controls := output.stderr.data.filter fun byte => byte < 32 || byte == 127
    expect! controls == #[10], s!"{stderr.quote}"
    expect! output.stderr.data.back? == some 10, s!"{stderr.quote}"
    expect! (stderr.characters.filter (·.isControl)).size == 1

/-- What a stream of the compiler must hold: all of its text, or its start,
its number of lines and parts that it contains. -/
structure Expected where
  start : String
  whole : Bool
  lines : Nat
  parts : Array String := #[]

def whole (text : String) : Expected := { start := text, whole := true, lines := text.textLines.size }

def start (text : String) (lines : Nat) : Expected := { start := text, whole := false, lines }

def Expected.also (expected : Expected) (part : String) : Expected :=
  { expected with parts := expected.parts.push part }

/-- How `stream` differs. Whatever is expected, the line feeds that end
the lines of `stream` must be its only control characters, and it
must hold no right-to-left override. -/
def Expected.difference (expected : Expected) (stream : ByteArray) : Option String := do
  let text := Host.lossy stream
  let controls := text.toList.filter fun ch => ch.isControl && ch != '\n' || ch == '\u202e'
  if !controls.isEmpty then
    return s!"the characters {(String.ofList controls).quote} in {text.quote}"
  if !(text.isEmpty || text.endsWith '\n') then
    return s!"an open last line in {text.quote}"
  let missing := expected.parts.find? (!text.contains ·)
  if expected.whole && text != expected.start || !text.startsWith expected.start ||
      text.textLines.size != expected.lines || missing.isSome then
    return s!"expected {expected.start.quote} with {expected.parts} in {expected.lines} lines, found {text.quote}"
  none

/-- The failed cases of a test. One run reports all of them, so a run without
the fix shows that every case depends on it. -/
structure Cases where
  failures : IO.Ref (Array String)

namespace Cases

def new : IO Cases := return ⟨← IO.mkRef #[]⟩

private def report (cases : Cases) (name : String) (problem : Option String) : IO Unit := do
  if let some problem := problem then cases.failures.modify (·.push s!"{name}: {problem}")

/-- The command must fail with `code` as its first diagnostic code and
with `expected` as its stderr. -/
def rejected (cases : Cases) (name : String) (output : Output) (code : String) (expected : Expected) :
    IO Unit :=
  cases.report name <|
    if output.success then some "the command succeeded"
    else if (diagnosticCodes output.err)[0]? != some code then
      some s!"expected {code} first in {output.err.quote}"
    else expected.difference output.stderr

/-- The command must succeed with `expected` as its stdout and nothing on
stderr. -/
def accepted (cases : Cases) (name : String) (output : Output) (expected : Expected) : IO Unit :=
  cases.report name <|
    if !output.success || !output.stderr.isEmpty then
      some s!"the command failed or wrote {output.err.quote}"
    else expected.difference output.stdout

def finish (cases : Cases) : IO Unit := do
  let failures ← cases.failures.get
  expect! failures.isEmpty, s!"{failures.size} failed cases:\n{failures.joined "\n"}"

end Cases

/-- The canonical path of the scratch directory, as diagnostics print it. -/
def canonical (s : Scratch) : IO String := return (← IO.FS.realPath s.path).toString

/-- Checks the package in directory `package` of the scratch directory. No
backend is reachable: the rejection comes from the driver. -/
def manifestMode (s : Scratch) (package : String) : IO Output := do
  bounded
      ((← s.command "check" s!"{package}/Vastitas.toml").env "VASTITAS_KERNEL"
          (s.path / "absent backend"))

/-- A TOML error quotes the offending line of the manifest, and its message can
quote a key that TOML escapes spell (#718). Both name a control character
by its code point. The carets stay under the place that toml marks: they
move right by what the names ahead of it add and widen by what the names
in it add. -/
@[test] def manifest_text_in_toml_errors_carries_no_terminal_controls : IO Unit := do
  let s ← Scratch.empty "toml controls"
  let root ← canonical s
  let cases ← Cases.new
  let HEAD := "[package]\nname = \"probe\"\nversion = \"0.1.0\"\n"
  for (name, manifest, expected) in #[(
      -- Raw controls in a comment. toml marks the first of them.
      "comment",
      s!"{HEAD}root = \"main.vast\" # \x1b[2J\x1b[H\n",
      "TOML parse error at line 4, column 22\n" ++
        "  |\n" ++
        "4 | root = \"main.vast\" # <U+001B>[2J<U+001B>[H\n" ++
        "  |                      ^^^^^^^^\n" ++
        "expected newline, `#`\n"
    ), (
      -- A tab and a right-to-left override ahead of the place, which
      -- is the `x`.
      "ahead",
      s!"{HEAD}\troot = \"a\u202eb.vast\" x\n",
      "TOML parse error at line 4, column 20\n" ++
        "  |\n" ++
        "4 | <U+0009>root = \"a<U+202E>b.vast\" x\n" ++
        "  |                                  ^\n" ++
        "expected newline, `#`\n"
    ), (
      -- The message quotes the key as TOML decodes it: with an escape
      -- character and a line feed that starts a forged line.
      "key",
      s!"{HEAD}root = \"main.vast\"\n\"k\\u001b[2J\\nE_FORGED: x\" = 1\n",
      "TOML parse error at line 5, column 1\n" ++
        "  |\n" ++
        "5 | \"k\\u001b[2J\\nE_FORGED: x\" = 1\n" ++
        "  | ^^^^^^^^^^^^^^^^^^^^^^^^^\n" ++
        "unknown field `k<U+001B>[2J<U+000A>E_FORGED: x`, " ++
        "expected one of `name`, `version`, `root`, `edition`\n"
    ), ("duplicate", s!"{HEAD}root = \"main.vast\"\n\"k\\u001b[2J\" = 1\n\"k\\u001b[2J\" = 2\n", "TOML parse error at line 6, column 1\n" ++
        "  |\n" ++
        "6 | \"k\\u001b[2J\" = 2\n" ++
        "  | ^\n" ++
        "duplicate key `k<U+001B>[2J` in table `package`\n"), (
      -- The carriage return of a CR LF line end is no part of the
      -- quoted line. The two lines of the message stay two lines.
      "crlf",
      "[package]\r\nname = \"probe\"\r\nversion = \r\nroot = \"main.vast\"\r\n",
      "TOML parse error at line 3, column 11\n" ++
        "  |\n" ++
        "3 | version = \n" ++
        "  |           ^\n" ++
        "invalid string\n" ++
        "expected `\"`, `'`\n"
    )] do
    discard <| s.write s!"{name}/Vastitas.toml" manifest
    -- toml ends its rendering with a line feed, and the driver ends the
    -- error with another.
    cases.rejected name (← manifestMode s name) "E_MANIFEST"
        (whole s!"{root}/{name}/Vastitas.toml: E_MANIFEST: {expected}\n")
  cases.finish

/-- A package ships its files under names of its choice and names them in its
manifest (#718). Every diagnostic for such a file names the control
characters of its path: the `FILE:LINE:COLUMN:` and `MANIFEST:` prefixes,
the paths of `E_CYCLE` and of the input and output errors, and the module
files that a message lists. -/
@[test] def package_paths_in_diagnostics_carry_no_terminal_controls : IO Unit := do
  let s ← Scratch.empty "package controls"
  let root ← canonical s
  let cases ← Cases.new
  let manifest := fun (root : String) (rest : String) =>
    s!"[package]\nedition = \"2026\"\nname = \"probe\"\nversion = \"0.1.0\"\nroot = \"{root}\"\n{rest}"
  -- The prefix of a source diagnostic, for a root file under a hostile name.
  discard <| s.write "prefix/Vastitas.toml" (manifest s!"{SPELLED}.vast" "")
  discard <| s.write s!"prefix/{HOSTILE}.vast" "fn main() -> Int { 0 } }"
  cases.rejected "prefix" (← manifestMode s "prefix") "E_PARSE"
      (start s!"{root}/prefix/{NAMED}.vast:1:24: E_PARSE: " 1)
  -- The manifest of a dependency in a hostile directory: the prefix of
  -- each `E_MANIFEST` error, and the path of a dependency cycle. `PATH`
  -- stands for the path of that manifest.
  let dependency := s!"[dependencies]\ndep = \{ path = \"{SPELLED}\" }\n"
  let DEP := "[package]\nedition = \"2026\"\nname = \"dep\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"
  for (name, body, code, expected) in #[
    ("empty-name",
     DEP.replace "dep" "",
     "E_MANIFEST",
     whole "PATH: E_MANIFEST: package name must not be empty\n"),
    ("version",
     DEP.replace "0.1.0" "1",
     "E_MANIFEST",
     start "PATH: E_MANIFEST: invalid SemVer: " 1),
    ("alias",
     s!"{DEP}[dependencies]\n\"a-b\" = \{ path = \".\" }\n",
     "E_MANIFEST",
     whole "PATH: E_MANIFEST: dependency alias must be an ASCII identifier\n"),
    ("reserved",
     s!"{DEP}[dependencies]\nmod = \{ path = \".\" }\n",
     "E_MANIFEST",
     whole "PATH: E_MANIFEST: dependency alias 'mod' is reserved\n"),
    ("syntax",
     "[package]\nname = \n",
     "E_MANIFEST",
     start "PATH: E_MANIFEST: TOML parse error at line 2, column 8\n" 7),
    ("cycle",
     s!"{DEP}[dependencies]\nback = \{ path = \".\" }\n",
     "E_CYCLE",
     whole "E_CYCLE: cyclic package dependency at PATH\n")] do
    discard <| s.write s!"{name}/Vastitas.toml" (manifest "main.vast" dependency)
    discard <| s.write s!"{name}/main.vast" "fn main() -> Int { 0 }"
    discard <| s.write s!"{name}/{HOSTILE}/Vastitas.toml" body
    discard <| s.write s!"{name}/{HOSTILE}/main.vast" ""
    let path := s!"{root}/{name}/{NAMED}/Vastitas.toml"
    let expected := { expected with start := expected.start.replace "PATH" path }
    cases.rejected name (← manifestMode s name) code expected
  -- Module files of a root in a hostile directory.
  let module := fun (name : String) => do
    discard <| s.write s!"{name}/Vastitas.toml" (manifest s!"{SPELLED}/main.vast" "")
    discard <| s.write s!"{name}/{HOSTILE}/main.vast" "mod a;\nfn main() -> Int { 0 }"
    return s!"{root}/{name}/{NAMED}"
  let directory ← module "module-cycle"
  symlink "main.vast" (s.path / s!"module-cycle/{HOSTILE}/a.vast")
  cases.rejected "module-cycle" (← manifestMode s "module-cycle") "E_CYCLE"
      (whole s!"E_CYCLE: cyclic module loading: {directory}/main.vast\n")
  let directory ← module "missing"
  cases.rejected "missing" (← manifestMode s "missing") "E_INPUT"
      (whole
          s!"{directory}/main.vast:1:1: E_INPUT: module requires {directory}/a.vast or {directory}/a/mod.vast\n")
  let directory ← module "ambiguous"
  discard <| s.write s!"ambiguous/{HOSTILE}/a.vast" ""
  discard <| s.write s!"ambiguous/{HOSTILE}/a/mod.vast" ""
  cases.rejected "ambiguous" (← manifestMode s "ambiguous") "E_INPUT"
      (whole
          s!"{directory}/main.vast:1:1: E_INPUT: ambiguous module: both {directory}/a.vast and {directory}/a/mod.vast exist\n")
  -- `A.vast` for `mod a;` is a case mismatch on a case-insensitive
  -- filesystem and a missing module on any other.
  let directory ← module "case"
  discard <| s.write s!"case/{HOSTILE}/A.vast" ""
  cases.rejected "case" (← manifestMode s "case") "E_INPUT"
      (start s!"{directory}/main.vast:1:1: E_INPUT: module " 1 |>.also s!"{directory}/a.vast")
  -- A root that is no readable source file, under a hostile name.
  for name in #["directory", "encoding", "size", "overwrite"] do
    discard <| s.write s!"{name}/Vastitas.toml" (manifest s!"{SPELLED}.vast" "")
  IO.FS.createDir (s.path / s!"directory/{HOSTILE}.vast")
  cases.rejected "directory" (← manifestMode s "directory") "E_INPUT"
      (whole s!"E_INPUT: input must be a regular file: {root}/directory/{NAMED}.vast\n")
  IO.FS.writeBinFile (s.path / s!"encoding/{HOSTILE}.vast") ("// ".toUTF8.push 0xff ++ "\n".toUTF8)
  cases.rejected "encoding" (← manifestMode s "encoding") "E_INPUT"
      (start s!"E_INPUT: cannot read {root}/encoding/{NAMED}.vast: " 1)
  emptyFile (s.path / s!"size/{HOSTILE}.vast") (16 * 1024 * 1024 + 1)
  cases.rejected "size" (← manifestMode s "size") "E_LIMIT"
      (whole
          s!"E_LIMIT: input {root}/size/{NAMED}.vast exceeds the 16 MiB file or 64 MiB compilation input budget\n")
  discard <| s.write s!"overwrite/{HOSTILE}.vast" "fn main() -> Int { 0 }"
  let output ← bounded
      ((← cli).within s.path
          |>.args #["build", "--manifest-path", "overwrite/Vastitas.toml", "-o"]
          |>.arg s!"overwrite/{HOSTILE}.vast"
          |>.env "VASTITAS_KERNEL" (s.path / "absent backend"))
  cases.rejected "overwrite" output "E_OUTPUT"
      (whole s!"E_OUTPUT: output would overwrite input file {root}/overwrite/{NAMED}.vast\n")
  cases.finish

/-- The compiler shows a path from the command line or from the environment
like a path that a package chose (#718): the same file name reaches it
through a shell glob. A native build shows the names that it reads from
the selected kernel root and from the generated program the same way. -/
@[test] def command_line_and_environment_paths_carry_no_terminal_controls : IO Unit := do
  let s ← Scratch.empty "argument controls"
  let root ← canonical s
  -- A path from the environment is printed as it was given.
  let given := s.path.toString
  let cases ← Cases.new
  let run := fun (arguments : Array String) => do
    bounded
        ((← cli).within s.path
            |>.args arguments
            |>.env "VASTITAS_KERNEL" (s.path / "absent backend"))
  let ABSENT := "No such file or directory (os error 2)"
  let source := s!"{HOSTILE}.vast"
  discard <| s.write source "fn main() -> Int { 0 } }"
  discard <| s.write "main.vast" "fn main() -> Int { 0 }"
  -- Inputs of flat mode.
  cases.rejected "input prefix" (← run #["check", source]) "E_PARSE"
      (start s!"{NAMED}.vast:1:24: E_PARSE: " 1)
  cases.rejected "input absent" (← run #["check", s!"absent {source}"]) "E_INPUT"
      (whole s!"E_INPUT: cannot read absent {NAMED}.vast: {ABSENT}\n")
  cases.rejected "input extension" (← run #["check", HOSTILE]) "E_INPUT"
      (whole s!"E_INPUT: source filename must have the .vast extension: {NAMED}\n")
  -- The name of a path ends before its last separators, as for a manifest
  -- (#1180). The operating system decides whether such a file opens.
  for end' in #["/", "/."] do
    for arguments in #[
      #["check", s!"{source}{end'}"],
      #["check", source, "--lib", s!"{source}{end'}"]] do
      let output ← run arguments
      let stderr := output.err
      expect! !stderr.contains "extension", s!"{repr arguments}: {stderr}"
      let other := arguments.map (·.replace s!".vast{end'}" end')
      let stderr := (← run other).err
      expect! stderr.contains "must have the .vast extension", stderr
  cases.rejected "input twice" (← run #["check", source, "--lib", source]) "E_INPUT"
      (whole s!"E_INPUT: source file supplied more than once: {NAMED}.vast\n")
  let directory := s!"directory {source}"
  IO.FS.createDir (s.path / directory)
  cases.rejected "input directory" (← run #["check", directory]) "E_INPUT"
      (whole s!"E_INPUT: input must be a regular file: directory {NAMED}.vast\n")
  -- Outputs.
  cases.rejected "output directory" (← run #["build", "main.vast", "-o", directory]) "E_OUTPUT"
      (whole s!"E_OUTPUT: output must name a regular file: directory {NAMED}.vast\n")
  cases.rejected "output parent absent" (← run #["build", "main.vast", "-o", s!"{HOSTILE}/out"])
      "E_OUTPUT" (whole s!"E_OUTPUT: cannot inspect parent {NAMED}: {ABSENT}\n")
  cases.rejected "output parent file" (← run #["build", "main.vast", "-o", s!"{source}/out"])
      "E_OUTPUT" (whole s!"E_OUTPUT: parent is not a directory: {NAMED}.vast\n")
  cases.rejected "output input" (← run #["build", source, "-o", source]) "E_OUTPUT"
      (whole s!"E_OUTPUT: output would overwrite input file {NAMED}.vast\n")
  -- A name longer than a file name may be: an error other than a missing file.
  let long := s!"{HOSTILE}{"a".times 300}"
  cases.rejected "output long" (← run #["build", "main.vast", "-o", long]) "E_OUTPUT"
      (start s!"E_OUTPUT: cannot inspect {NAMED}aaa" 1)
  let locked := s!"locked {HOSTILE}"
  IO.FS.createDir (s.path / locked)
  chmod (s.path / locked) "555"
  let output ← run #["build", "main.vast", "-o", s!"{locked}/out"]
  chmod (s.path / locked) "755"
  cases.rejected "output locked" output "E_OUTPUT"
      (whole
          s!"E_OUTPUT: cannot write to output directory locked {NAMED}: Permission denied (os error 13)\n")
  -- The kernel that the environment selects.
  let kernelRoot := s.path / s!"root {HOSTILE}"
  let withRoot := fun () => do
    bounded
        ((← cli).within s.path
            |>.args #["check", "main.vast"]
            |>.without "VASTITAS_KERNEL"
            |>.env "VASTITAS_KERNEL_ROOT" kernelRoot)
  cases.rejected "kernel root absent" (← withRoot ()) "E_BACKEND"
      (whole s!"E_BACKEND: cannot locate {given}/root {NAMED}: {ABSENT}\n")
  IO.FS.createDir kernelRoot
  cases.rejected "kernel not built" (← withRoot ()) "E_BACKEND"
      (whole
          s!"E_BACKEND: kernel executable {root}/root {NAMED}/.lake/build/bin/vastitas-kernel is not built\n\
             Build it with: lake -d {root}/root {NAMED} build vastitas-kernel\n")
  let withKernel := fun (kernel : FilePath) => do
    bounded ((← cli).within s.path |>.args #["check", "main.vast"] |>.env "VASTITAS_KERNEL" kernel)
  cases.rejected "kernel absent" (← withKernel (s.path / s!"kernel {HOSTILE}")) "E_BACKEND"
      (start s!"E_BACKEND: cannot start {given}/kernel {NAMED}: {ABSENT}\n" 2)
  -- A backend that reports no build identity.
  let backend := s.path / s!"backend {HOSTILE}"
  executable backend
      s!"#!/bin/sh\ncat >/dev/null\necho '\{\"version\":{currentProtocol},\"ok\":true}'\n"
  let output ← withKernel backend
  cases.rejected "kernel identity" output "E_BACKEND"
      (start s!"E_BACKEND: incompatible kernel {given}/backend {NAMED}: " 3)
  -- The LLVM driver refuses obsolete source responses without rendering
  -- untrusted text from their imports.
  let MODULE := "x\x1b[2J\x07\u009b2J\u202e"
  let identity ← parseJson (← kernelIdentity)
  let response :=
      json% {"version": $(currentProtocol),
       "ok": true,
       "kernel": $(identity),
       "lean_source": $(s!"import {MODULE}\ndef main : IO Unit := pure ()\n")}
  discard <| s.write "response.json" response.compress
  let importing := s.path / "importing backend"
  executable importing "#!/bin/sh\ncat >/dev/null\ncat \"$(dirname \"$0\")/response.json\"\n"
  let output ← bounded
      ((← cli).within s.path
          |>.args #["build", "main.vast", "-o", "program"]
          |>.env "VASTITAS_KERNEL" importing
          |>.env "VASTITAS_KERNEL_ROOT" kernelRoot)
  cases.rejected "generated import" output "E_PROTOCOL"
      (whole "E_PROTOCOL: incompatible LLVM checker response\n")
  cases.finish

/-- A kernel diagnostic names a declaration by the path that starts with its
package's name (#718). The driver names the control characters of a path
in front of a message. A package name holds only ASCII letters, digits,
`_` and `-` (#1046), so a name with control characters fails in the
loader, whose message does not repeat it. -/
@[test] def package_names_in_kernel_diagnostics_carry_no_terminal_controls : IO Unit := do
  let s ← Scratch.empty "kernel controls"
  let root ← canonical s
  let cases ← Cases.new
  -- A hostile file name with a plain package name, and the reverse: the
  -- prefix of a kernel diagnostic, and its message.
  for (name, package, file, spelled) in #[
    ("path", "probe", s!"{HOSTILE}.vast", s!"{SPELLED}.vast"),
    ("message", SPELLED, "main.vast", "main.vast")] do
    discard <| s.write s!"{name}/Vastitas.toml"
        s!"[package]\nedition = \"2026\"\nname = \"{package}\"\nversion = \"0.1.0\"\nroot = \"{spelled}\"\n"
    discard <| s.write s!"{name}/{file}"
        "fn a() -> Int { b() }\nfn b() -> Int { a() }\nfn main() -> Int { a() }"
  let check := fun (name : String) => do
    bounded
        ((← cli).within s.path
            |>.args #["check", "--manifest-path"]
            |>.arg s!"{name}/Vastitas.toml")
  cases.rejected "path" (← check "path") "E_RECURSION"
      (start s!"{root}/path/{NAMED}.vast:1:1: E_RECURSION: " 1 |>.also "`probe::a`")
  cases.rejected "message" (← check "message") "E_MANIFEST"
      (whole
          s!"{root}/message/Vastitas.toml: E_MANIFEST: package name must consist of ASCII letters, digits, '_' and '-'\n")
  cases.finish
  -- The request to the kernel names a manifest by its package's name and
  -- version, so a hostile directory does not reach it.
  discard <| s.write "wire/Vastitas.toml"
      s!"[package]\nedition = \"2026\"\nname = \"wire\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n[dependencies]\ndep = \{ path = \"{SPELLED}\" }\n"
  discard <| s.write "wire/main.vast" "fn main() -> Int { 0 }"
  discard <| s.write s!"wire/{HOSTILE}/Vastitas.toml"
      "[package]\nedition = \"2026\"\nname = \"dep\"\nversion = \"0.1.0\"\nroot = \"main.vast\"\n"
  discard <| s.write s!"wire/{HOSTILE}/main.vast" ""
  let wire ← capturedWire
      ((← cli).within s.path |>.args #["check", "--manifest-path", "wire/Vastitas.toml"])
      currentProtocol
  let packages ← wire["packages"].items
  expect! packages.any (fun (package : Json) => package["source"] == "dep@0.1.0/Vastitas.toml"),
    s!"{wire.compress}"
  -- The manifest text keeps its spelling of the directory; the labels of
  -- the files name none of it.
  let labels ← (← wire["root_source"]["files"].items).mapM (fun file => file["path"].text)
  expect! labels ==
      #[
        "wire@0.1.0/Vastitas.toml",
        "dep@0.1.0/Vastitas.toml",
        "dep@0.1.0/main.vast",
        "wire@0.1.0/main.vast"]

/-- The line that reports a checked input on stdout shows its path like a
diagnostic does (#718). -/
@[test] def status_lines_carry_no_terminal_controls : IO Unit := do
  let s ← Scratch.empty "status controls"
  let cases ← Cases.new
  let source := s!"{HOSTILE}.vast"
  discard <| s.write source "fn main() -> Int { 0 }"
  cases.accepted "checked" (← bounded ((← cli).within s.path |>.args #["check", source]))
      (whole s!"checked {NAMED}.vast\n")
  cases.finish
  -- The request to the kernel names the file as it is.
  let wire ← capturedWire ((← cli).within s.path |>.args #["check", source]) currentProtocol
  expect! wire["file"] == source

end Vastitas.Test.InputSafety
