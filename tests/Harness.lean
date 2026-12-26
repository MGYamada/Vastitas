import Lean

/-! The test program of the compiler. `@[test]` registers a declaration of type
`IO Unit`, and `all_tests%` gives the registered tests to `Harness.main`. Each
test runs on a thread of its own and fails with an exception. The tests of one
file run side by side in one process. -/
namespace Vastitas.Test.Harness

open Lean Elab

/-- A registered test, without what it does. -/
structure Entry where
  declaration : Name
  /-- Why the test runs only on request. -/
  ignored : Option String
  /-- The seconds after which the test program gives up. -/
  limit : Nat

initialize tests : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := (·.foldl (init := #[]) (· ++ ·)) }

/-- `@[test]`, with `ignore "reason"` for a test that needs more than the build
and `limit seconds` for one that takes longer than ten minutes. -/
syntax (name := testAttribute) "test" (&" ignore " str)? (&" limit " num)? : attr

initialize registerBuiltinAttribute {
  name := `testAttribute
  descr := "a test"
  add := fun declaration stx kind => do
    unless kind == .global do throwError "a test cannot be local"
    let `(attr| test $[ignore $reason]? $[limit $limit]?) := stx | throwUnsupportedSyntax
    let type := (← getConstInfo declaration).type
    unless type == mkApp (mkConst ``IO) (mkConst ``Unit) do throwError "a test has the type `IO Unit`"
    modifyEnv (tests.addEntry · ⟨declaration, reason.map (·.getString), (limit.map (·.getNat)).getD 600⟩) }

structure Case where
  file : String
  name : String
  ignored : Option String
  limit : Nat
  run : IO Unit

/-- The tests of the imported modules. -/
elab "all_tests%" : term => do
  let env ← getEnv
  let cases ← (tests.getState env).mapM fun entry => do
    let .str _ name := entry.declaration | throwError "unnamed test"
    let some index := env.getModuleIdxFor? entry.declaration | throwError "a test of this file"
    let file := env.header.moduleNames[index]!.getString!
    `(Case.mk $(quote file) $(quote name) $(quote entry.ignored) $(quote entry.limit)
        $(mkIdent (rootNamespace ++ entry.declaration)))
  Term.elabTerm (← `((#[$cases,*] : Array Case))) none

/-! ## Assertions -/

/-- The text of a value in the message of a failed comparison. -/
class Shown (α : Type) where
  shown : α → String

instance (priority := low) : Shown α := ⟨fun _ => "a value without a text"⟩
instance [Repr α] : Shown α := ⟨fun value => (repr value).pretty⟩
instance (priority := high) : Shown ByteArray :=
  ⟨fun bytes => ((String.fromUTF8? bytes).map (·.quote)).getD s!"{bytes.size} bytes {bytes.extract 0 64}"⟩

def fail (place message : String) : IO α := throw <| IO.userError s!"{place}: {message}"

private def note (message : Option (Unit → String)) : String := (message.map fun text => s!"\n  {text ()}").getD ""

def equal [BEq α] [Shown α] (place text : String) (actual expected : α)
    (message : Option (Unit → String) := none) : IO Unit :=
  unless actual == expected do
    fail place s!"{text}\n  left:  {Shown.shown actual}\n  right: {Shown.shown expected}{note message}"

def differ [BEq α] [Shown α] (place text : String) (actual other : α)
    (message : Option (Unit → String) := none) : IO Unit := do
  if actual == other then fail place s!"{text}\n  both:  {Shown.shown actual}{note message}"

/-- `expect! condition` fails unless the condition holds, and shows both sides
of an equation and the value of an inequation. `expect! condition, message` adds
a message. -/
syntax (name := expectTerm) "expect! " term (", " term)? : term

/-- The place of a term, and its text. A nested action is lifted out of the
term before its elaboration, so the text comes from the file. -/
private def located (stx : Syntax) : TermElabM (String × String) := do
  let map ← getFileMap
  let start := stx.getPos?.getD 0
  let file := ((s!"/{← getFileName}".splitOn "/tests/").getLast?).getD ""
  let text := String.Pos.Raw.extract map.source start (stx.getTailPos?.getD start)
  return (s!"tests/{file}:{(map.toPosition start).line}", text.trimAscii.toString)

@[term_elab expectTerm] def elabExpect : Term.TermElab := fun stx type => do
  let (place,text) ← located stx
  match stx with
  | `(expect! $left == $right) =>
    Term.elabTerm (← `(equal $(quote place) $(quote text) $left $right)) type
  | `(expect! $left == $right, $message) =>
    Term.elabTerm (← `(equal $(quote place) $(quote text) $left $right (some fun () => $message))) type
  | `(expect! $left != $right) =>
    Term.elabTerm (← `(differ $(quote place) $(quote text) $left $right)) type
  | `(expect! $left != $right, $message) =>
    Term.elabTerm (← `(differ $(quote place) $(quote text) $left $right (some fun () => $message))) type
  | `(expect! $condition) =>
    Term.elabTerm (← `((do unless $condition do fail $(quote place) $(quote text) : IO Unit))) type
  | `(expect! $condition, $message) =>
    Term.elabTerm (← `((do unless $condition do
      fail $(quote place) ($(quote text) ++ "\n  " ++ $message) : IO Unit))) type
  | _ => throwUnsupportedSyntax

/-- The message of the exception that an action must throw. -/
def errorOf [Shown α] (action : IO α) : IO String := do
  match ← action.toBaseIO with
  | .ok value => throw <| IO.userError s!"expected an error, got {Shown.shown value}"
  | .error e => return toString e

/-! ## What a test leaves -/

private initialize leftovers : IO.Ref (Array (UInt64 × IO Unit)) ← IO.mkRef #[]

/-- Do `action` when the test that runs on this thread has ended. -/
def atEnd (action : IO Unit) : IO Unit := do
  let thread ← IO.getTID
  leftovers.modify (·.push (thread, action))

private def cleanUp (thread : Option UInt64) : IO Unit := do
  let actions ← leftovers.modifyGet (·.partition fun (owner, _) => thread.all (· == owner))
  for (_, action) in actions do action

private def Case.perform (c : Case) : IO Unit := do
  try c.run finally cleanUp (← IO.getTID)

/-! ## The program -/

structure Options where
  filters : Array String := #[]
  files : Array String := #[]
  exact : Bool := false
  ignored : Bool := false
  includeIgnored : Bool := false
  list : Bool := false
  threads : Option Nat := none

private def usage := "usage: lake test -- [NAME]... [--file FILE]... [--exact] [--ignored | --include-ignored] [--list] [--test-threads N]

Runs the tests whose name contains a NAME, or is one with --exact. A FILE is a
file of tests/ without its extension. --ignored runs only the tests that need a
request, and --include-ignored runs them too."

private def Options.read : List String → Options → Except String Options
  | [], o => return o
  | "--file" :: file :: rest, o => read rest { o with files := o.files.push file }
  | "--exact" :: rest, o => read rest { o with exact := true }
  | "--ignored" :: rest, o => read rest { o with ignored := true }
  | "--include-ignored" :: rest, o => read rest { o with includeIgnored := true }
  | "--list" :: rest, o => read rest { o with list := true }
  | "--test-threads" :: count :: rest, o => do
    let some count := count.toNat?.filter (· > 0) | throw usage
    read rest { o with threads := some count }
  | argument :: rest, o => do
    if argument.startsWith "-" then throw usage
    read rest { o with filters := o.filters.push argument }

private def Options.selects (o : Options) (c : Case) : Bool :=
  (o.files.isEmpty || o.files.contains c.file) &&
    (o.filters.isEmpty || o.filters.any fun filter => if o.exact then c.name == filter else c.name.contains filter)

private def Options.runs (o : Options) (c : Case) : Bool :=
  o.includeIgnored || o.ignored == c.ignored.isSome

private def processors : IO Nat := do
  let output ← IO.Process.output { cmd := "getconf", args := #["_NPROCESSORS_ONLN"] }
  return output.stdout.trimAscii.toString.toNat?.getD 1

private structure Running where
  case : Case
  start : Nat
  task : Task (Except IO.Error Unit)

private def seconds (ms : Nat) : String := s!"{ms / 1000}.{((toString (1000 + ms % 1000)).drop 1).toString} s"

/-- Kill every process that this one started, directly or through another. -/
private def killDescendants : IO Unit := do
  let output ← IO.Process.output { cmd := "ps", args := #["-axo", "pid=,ppid="] }
  let processes := (output.stdout.splitOn "\n").filterMap fun line =>
    match (line.splitOn " ").filterMap String.toNat? with
    | [pid, parent] => some (pid, parent)
    | _ => none
  let mut found : List Nat := [(← IO.Process.getPID).toNat]
  let mut killed : List Nat := []
  while !found.isEmpty do
    found := (processes.filter fun (_, parent) => found.contains parent).map (·.1)
    killed := killed ++ found
  unless killed.isEmpty do
    discard <| IO.Process.output { cmd := "kill", args := #["-KILL"] ++ (killed.map toString).toArray }

/-- Run the tests of one file. A test beyond its limit ends the program, since
its thread cannot be stopped. -/
private def runFile (o : Options) (file : String) (cases : Array Case) : IO Bool := do
  let selected := cases.filter o.runs
  IO.println s!"\nrunning {selected.size} tests of {file}"
  let threads ← (o.threads.map pure).getD processors
  let started ← IO.monoMsNow
  let mut queue := selected.toList
  let mut running : Array Running := #[]
  let mut failures := #[]
  while !queue.isEmpty || !running.isEmpty do
    while running.size < threads do
      let case :: rest := queue | break
      queue := rest
      running := running.push ⟨case, ← IO.monoMsNow, ← IO.asTask case.perform .dedicated⟩
    let mut still := #[]
    for test in running do
      let elapsed := (← IO.monoMsNow) - test.start
      if ← IO.hasFinished test.task then
        let verdict ← match test.task.get with
          | .ok () => pure "ok"
          | .error e => do
            failures := failures.push (test.case.name, toString e)
            pure "FAILED"
        IO.println s!"test {test.case.name} ... {verdict} ({seconds elapsed})"
        (← IO.getStdout).flush
      else if elapsed > 1000 * test.case.limit then
        IO.println s!"test {test.case.name} ... FAILED: still running after {test.case.limit} s"
        (← IO.getStdout).flush
        try killDescendants finally discard (cleanUp none).toBaseIO
        IO.Process.exit 1
      else still := still.push test
    running := still
    IO.sleep 2
  cleanUp none
  for (name,message) in failures do IO.println s!"\n---- {file}::{name}\n{message}"
  let verdict := if failures.isEmpty then "ok" else "FAILED"
  IO.println s!"\ntest result: {verdict}. {selected.size - failures.size} passed; {failures.size} failed; {cases.size - selected.size} ignored; {seconds ((← IO.monoMsNow) - started)}"
  return failures.isEmpty

/-- The files of `tests/` that register a test and that the program does not
contain. -/
private def missing (cases : Array Case) : IO (Array String) := do
  let mut files := #[]
  for entry in ← System.FilePath.readDir "tests" do
    if entry.path.extension != some "lean" then continue
    let some file := entry.path.fileStem | continue
    if cases.any (·.file == file) then continue
    if ((← IO.FS.readFile entry.path).splitOn "\n@[test").length > 1 then files := files.push entry.fileName
  return files

/-- Run the selected tests, each file in a process of its own. Each `--file`, and
each name with `--exact`, must run a test. A test that the options about ignored
tests leave out does not count. -/
def main (cases : Array Case) (arguments : List String) : IO UInt32 := do
  let o ← match Options.read arguments {} with
    | .ok o => pure o
    | .error message => do IO.eprintln message; return 2
  for file in ← missing cases do IO.eprintln s!"tests/Main.lean does not import {file}"; return 2
  let selected := cases.filter fun c => o.selects c && (o.list || o.runs c)
  let files := selected.foldl (init := #[]) fun files c =>
    if files.contains c.file then files else files.push c.file
  for name in o.files do
    unless files.contains name do IO.eprintln s!"no test to run in the file {name}"; return 2
  if selected.isEmpty then IO.eprintln "no test to run has such a name"; return 2
  if o.exact then
    for name in o.filters do
      unless selected.any (·.name == name) do IO.eprintln s!"no test {name} to run"; return 2
  if o.list then
    for c in selected do
      IO.println s!"{c.file}::{c.name}{(c.ignored.map (s!" (ignored: {·})")).getD ""}"
    return 0
  if h : files.size = 1 then
    return if ← runFile o files[0] (cases.filter fun c => c.file == files[0] && o.selects c) then 0 else 1
  let mut failed := #[]
  for file in files do
    let filters := if o.exact then o.filters.filter fun name => selected.any fun c => c.file == file && c.name == name
      else o.filters.filter fun name => selected.any fun c => c.file == file && c.name.contains name
    let flags := (if o.exact then #["--exact"] else #[]) ++ (if o.ignored then #["--ignored"] else #[]) ++
      (if o.includeIgnored then #["--include-ignored"] else #[]) ++
      (o.threads.map fun n => #["--test-threads", toString n]).getD #[]
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString, args := #["--file", file] ++ flags ++ filters }
    if (← child.wait) != 0 then failed := failed.push file
  if failed.isEmpty then return 0
  IO.println s!"\nfailed: {", ".intercalate failed.toList}"
  return 1

end Vastitas.Test.Harness
