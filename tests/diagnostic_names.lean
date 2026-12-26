import tests.common

/-! A diagnostic names a declaration as the source does: by its path
`package::module::name`, and a binder by its spelling. The kernel checks the
headers of a package program under internal symbols that encode the canonical
location of each package; no message may print one. Each test pins the
complete message text of one rejection, without its `path:line:column:`
locations. The last test pins the locations as well: a note about a method
must point at that method (#727).

A package program without edit declarations has the field
`legacy_geometry`, with which the kernel appends its compatibility profile;
a program with a grant has none. The tests say where they use a program
with the field. -/
namespace Vastitas.Test.DiagnosticNames

open Lean (Json toJson)
open System (FilePath)

def BASE : String := "pub fn choose(x, y) domain((Int, Int));
fn choose(x: Number, y: Number) -> Int { 0 }
pub grant integers : choose to addon { domain (Int, Int); }
"

def ADDON : String :=
  "pub contribution sum : base::choose { fn base::choose(x: Int, y: Int) -> Int { x + y } }"

def EVENTS : String := "borrow base::integers as edit { apply addon::sum; }"

def CALL : String := "fn main() -> Int { base::choose(40, 2) }"

def DUPLICATE : Array String :=
  #[
    "E_DUPLICATE: generic 'base::choose': duplicate normalized method signature",
    "note: candidate method for generic 'base::choose' declared here",
    "note: candidate method for generic 'base::choose' declared here"]

/-- The packages `base`, `addon` (which depends on `base`) and the root `app`
(which depends on both). `events` is the body of the assembly of `app`; an
empty one declares no assembly. -/
def packages (base : String) (addon : String) (events : String) (main : String) : IO Scratch := do
  let s ← Scratch.empty "diagnostic names"
  s.writePackage "base" base ""
  s.writePackage "addon" addon "base={path='../base'}"
  let assembly := if events.isEmpty then "" else s!"assemble base::choose \{ {events} } "
  s.writePackage "app" s!"{assembly}{main}" "base={path='../base'}\naddon={path='../addon'}"
  return s

/-- Checks `app`, which must be rejected with `code` first, and returns the
rendered diagnostics. -/
def rendered (s : Scratch) (code : String) : IO String := do
  expectCode (← s.checkManifest "app/Vastitas.toml") code

/-- Checks `app`, which must be rejected with `code` first, and returns the
lines of the message text. No line may hold an internal symbol, the scratch
directory or the encoding of that directory in an internal symbol. -/
def rejected (s : Scratch) (code : String) : IO (Array String) := do
  let text := messageText (← rendered s code)
  expect! !text.contains "ns_f_" && !text.contains "ns_b_",
    s!"an internal symbol names a declaration or a binder:\n{text}"
  for directory in #[s.path, (← IO.FS.realPath s.path)] do
    let directory := directory.toString
    expect! !text.contains directory && !text.contains (symbolEncoding directory),
      s!"a message holds the location of the scratch directory:\n{text}"
  return text.textLines.map id

@[test] def equal_methods_of_two_contributions_name_the_generic_by_its_path : IO Unit := do
  let addon :=
      s!"{ADDON} pub contribution other : base::choose \{ fn base::choose(a: Int, b: Int) -> Int \{ a * b } }"
  let events := "borrow base::integers as a { apply addon::sum; apply addon::other; }"
  expect! (← rejected (← packages BASE addon events CALL) "E_DUPLICATE") == DUPLICATE

@[test] def equal_methods_inside_one_contribution_name_the_generic_by_its_path : IO Unit := do
  let addon ← checkedReplace ADDON "{ x + y } }"
      "{ x + y } fn base::choose(a: Int, b: Int) -> Int { a * b } }"
  expect! (← rejected (← packages BASE addon EVENTS CALL) "E_DUPLICATE") == DUPLICATE

@[test] def equal_methods_of_a_contribution_and_the_defining_module_name_the_generic_by_its_path : IO Unit := do
  let base ← checkedReplace BASE "x: Number, y: Number" "x: Int, y: Int"
  expect! (← rejected (← packages base ADDON EVENTS CALL) "E_DUPLICATE") == DUPLICATE

@[test] def a_repeated_generic_parameter_is_named_as_it_is_written : IO Unit := do
  let repeated := "fn g(x, x) domain((Int, Int)); fn g(a: Int, b: Int) -> Int { a }"
  let expected := #["E_DUPLICATE: duplicate generic parameter 'x'"]
  expect! (← rejected (← packages s!"{BASE}{repeated}" ADDON EVENTS CALL) "E_DUPLICATE") == expected
  -- A package program without edit declarations has `legacy_geometry`.
  let plain ← packages s!"pub fn one() -> Int \{ 1 } {repeated}" "pub fn two() -> Int { 2 }" ""
      "fn main() -> Int { base::one() }"
  expect! (← rejected plain "E_DUPLICATE") == expected

@[test] def a_call_outside_the_domain_of_a_dependency_generic_names_it_by_its_path : IO Unit := do
  let expected := #["E_DISPATCH_DOMAIN: generic 'base::choose' does not admit call key (Bool, Int)"]
  let call := "fn main() -> Int { base::choose(true, 2) }"
  -- The assembly of `app` edits the generic.
  expect! (← rejected (← packages BASE ADDON EVENTS call) "E_DISPATCH_DOMAIN") == expected
  -- No assembly edits it.
  expect! (← rejected (← packages BASE ADDON "" call) "E_DISPATCH_DOMAIN") == expected
  -- The path starts with the name of the package in its manifest, even when
  -- the source reaches the package through another dependency alias.
  let s ← packages BASE ADDON "" call
  s.writePackage "app" "fn main() -> Int { lib::choose(true, 2) }"
      "lib={path='../base'}\naddon={path='../addon'}"
  expect! (← rejected s "E_DISPATCH_DOMAIN") == expected
  -- No package declares a grant or a contribution: the request has
  -- `legacy_geometry`.
  let base := (BASE.textLines.take 2).joined "\n"
  expect! (← rejected (← packages base "pub fn two() -> Int { 2 }" "" call) "E_DISPATCH_DOMAIN") ==
      expected
  -- A generic in a module of the dependency is named with that module.
  let nested := "pub mod inner { pub fn pick(x) domain((Int)); fn pick(x: Int) -> Int { x } }"
  expect! (← rejected
          (← packages s!"{BASE}{nested}" ADDON EVENTS
              "fn main() -> Int { base::inner::pick(true) }") "E_DISPATCH_DOMAIN") ==
      #["E_DISPATCH_DOMAIN: generic 'base::inner::pick' does not admit call key (Bool)"]

@[test] def an_ambiguity_left_at_the_seal_names_the_generic_and_its_candidates_by_path : IO Unit := do
  let base ← checkedReplace BASE "pub grant" "fn choose(x: Int, y: Number) -> Int { 1 }\npub grant"
  let addon ← checkedReplace ADDON "x: Int, y: Int" "x: Number, y: Int"
  expect! (← rejected (← packages base addon EVENTS CALL) "E_DISPATCH_AMBIGUOUS") ==
      #[
        "E_DISPATCH_AMBIGUOUS: generic 'base::choose': multiple incomparable optimal methods at key (Int, Int)",
        "note: candidate method `base::choose(Int, Number)` declared here; selectors are not narrower in every argument",
        "note: candidate method `base::choose(Number, Int)` declared here; selectors are not narrower in every argument",
        "note: help: declare `base::choose(Int, Int)` to resolve this key; recheck the entire family after editing"]

@[test] def an_uncovered_key_names_the_generic_and_its_candidates_by_path : IO Unit := do
  -- A generic that the assembly edits.
  let base ← checkedReplace BASE "domain((Int, Int));\nfn" "domain((Int, Int), (Bool, Bool));\nfn"
  expect! (← rejected (← packages base ADDON EVENTS CALL) "E_DISPATCH_COVERAGE") ==
      #[
        "E_DISPATCH_COVERAGE: generic 'base::choose': declared domain key has no applicable method at key (Bool, Bool)",
        "note: candidate method `base::choose(Number, Number)` declared here; selector mismatch",
        "note: candidate method `base::choose(Int, Int)` declared here; selector mismatch",
        "note: key (Bool, Bool) comes from this generic's domain",
        "note: help: declare a method for `base::choose` applicable at (Bool, Bool); recheck every promised domain"]
  -- A generic of the dependency that no assembly edits.
  let base := s!"{BASE}pub fn other(x) domain((Bool)); fn other(x: Number) -> Int \{ 0 }"
  expect! (← rejected (← packages base ADDON EVENTS CALL) "E_DISPATCH_COVERAGE") ==
      #[
        "E_DISPATCH_COVERAGE: generic 'base::other': declared domain key has no applicable method at key (Bool)",
        "note: candidate method `base::other(Number)` declared here; selector mismatch",
        "note: key (Bool) comes from this generic's domain",
        "note: help: declare a method for `base::other` applicable at (Bool); recheck every promised domain"]

@[test] def abstract_types_are_named_by_path_in_hierarchy_notes_and_candidate_signatures : IO Unit := do
  let cycle := s!"{BASE}abstract type A <: B; abstract type B <: A;"
  expect! (← rejected (← packages cycle ADDON EVENTS CALL) "E_HIERARCHY") ==
      #[
        "E_HIERARCHY: abstract hierarchy contains a cycle or invalid nominal relation",
        "note: 'base::A' participates in this inheritance cycle",
        "note: 'base::B' participates in this inheritance cycle"]
  let builtin := s!"{BASE}abstract type Wide <: Number; subtype Bool <: Wide;"
  expect! (← rejected (← packages builtin ADDON EVENTS CALL) "E_HIERARCHY") ==
      #[
        "E_HIERARCHY: abstract declarations change a builtin subtype relation",
        "note: membership propagates through 'base::Wide'"]
  let base :=
      s!"pub abstract type Small <: Number; subtype Int <: Small;\n{(← checkedReplace BASE
          "pub grant" "fn choose(x: Small, y: Number) -> Int { 1 }\npub grant")}"
  let addon ← checkedReplace ADDON "x: Int, y: Int" "x: Number, y: base::Small"
  expect! (← rejected (← packages base addon EVENTS CALL) "E_DISPATCH_AMBIGUOUS") ==
      #[
        "E_DISPATCH_AMBIGUOUS: generic 'base::choose': multiple incomparable optimal methods at key (Int, Int)",
        "note: candidate method `base::choose(base::Small, Number)` declared here; selectors are not narrower in every argument",
        "note: candidate method `base::choose(Number, base::Small)` declared here; selectors are not narrower in every argument",
        "note: help: declare `base::choose(base::Small, base::Small)` to resolve this key; recheck the entire family after editing"]

@[test] def the_audit_of_an_unapplied_contribution_names_the_generic_by_its_path : IO Unit := do
  let addon :=
      s!"{ADDON} pub contribution spare : base::choose \{ fn base::choose(x: Int) -> Int \{ x } }"
  expect! (← rejected (← packages BASE addon EVENTS CALL) "E_ARITY") ==
      #[
        "E_ARITY: generic 'base::choose': method selector arity differs from its generic",
        "note: candidate method for generic 'base::choose' declared here"]

/-- Checks `app`, which must be rejected with `code` first, and returns each
rendered line with its location relative to the scratch directory:
`package/main.vast:line:column: text`. -/
def located (s : Scratch) (code : String) : IO (Array String) := do
  let directory := s!"{(← IO.FS.realPath s.path)}/"
  (← rendered s code).textLines.mapM (fun line => do
        (line.after? directory).mustOr s!"no location in the scratch directory: {line}")

-- #727: the audit numbers a method by its place in its contribution. The final
-- surface holds no method of an unapplied contribution, and the same number
-- names another method there: first the method of `base`, then the method of
-- the applied `sum`. Every note must point at the method of `spare` that the
-- audit rejects; the diagnostic itself stays at the generic.
@[test] def the_audit_of_an_unapplied_contribution_points_at_the_method_it_rejects : IO Unit := do
  let ARITY := "base/main.vast:1:5: E_ARITY: generic 'base::choose': method selector arity differs from its generic"
  let ACCEPTED := "    fn base::choose(a: Number, b: Int) -> Int { 0 }"
  let UNARY := "    fn base::choose(c: Int) -> Int { c }"
  -- `sum` and its method are on line 1 of `addon`, the methods of `spare`
  -- on line 3 and after.
  let spare := fun (methods : Array String) =>
    s!"{ADDON}\npub contribution spare : base::choose \{\n{methods.joined "\n"}\n}"
  let note := fun (line : Nat) =>
    s!"addon/main.vast:{line}:5: note: candidate method for generic 'base::choose' declared here"
  -- Its first method: that number names the method of `base`.
  expect! (← located (← packages BASE (spare #[UNARY]) EVENTS CALL) "E_ARITY") == #[ARITY, note 3]
  -- Its second method: that number names the method of the applied `sum`.
  expect! (← located (← packages BASE (spare #[ACCEPTED, UNARY]) EVENTS CALL) "E_ARITY") ==
      #[ARITY, note 4]
  -- Another code of the audit with a candidate note.
  let unsupported := "    fn base::choose(c: Int, d: Int) -> Int requires (Foo) { c }"
  expect! (← located (← packages BASE (spare #[unsupported]) EVENTS CALL) "E_CAPABILITY") ==
      #[
        "base/main.vast:1:5: E_CAPABILITY: generic 'base::choose': unsupported static capability 'Foo'",
        note
            3]
  -- No assembly applies a contribution: the final surface holds one method,
  -- and the number of the second method of `spare` names none.
  expect! (← located (← packages BASE (spare #[ACCEPTED, UNARY]) "" CALL) "E_ARITY") ==
      #[ARITY, note 4]

end Vastitas.Test.DiagnosticNames
