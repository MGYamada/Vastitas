import VastitasKernel.ResourceSource
import VastitasKernel.MidIR.StorageCall

set_option autoImplicit false

/-! The source of each `expect` of a schedule, for the report of its failure.

The storage checker expands the calls of the entry into one schedule and keeps no
position there. `reports` walks the checked source in the same order: a call
enters the body of its callee, and both arms of a branch follow each other. Each
`expect` and `runtime_expect` gives one report. `locate` gives the reports to the
sites of the schedule, and each `expect` takes one. -/
namespace VastitasKernel.MidIR.StoragePlaces
open Storage StorageEffects ResourceSource

/-- A resource function under the path that a report prints, with its source
and its lowered body. Both bodies have one statement for each other. -/
structure Body where
  function : List String
  source : List ResourceSource.Statement
  lowered : List Functions.Statement

/-- The first characters of a name that is too long for a report. -/
def cut (name : String) : String :=
  if name.utf8ByteSize ≤ SourcePlace.nameLimit then name
  else String.ofList (name.toList.take (SourcePlace.nameLimit - 3)) ++ "..."

/-- The path of a function in a report. A path that is too long leaves only the
name of the function. -/
def path (root : String) (owner : Namespace.Owner) : List String :=
  let package := if owner.scope.package.source == root then [] else [owner.scope.package.name]
  let whole := package ++ owner.scope.path ++ [owner.name]
  if whole.foldl (fun n part => n + part.utf8ByteSize + 2) 0 ≤ SourcePlace.nameLimit + 2 then whole
  else [cut owner.name]

/-- The statements of a body that still follow, with the calls that lead there. -/
private structure Task extends Body where
  callers : List SourcePlace

/-- One unit for each expanded statement and for the end of each body and arm. -/
private def walk (bodies : Array Body) : Nat → List Task → List (List SourcePlace) → Option (List (List SourcePlace))
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | fuel + 1, task :: rest, acc => match task.source, task.lowered with
    | [], [] => walk bodies fuel rest acc
    | statement :: source, first :: lowered => do
      let next := {task with source, lowered} :: rest
      let span := statement.span
      let here := ⟨span.line, span.column, task.function⟩ :: task.callers
      match first, statement with
      | .action (.expect ..), _ | .runtime (.expect ..), _ => walk bodies fuel next (here :: acc)
      | .call callee .., _ | .callValue callee .., _ =>
        let body ← bodies[callee]?
        walk bodies fuel (⟨body, here.take (SourcePlace.reported - 1)⟩ :: next) acc
      | .branch _ yes no, .branch _ first second _ | .branch _ yes no, .branchValue _ first second _ =>
        walk bodies fuel (⟨⟨task.function, first, yes⟩, task.callers⟩ :: ⟨⟨task.function, second, no⟩, task.callers⟩ :: next) acc
      | _, _ => walk bodies fuel next acc
    | _, _ => none

/-- The reports of the schedule of `entry`. The checker expands at most 4096
statements, and a branch has two arms. -/
def reports (root : String) (program : Program) (functions : List Functions.Function) (entry : Nat) :
    Option (List (List SourcePlace)) := do
  let bodies := ((program.owned.zip functions).map fun ((owner, source), lowered) =>
    Body.mk (path root owner) source.body lowered.body).toArray
  walk bodies (3 * 4096 + 1) [⟨← bodies[entry]?, []⟩] []

/-- Give each `expect` its report. -/
def locate {α : Type} (reports : List (List SourcePlace)) : List (Site α) → Option (List (Site α))
  | [] => if reports.isEmpty then some [] else none
  | site :: rest => match site.target, reports with
    | .expect, report :: reports => (locate reports rest).map ({site with places := report} :: ·)
    | .expect, [] => none
    | _, _ => (locate reports rest).map (site :: ·)

/-- The reports change no call. -/
theorem locate_call {α : Type} (read : α → Option Nat) : ∀ {sites located : List (Site α)}
    {reports : List (List SourcePlace)}, locate reports sites = some located →
      located.map (·.call read) = sites.map (·.call read)
  | [], _, _, h => by
    simp only [locate] at h
    split at h <;> cases h
    rfl
  | site :: rest, _, _, h => by
    simp only [locate] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨tail, found, rfl⟩ := h
      simp only [List.map_cons, locate_call read found]
      rfl
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨tail, found, rfl⟩ := h
      simp only [List.map_cons, locate_call read found]

end VastitasKernel.MidIR.StoragePlaces
