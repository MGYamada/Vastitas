import cli.Verification.Authority
import cli.Verification.Manifest
import cli.Verification.Scan

/-! The proof that the public decoder of the wire program accepts the physical
source files and package manifests (`program_modules` of
`source_program.py`). -/
namespace Vastitas.Host.Verification

/-- A search tree over the manifest paths that only proposes the row of a
path. `ManifestIndex.Covers` checks every row against it. A path is the
little-endian numeral of its bytes and a final 1. -/
def manifestLookup (rows : Array (ByteArray × Nat)) : Emit Unit := do
  let key := fun (path : ByteArray) => path.data.foldr (fun b n => n <<< 8 ||| b.toNat) 1
  let entries := (rows.map fun (path,row) => (key path, row)).qsort (·.1 < ·.1)
  -- The definitions of the children come first.
  let rec tree (low count : Nat) : StateM (Array String) String := do
    if _ : count = 0 then return "none"
    let half := count / 2
    let middle := low + half
    let (key,row) := entries[middle]!
    let left ← tree low half
    let right ← tree (middle + 1) (count - half - 1)
    let line := s!"def find{middle} (key : Nat) : Option Nat := match compare key 0x{hex key} " ++
      s!"with | .lt => {left} | .eq => some {row} | .gt => {right}"
    modify (Array.push · line)
    return s!"find{middle} key"
  termination_by count
  let (root,definitions) := (tree 0 entries.size).run #[]
  let definitions := definitions.push <| "def byPath (owner : String) : Option Nat := " ++
    s!"let key := VastitasOracle.CertificateManifests.key owner; {root}"
  for (start,stop) in blocks definitions.size Build.linesPerModule do
    emit s!"ManifestLookup{start}" fun previous => s!"import {previous}
import VastitasOracle.CertificateManifests
namespace VastitasProof.ManifestLookup
{lines (definitions.extract start stop)}
end VastitasProof.ManifestLookup
"

/-- The modules of the proof use these options and names. -/
private def body (previous model text : String) : String := s!"import {previous}
import {model}
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace VastitasProof
open VastitasKernel VastitasOracle VastitasOracle.CertificatePublicSource
{text}
end VastitasProof
"

/-- The rows of the physical files: each source text needs no exact
declaration, unless the package walk of a request scans it, and the lookup
covers each manifest. -/
private def fileRows (s : Sources) (skips : Bool) : Emit Unit := do
  let model := (← read).model
  let (condition,step) := if skips then ("CanSkip Source.raw f", "sourcePush")
    else ("AssemblyText.mayHaveExactHeaders f.text = false", "quietPush")
  let covers := fun row => s!"theorem manifestRow{row} : ManifestIndex.Covers expectedFiles{row} " ++
    "ManifestLookup.byPath := ManifestIndex."
  let ordinals := s.texts.zipIdx.foldl (fun m (text,i) => m.insert text i)
    ({} : Std.HashMap String Nat)
  let mut pending := #[]
  unless s.request do
    pending := pending.push <|
      s!"theorem quietRows0 : ∀ f ∈ expectedFiles0, {condition} := by simp [expectedFiles0]"
  if s.package then
    pending := pending ++ #[
      "theorem fromDisk : (Source.raw.root == flatPackageId.source) = false := by decide",
      covers 0 ++ "coversEmpty _"]
  for (file,i) in s.files.zipIdx do
    let row := i + 1
    let manifest := s.manifests[i]!
    unless s.request do
      let proof := match manifest with
        | some pkg => s!"(manifestCanSkip (pkg := Source.packageResult{pkg}.val) (n := {pkg}) " ++
          "fromDisk (by with_unfolding_all rfl) (by with_unfolding_all rfl))"
        | none =>
          if s.scanned i then s!"(Scan{row}.skip (by with_unfolding_all rfl))" else
          let checked := quietName file.text ordinals[file.text]!
          if skips then s!"(Or.inl {checked})" else checked
      pending := pending.push <| s!"theorem quietRows{row} : ∀ f ∈ expectedFiles{row}, " ++
        s!"{condition} := {step} quietRows{i} {proof}"
    if s.package then
      let side := if manifest.isSome then "right" else "left"
      let path := if file.label.isSome then "rw [ManifestIndex.fromPath]; " else ""
      pending := pending.push <| covers row ++ s!"coversPush manifestRow{i} " ++
        s!"(by {side}; {path}with_unfolding_all rfl)"
    if row % Build.linesPerModule == 0 || row == s.files.size then
      let text := lines pending
      emit s!"QuietFiles{row}" (body · model text)
      pending := #[]

/-- The module `SourceProgram`. `sites` is the proof that the program has no
exact declaration, or that the package walk finds the request of the
program. -/
private def publicProgram (s : Sources) (model sites previous : String) : String :=
  let (sites,checked) := if s.request then
      (s!"theorem exactSites : ExactModelSource.check sources Source.raw = .ok () :=
  VastitasOracle.ScanRequests.check_of_replay Source.request.property (by decide +kernel) fromDisk
    {sites}
    (by decide +kernel)", "exactSites")
    else (s!"theorem scanSource : ExactModelSource.scanFiles sources Source.raw AssemblyText.mayHaveExactHeaders \{} = .ok \{} :=
  {sites}

attribute [local irreducible] ExactModelSource.scanFiles in
theorem exactSites (layout : PhysicalSources.Layout)
    (checked : ExactModelSource.scanFiles layout Source.raw AssemblyText.mayHaveExactHeaders \{} = .ok \{}) :
    ExactModelSource.check layout Source.raw = .ok () := by
  conv => lhs; whnf
  rw (config := \{transparency := .all}) [checked]
  simp [pure, Except.pure]", "(exactSites sources scanSource)")
  let count := if s.package then s.packages.size else 0
  let metadata := if s.package then
      "  apply allManifests\n" ++ String.join ((List.range count).map fun i =>
        s!"  refine List.forall_mem_cons.mpr ⟨metadata{i}, ?_⟩\n") ++ "  simp"
    else "  have flat : (Source.raw.root == flatPackageId.source) = true := by decide
  simp [Wire.mismatchedManifest?, flat]"
  let header := if count > inlinePackages then "sameHeader" else "by with_unfolding_all rfl"
  s!"import {previous}
import {model}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
open Lean VastitasKernel ResourceSource VastitasOracle.CertificatePublicSource

{sites}

theorem checkedMetadata : Wire.mismatchedManifest? sources Source.raw = none := by
{metadata}

theorem sourceHeader : Wire.requestFields wire = Wire.requestFields Source.headerWire := {header}

theorem publicSource : (Wire.program wire).isOk = true := by
  apply program_of_sources (raw := Source.raw) _ Source.identities Source.operators physicalInputs
    checkedMetadata {checked}
  calc Wire.decodeFields wire = Wire.decodeFields Source.headerWire := by unfold Wire.decodeFields; rw [sourceHeader]
       _ = _ := Source.fields

def sourceObligation : Prop := (Wire.program wire).isOk = true ∧ obligation
end VastitasProof
"

/-- The modules from the scans to `SourceProgram`, in their order. The state
starts with the module of the proof of the stage model. -/
def programModules (s : Sources) : Emit Unit := do
  let model := (← read).model
  -- The package walk of a request scans every text.
  unless s.request do quietTexts s.texts
  let rows := s.files.zipIdx.filter fun (_,i) => s.manifests[i]!.isSome
  if s.package then manifestLookup (rows.map fun (file,i) => (file.name,i))
  let scanned := (Array.range s.files.size).filter s.scanned
  for i in scanned do scannedFile (i + 1) s.files[i]!
  let walk ← if s.request then requestScans s else pure ""
  -- A row with a manifest or a scanned text can be skipped. Without them
  -- every row is quiet.
  let skips := s.package || !scanned.isEmpty
  if s.files.size > 1 then fileRows s skips
  for (file,i) in rows do
    let row := i + 1
    manifestProofs row file.text
    let pkg := s.manifests[i]!.get!
    emit s!"MatchedManifest{row}" fun previous => body previous model <|
      s!"theorem metadata{pkg} : MetadataMatches sources Source.packageResult{pkg}.val := by
  apply metadataOfRead (text := Manifest{row}.physical)
  · exact ManifestIndex.coveredText (file := Manifest{row}.file) manifestRow{s.files.size}
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  · exact Manifest{row}.parsed"
  let sites := if s.request then walk
    else if s.files.size > 1 then
      s!"{if skips then "sourceLayout" else "flatLayout (by decide)"} quietRows{s.files.size}"
    else if scanned.isEmpty then s!"singleFlat (by decide) {quietName s.files[0]!.text 0}"
    else "singleSkip (Scan1.skip (by with_unfolding_all rfl))"
  emit "SourceProgram" (publicProgram s model sites)

end Vastitas.Host.Verification
