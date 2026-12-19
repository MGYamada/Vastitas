import VastitasKernel.ResourceProtocol
import VastitasOracle.CertificateManifests
import VastitasOracle.CertificateEmptyModule
import VastitasOracle.KernelDecode
import VastitasOracle.CertificateOperators

set_option autoImplicit false

namespace VastitasOracle.CertificatePackages
open VastitasKernel ResourceSource

/-- The package owners and ordered dependency edges that qualify function IDs. -/
structure Graph where
  file : String
  root : String
  legacyGeometry : Bool
  packages : List (Namespace.PackageId × List (String × String))

def edges (ds : List Namespace.Dependency) := ds.map fun d => (d.alias,d.target)

def ofProgram (p : Program) : Graph :=
  ⟨p.file,p.root,p.legacyGeometry,p.packages.map fun pkg => (pkg.id,edges pkg.dependencies)⟩

section
open Lean PhysicalSources Namespace JsonDecode

private theorem sizedRootFile (wire source : Json) (root text : String) (base size : Nat)
    (src : field wire "root_source" = .ok source)
    (keys : fields source ["offset", "text", "files"] = .ok ())
    (off : source.getObjValAs? Nat "offset" = .ok base) (body : str source "text" = .ok text)
    (owner : str wire "root" = .ok root)
    (protectedOffset : ((root == flatPackageId.source) && (base != 0)) = false)
    (extent : text.utf8ByteSize = size) (bound : size ≤ 16 * 1024 * 1024)
    (total : base + size ≤ 64 * 1024 * 1024 + 8191) :
    AssemblySource.rootFile wire = .ok ⟨base, text⟩ := by
  simp [AssemblySource.rootFile, src, owner, keys, off, body, protectedOffset, extent,
    Nat.not_lt_of_ge bound, Nat.not_lt_of_ge total, bind, Except.bind, pure, Except.pure]

def flatSingleSource (text : String) : Json :=
  Json.mkObj [("offset", toJson (0 : Int)), ("text", .str text)]

/-- Check the complete single-file layout using a separately proved UTF-8 extent. -/
theorem flatSingleLayout (wire : Json) (filename text : String) (size : Nat)
    (source : field wire "root_source" = .ok (flatSingleSource text))
    (file : str wire "file" = .ok filename)
    (root : str wire "root" = .ok flatPackageId.source)
    (valid : (filename.isEmpty || filename.toUTF8.data.contains 0) = false)
    (extent : text.utf8ByteSize = size) (bound : size ≤ 16 * 1024 * 1024) :
    PhysicalSources.layout wire = .ok ⟨#[⟨filename.toUTF8, 0, text⟩], 0⟩ := by
  have entry := sizedRootFile wire _ flatPackageId.source text 0 size source
    (by rfl) (by rfl) (by rfl) root (by decide) extent bound (by omega)
  have missing : ((flatSingleSource text).getObjVal? "files").isOk = false := by rfl
  cases raw : (flatSingleSource text).getObjVal? "files" with
  | error why =>
    simp [PhysicalSources.layout, PhysicalSources.prepare, source, entry, file, root,
      raw, pathBytes_string valid, bind, Except.bind, pure, Except.pure]
  | ok _ =>
    rw [raw] at missing
    contradiction

def tableSource (base : Nat) (text : String) (rows : Array Json) : Json :=
  Json.mkObj [("files", .arr rows), ("offset", toJson (Int.ofNat base)), ("text", .str text)]

def flatTableSource (text : String) (rows : Array Json) : Json := tableSource 0 text rows

/-- Decode the header of a flat table without reducing the entire entry text. -/
theorem flatTableHeader (wire : Json) (filename text : String) (rows : Array Json) (count size : Nat)
    (source : field wire "root_source" = .ok (flatTableSource text rows))
    (file : str wire "file" = .ok filename) (root : str wire "root" = .ok flatPackageId.source)
    (extent : text.utf8ByteSize = size) (bound : size ≤ 16 * 1024 * 1024)
    (len : rows.size = count) (positive : 0 < count) (limit : count ≤ 8192) :
    PhysicalSources.prepare wire =
      .ok (.inr (⟨filename, flatPackageId.source, 0, text, count, {}⟩, rows)) := by
  have entry := sizedRootFile wire _ flatPackageId.source text 0 size source
    (by rfl) (by rfl) (by rfl) root (by decide) extent bound (by omega)
  have files : (flatTableSource text rows).getObjVal? "files" = .ok (.arr rows) := by rfl
  have nonempty : rows ≠ #[] := by
    intro h
    simp [h] at len
    omega
  simp [PhysicalSources.prepare, source, entry, file, root, files, Json.getArr?, nonempty, limit, len,
    bind, Except.bind, pure, Except.pure]

def entryRow (base : Nat) (path : String) : Json :=
  Json.mkObj [("offset", toJson (Int.ofNat base)), ("path", .str path)]

def flatEntryRow (path : String) : Json := entryRow 0 path

/-- Consume the first row of a flat table at the protected entry offset. -/
theorem flatEntryStep (filename text : String) (count size : Nat)
    (extent : text.utf8ByteSize = size) (many : (count == 1) = false)
    (validPath : (filename.isEmpty || filename.toUTF8.data.contains 0) = false)
    (bound : size ≤ 16 * 1024 * 1024) :
    (Table.mk filename flatPackageId.source 0 text count {}).step {missing := {}} (flatEntryRow filename) =
      .ok ⟨#[⟨filename.toUTF8, 0, text⟩], size + 1, size, some 0, {}⟩ := by
  have keys : fields (flatEntryRow filename) ["offset", "path", "text"] = .ok () := by rfl
  have off : (flatEntryRow filename).getObjValAs? Nat "offset" = .ok 0 := by rfl
  have label : field (flatEntryRow filename) "path" = .ok (.str filename) := by rfl
  have missing : ((flatEntryRow filename).getObjVal? "text").isOk = false := by rfl
  have aggregate : size ≤ 64 * 1024 * 1024 := by omega
  simp [Table.step, keys, off, label, pathBytes_string validPath, missing, many, extent,
    Nat.not_lt_of_ge bound, Nat.not_lt_of_ge aggregate, Json.getStr?, Except.toOption,
    bind, Except.bind, pure, Except.pure]

/-- Protocol-10 representation of a non-entry flat library with a UTF-8 path. -/
def flatLibraryRow (offset : Nat) (path text : String) : Json :=
  Json.mkObj [("offset",toJson (Int.ofNat offset)),("path",.str path),("text",.str text)]

/-- Decode the fixed JSON fields once for every such library. Each application
checks its own path bytes, offsets and cumulative size at the actual cursor. -/
theorem flatLibraryStep (filename entryText path text : String) (count base offset used size : Nat)
    (files : Array File) (entry : Option Nat)
    (extent : text.utf8ByteSize = size)
    (notEntry : (offset == base) = false) (many : (count == 1) = false)
    (validPath : (path.isEmpty || path.toUTF8.data.contains 0) = false)
    (fits : (decide (size > 16 * 1024 * 1024) || decide (used + size > 64 * 1024 * 1024)) = false) :
    (Table.mk filename flatPackageId.source base entryText count {}).step
        ⟨files, offset, used, entry, {}⟩ (flatLibraryRow offset path text) =
    .ok ⟨files.push ⟨path.toUTF8, offset, text⟩, offset + size + 1, used + size, entry, {}⟩ := by
  subst size
  have keys : fields (flatLibraryRow offset path text) ["offset", "path", "text"] = .ok () := by rfl
  have off : (flatLibraryRow offset path text).getObjValAs? Nat "offset" = .ok offset := by rfl
  have label : field (flatLibraryRow offset path text) "path" = .ok (.str path) := by rfl
  have body : str (flatLibraryRow offset path text) "text" = .ok text := by rfl
  simp [Table.step, keys, off, label, body, pathBytes_string validPath, Json.getStr?, Except.toOption,
    notEntry, many, fits, bind, Except.bind, pure, Except.pure]

/-- Canonical non-entry row for either protocol path encoding. -/
def fileRow (offset : Nat) (label : Json) (text : String) : Json :=
  Json.mkObj [("offset", toJson (Int.ofNat offset)), ("path", label), ("text", .str text)]

/-- Check the path, offset and manifest transition on the same row with empty contents.
The proved extent and bounds then restore the full text at the same cursor. -/
theorem nonEntryFileStep (t : Table) (s : Cursor) (label : Json) (path : ByteArray) (wireText text : String)
    (missing : ManifestSet) (size : Nat)
    (sameText : wireText = text)
    (other : (s.next == t.base) = false) (extent : text.utf8ByteSize = size)
    (fits : (decide (size > 16 * 1024 * 1024) || decide (s.byteCount + size > 64 * 1024 * 1024)) = false)
    (empty : t.step s (fileRow s.next label "") =
      .ok ⟨s.files.push ⟨path, s.next, ""⟩, s.next + 1, s.byteCount, s.entry, missing⟩) :
    t.step s (fileRow s.next label wireText) =
      .ok ⟨s.files.push ⟨path, s.next, text⟩, s.next + size + 1, s.byteCount + size, s.entry, missing⟩ := by
  subst wireText
  have keys (a : String) : fields (fileRow s.next label a) ["offset","path","text"] = .ok () := by rfl
  have off (a : String) : (fileRow s.next label a).getObjValAs? Nat "offset" = .ok s.next := by rfl
  have lab (a : String) : field (fileRow s.next label a) "path" = .ok label := by rfl
  have body (a : String) : str (fileRow s.next label a) "text" = .ok a := by rfl
  have usedFits : ¬67108864 < s.byteCount := by
    simp at fits
    omega
  simp [Table.step, keys, off, lab, body, other, extent, fits, usedFits, bind, Except.bind,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at empty ⊢
  repeat' (split at empty <;> simp_all [Array.push_eq_push])
  all_goals grind

/-- Use previously checked manifest membership when decoding a named, non-entry
package file. The wire and physical texts and the precise missing set are retained. -/
theorem namedPackageFileStep (t : Table) (s : Cursor) (path wireText text : String)
    (size : Nat) (manifest : Bool)
    (sameText : wireText = text) (other : (s.next == t.base) = false)
    (extent : text.utf8ByteSize = size)
    (fits : (decide (size > 16 * 1024 * 1024) || decide (s.byteCount + size > 64 * 1024 * 1024)) = false)
    (valid : (path.isEmpty || path.toUTF8.data.contains 0) = false)
    (known : t.manifests.contains path = manifest)
    (fresh : manifest = true → s.missing.contains path = true)
    (many : (t.count == 1) = false)
    (first : (s.files.isEmpty && ((some path : Option String) != some t.root)) = false) :
    t.step s (fileRow s.next (.str path) wireText) =
      .ok ⟨s.files.push ⟨path.toUTF8, s.next, text⟩, s.next + size + 1, s.byteCount + size,
        s.entry, if manifest then s.missing.erase path else s.missing⟩ := by
  subst wireText
  have keys : fields (fileRow s.next (.str path) text) ["offset","path","text"] = .ok () := by rfl
  have off : (fileRow s.next (.str path) text).getObjValAs? Nat "offset" = .ok s.next := by rfl
  have lab : field (fileRow s.next (.str path) text) "path" = .ok (.str path) := by rfl
  have body : str (fileRow s.next (.str path) text) "text" = .ok text := by rfl
  simp at first
  cases manifest <;> simp [Table.step, keys, off, lab, body, pathBytes_string valid, known, fresh, other,
    extent, fits, many, Json.getStr?, Except.toOption, bind, Except.bind, pure, Except.pure] <;>
    exact fun _ => first

/-- Decode the packaged entry after its root manifest using its checked byte extent. -/
theorem packageEntryStep (root path text : String) (count base used size : Nat)
    (files : Array File) (previous : Option Nat) (owners missing : ManifestSet)
    (extent : text.utf8ByteSize = size)
    (pkg : (root == flatPackageId.source) = false)
    (ordinary : owners.contains path = false)
    (many : (count == 1) = false) (afterRoot : files.isEmpty = false)
    (validPath : (path.isEmpty || path.toUTF8.data.contains 0) = false)
    (fits : (decide (size > 16 * 1024 * 1024) || decide (used + size > 64 * 1024 * 1024)) = false) :
    (Table.mk root root base text count owners).step
      ⟨files, base, used, previous, missing⟩ (entryRow base path) =
    .ok ⟨files.push ⟨path.toUTF8, base, text⟩, base + size + 1, used + size, some files.size, missing⟩ := by
  have keys : fields (entryRow base path) ["offset", "path", "text"] = .ok () := by rfl
  have off : (entryRow base path).getObjValAs? Nat "offset" = .ok base := by rfl
  have label : field (entryRow base path) "path" = .ok (.str path) := by rfl
  have miss : ((entryRow base path).getObjVal? "text").isOk = false := by rfl
  simp [Table.step, keys, off, label, pathBytes_string validPath, miss, ordinary, many,
    afterRoot, pkg, extent, fits, Json.getStr?, Except.toOption, bind, Except.bind, pure, Except.pure]

private def singletonPackage (row : Json) := Json.mkObj [("packages", .arr #[row])]

private theorem singletonRow (row : Json) : JsonDecode.array (singletonPackage row) "packages" = .ok [row] := rfl

/-- Read one package with the public reader, including the physical extent of
each root module, and insert the source it names into the accumulated set. -/
def manifestOwnerStep (root : String) (base size : Nat) (names : ManifestSet) (row : Json) :
    Except String ManifestSet := do
  let _ ← readManifests (singletonPackage row) root base size
  return names.insert (← JsonDecode.str row "source")

/-- Reading packages separately preserves the complete result of the public
header scan, including errors, for every list of rows in wire order. -/
theorem manifestFold {j : Json} {rows : List Json} (root : String) (base size : Nat)
    (input : JsonDecode.array j "packages" = .ok rows) :
    readManifests j root base size = rows.foldlM (manifestOwnerStep root base size) {} := by
  unfold readManifests
  rw [input]
  simp only [bind_pure]
  change forIn (m := Except String) rows ({} : ManifestSet) _ = _
  clear input
  generalize ({} : ManifestSet) = start
  induction rows generalizing start with
  | nil => rfl
  | cons row tail ih =>
    rw [List.forIn_cons, List.foldlM_cons]
    unfold manifestOwnerStep readManifests
    rw [singletonRow]
    simp only [bind, Except.bind, pure, Except.pure, List.forIn_cons, List.forIn_nil]
    cases JsonDecode.str row "source" with
    | error _ => rfl
    | ok owner =>
      by_cases same : (owner == root) = true
      · simp only [same, ↓reduceIte]
        cases JsonDecode.array row "modules" with
        | error _ => rfl
        | ok modules =>
          dsimp only
          generalize forIn (m := Except String) modules PUnit.unit _ = scan
          cases scan with
          | error _ => rfl
          | ok _ => exact ih _
      · simp only [ite_eq_right same]
        exact ih (start.insert owner)

theorem manifestCons {root : String} {base size : Nat} {row : Json} {tail : List Json}
    {start next last : ManifestSet} (first : manifestOwnerStep root base size start row = .ok next)
    (rest : tail.foldlM (manifestOwnerStep root base size) next = .ok last) :
    (row :: tail).foldlM (manifestOwnerStep root base size) start = .ok last := by
  simp [List.foldlM_cons, first, bind, Except.bind, rest]

/-- Keep the package graph and span checks bound to the exact length of this entry. -/
theorem packageTableHeader (wire : Json) (root text : String) (base size : Nat) (rows : Array Json)
    (manifests : ManifestSet)
    (src : field wire "root_source" = .ok (tableSource base text rows))
    (file : str wire "file" = .ok root)
    (owner : str wire "root" = .ok root) (pkg : (root == flatPackageId.source) = false)
    (extent : text.utf8ByteSize = size) (bound : size ≤ 16 * 1024 * 1024)
    (total : base + size ≤ 64 * 1024 * 1024 + 8191)
    (count : rows.isEmpty = false) (limit : rows.size ≤ 8192)
    (scanned : readManifests wire root base size = .ok manifests) :
    PhysicalSources.prepare wire = .ok (.inr (⟨root, root, base, text, rows.size, manifests⟩, rows)) := by
  have header := sizedRootFile wire (tableSource base text rows) root text base size src
    (by rfl) (by rfl) (by rfl) owner (by simp [pkg]) extent bound total
  have fr : (tableSource base text rows).getObjVal? "files" = .ok (.arr rows) := by rfl
  simp [PhysicalSources.prepare, src, header, file, owner, pkg, fr, Json.getArr?, count,
    Nat.not_lt_of_ge limit, extent, scanned, bind, Except.bind, pure, Except.pure]

end

/-- Finish the file scan using the verified emptiness of the remaining manifest set. -/
theorem finishWithEmptyManifests {files : Array PhysicalSources.File} {next used entry : Nat}
    {missing : PhysicalSources.ManifestSet} (done_ : missing.isEmpty = true) :
    (PhysicalSources.Cursor.mk files next used (some entry) missing).finish = .ok ⟨files, entry⟩ := by
  simp [PhysicalSources.Cursor.finish, done_, pure, Except.pure]

/-- Compose independently checked file rows in their original order. -/
theorem prepend_row {t : PhysicalSources.Table} {s next last : PhysicalSources.Cursor}
    {row : Lean.Json} {tail : List Lean.Json} (first : t.step s row = .ok next)
    (rest : tail.foldlM t.step next = .ok last) :
    (row :: tail).foldlM t.step s = .ok last := by
  simp [List.foldlM_cons, first, bind, Except.bind, rest]

theorem table_layout {wire : Lean.Json} {t : PhysicalSources.Table} {rows : Array Lean.Json}
    {last : PhysicalSources.Cursor} {result : PhysicalSources.Layout}
    (prepared : PhysicalSources.prepare wire = .ok (.inr (t,rows)))
    (scanned : rows.toList.foldlM t.step {missing := t.manifests} = .ok last)
    (complete : last.finish = .ok result) : PhysicalSources.layout wire = .ok result := by
  simp only [PhysicalSources.layout, prepared, bind, Except.bind, ← Array.foldlM_toList,
    scanned, complete]

private def readPackage (j : Lean.Json) : Except String (Namespace.PackageId × List (String × String)) := do
  let m ← Indexed.Wire.packageMetadata j
  return (m.id,edges m.dependencies)

/-- Use the same protocol, edition, geometry and package field decoders as the
public compiler. Reading this projection requires no function body reduction. -/
def read (wire : Lean.Json) : Except String Graph := do
  let h ← Wire.requestFields wire
  let packages ← h.packages.mapM readPackage
  return ⟨h.file,h.root,h.legacyGeometry,packages⟩

private theorem metadata_of_package {j : Lean.Json} {pkg : Package} (h : Wire.package j = .ok pkg) :
    readPackage j =
      (.ok (pkg.id,edges pkg.dependencies) : Except String _) := by
  unfold readPackage
  unfold Wire.package at h
  cases a : JsonDecode.array j "modules" <;> simp [a, bind, Except.bind] at h
  rename_i raw
  cases b : raw.mapM Wire.module <;> simp [b] at h
  cases c : Indexed.Wire.packageMetadata j <;> simp [c, bind, Except.bind, pure, Except.pure] at h ⊢
  cases h
  exact ⟨rfl,rfl⟩

private theorem metadata_of_packages {rows : List Lean.Json} {pkgs : List Package}
    (h : rows.mapM Wire.package = .ok pkgs) :
    rows.mapM readPackage =
      (.ok (pkgs.map fun pkg => (pkg.id,edges pkg.dependencies)) : Except String _) := by
  induction rows generalizing pkgs with
  | nil => cases h; rfl
  | cons j tail ih =>
    rw [List.mapM_cons] at h ⊢
    cases hp : Wire.package j <;> simp [hp, bind, Except.bind] at h
    cases ht : tail.mapM Wire.package <;> simp [ht, pure, Except.pure] at h
    cases h
    rw [metadata_of_package hp, ih ht]
    rfl

private theorem graph_of_fields {wire : Lean.Json} {p : Program} (h : Wire.decodeFields wire = .ok p) :
    read wire = .ok (ofProgram p) := by
  unfold Wire.decodeFields at h
  unfold read
  cases header : Wire.requestFields wire <;> simp [header, bind, Except.bind] at h ⊢
  rename_i fields
  cases hp : fields.packages.mapM Wire.package <;> simp [hp, pure, Except.pure] at h
  cases h
  rw [metadata_of_packages hp]
  rfl

/-- An independently decoded header determines the observed package owners and edges. -/
theorem graph_of_header {a b : Lean.Json} {p : Program} (same : Wire.requestFields a = Wire.requestFields b)
    (fields : Wire.decodeFields b = .ok p) : read a = .ok (ofProgram p) := by
  calc read a = read b := by unfold read; rw [same]
       _ = .ok (ofProgram p) := graph_of_fields fields

/-- Declaration decoding uses only the fields returned by the protocol header decoder. -/
theorem candidate_of_header {a b : Lean.Json} (same : Wire.requestFields a = Wire.requestFields b) :
    Wire.sourceCandidate a = Wire.sourceCandidate b := by
  unfold Wire.sourceCandidate Wire.decodeFields
  rw [same]

/-- Compose a decoded row with its ordered tail without evaluating the row again. -/
theorem map_row {α β : Type} {readRow : α → Except String β} {row : α} {rows : List α}
    {value : β} {values : List β} (first : readRow row = .ok value)
    (rest : rows.mapM readRow = .ok values) :
    (row :: rows).mapM readRow = .ok (value :: values) := by
  simp [List.mapM_cons, first, rest, bind, Except.bind, pure, Except.pure]

/-- Rows decoded in two separate declarations decode their concatenation (#1061). -/
theorem append_rows {α β : Type} {readRow : α → Except String β} {xs ys : List α}
    {firstValues restValues : List β} (first : xs.mapM readRow = .ok firstValues)
    (rest : ys.mapM readRow = .ok restValues) :
    (xs ++ ys).mapM readRow = .ok (firstValues ++ restValues) := by
  induction xs generalizing firstValues with
  | nil => cases first; simpa using rest
  | cons x xs ih =>
    rw [List.mapM_cons] at first
    cases hx : readRow x <;> simp [hx, bind, Except.bind] at first
    cases hxs : xs.mapM readRow <;> simp [hxs, pure, Except.pure] at first
    cases first
    simp [List.mapM_cons, hx, ih hxs, bind, Except.bind, pure, Except.pure]

private theorem indexedModule_set (j : Lean.Json) (fs : List Indexed.FunctionSource.Function) :
    Indexed.Wire.moduleWith (fun _ => .ok fs) j =
      (Indexed.Wire.moduleWith (fun _ => .ok []) j).map fun m => {m with functions := fs} := by
  unfold Indexed.Wire.moduleWith
  simp only [bind, Except.bind, pure, Except.pure, Except.map]
  repeat' first | rfl | split

/-- Reuse the decoded chunks without spelling their values in the residual. -/
def fillFunctions (m : Module) (fs : List Indexed.FunctionSource.Function) : Module :=
  { m with pureModule := {m.pureModule with functions := fs} }

private theorem module_set (j : Lean.Json) (fs : List Indexed.FunctionSource.Function) :
    Wire.moduleWith (fun _ => .ok fs) j =
      (Wire.moduleWith (fun _ => .ok []) j).map fun m => fillFunctions m fs := by
  unfold Wire.moduleWith
  simp only [indexedModule_set _ fs, bind, Except.bind, pure, Except.pure, Except.map]
  split <;> try rfl
  split <;> try rfl
  rename_i obj _
  cases Indexed.Wire.moduleWith (fun _ => .ok []) obj <;> simp only
  repeat' first | rfl | split

/-- The residual decodes with no pure function values. The equation restores
exactly the functions obtained by decoding the actual rows (#1069). -/
theorem module_of_rows {j : Lean.Json} {rows : List Lean.Json}
    {values : List Indexed.FunctionSource.Function} {m : Module}
    (found : Wire.functionRows j = .ok rows) (decoded : rows.mapM Indexed.Wire.function = .ok values)
    (rest : Wire.moduleWith (fun _ => .ok []) j = .ok m) :
    Wire.module j = .ok (fillFunctions m values) := by
  unfold Wire.module
  rw [Wire.moduleWith_congr (G := fun _ => .ok values) fun other h => by
    rw [found] at h
    cases h
    exact decoded, module_set, rest]
  rfl

/-- A chunk of pure function rows that the observation decoder leaves intact. -/
def Unobserved (rows : List Lean.Json) : Prop :=
  rows.mapM Wire.observedFunction = .ok (rows.map fun j => (j, none))

theorem unobserved_append {xs ys : List Lean.Json} (x : Unobserved xs) (y : Unobserved ys) :
    Unobserved (xs ++ ys) := by
  unfold Unobserved at *
  rw [List.map_append]
  exact append_rows x y

def rowsOf (j : Lean.Json) : Except String (List Lean.Json) := do
  JsonDecode.array (← Wire.without j "resource_functions") "functions"

def residual (j : Lean.Json) (obs : List (String × List Indexed.Core.Observation) := []) :
    Except String Module := do
  let pureModule ← Indexed.Wire.moduleWith (fun _ => .ok []) (← Wire.without j "resource_functions")
  return ⟨pureModule, ← (← JsonDecode.optionalArray j "resource_functions").mapM Wire.function, obs⟩

private theorem functionRows_eq (j : Lean.Json) :
    Wire.functionRows j = (do let (j, _) ← Wire.observedModule j; rowsOf j) := by rfl

private theorem residual_eq (j : Lean.Json) :
    Wire.moduleWith (fun _ => .ok []) j = (do let (j, obs) ← Wire.observedModule j; residual j obs) := by rfl

/-- JSON rows encode themselves. Prove this once for any list instead of
    reducing `Array.map` over the entire module during export replay (#1069). -/
private theorem jsonRows (rows : List Lean.Json) :
    Lean.toJson rows = .arr rows.toArray := by
  change Lean.Json.arr (rows.toArray.map id) = _
  rw [Array.map_id]

/-- In the common case check the absence of observations inside each chunk,
    so neither the residual nor the row lookup must rescan a whole module. -/
theorem module_unobserved {j : Lean.Json} {rows : List Lean.Json}
    {values : List Indexed.FunctionSource.Function} {m : Module}
    (raw : JsonDecode.array j "functions" = .ok rows) (plain : Unobserved rows)
    (same : j.setObjVal! "functions" (.arr rows.toArray) = j)
    (found : rowsOf j = .ok rows) (decoded : rows.mapM Indexed.Wire.function = .ok values)
    (rest : residual j = .ok m) :
    Wire.module j = .ok (fillFunctions m values) := by
  have pass : Wire.observedModule j = .ok (j, []) := by
    unfold Unobserved at plain
    simp [Wire.observedModule, raw, plain, jsonRows, same, bind, Except.bind, pure, Except.pure, Function.comp_def]
  apply module_of_rows (rows := rows) _ decoded
  · rw [residual_eq, pass]; exact rest
  · rw [functionRows_eq, pass]; exact found

/-- The reserved prefix is allowed exactly for the kernel's flat package. -/
theorem flat_identities {root : String} {packages : List Package} (flat : Wire.flatRequest root packages = true) :
    (Wire.reservedIdentities root packages).isOk = true := by
  simp [Wire.reservedIdentities, flat, pure, Except.pure, Except.isOk, Except.toBool]

/-- A package whose module rows decode in other declarations (#1061). -/
theorem package_of_modules {j : Lean.Json} {rows : List Lean.Json} {modules : List Module}
    {metadata : Indexed.Wire.PackageMetadata}
    (found : JsonDecode.array j "modules" = .ok rows) (decoded : rows.mapM Wire.module = .ok modules)
    (header : Indexed.Wire.packageMetadata j = .ok metadata) :
    Wire.package j = .ok ⟨metadata.id, metadata.dependencies, modules, metadata.geometryCompat⟩ := by
  simp [Wire.package, found, decoded, header, bind, Except.bind, pure, Except.pure]

/-- Every decoded package occurs in the same position in the program as in the wire. -/
theorem fields_of_packages {j : Lean.Json} {file root : String} {legacy : Bool}
    {rows : List Lean.Json} {packages : List Package}
    (header : Wire.requestFields j = .ok ⟨file, root, legacy, rows⟩)
    (decoded : rows.mapM Wire.package = .ok packages) :
    Wire.decodeFields j = .ok {file, root, legacyGeometry := legacy, packages} := by
  simp [Wire.decodeFields, header, decoded, bind, Except.bind, pure, Except.pure]

/-- Test this package's source and all of its dependency targets. -/
def usesReservedIdentity (p : Package) : Bool :=
  reservedSource p.id.source || p.dependencies.any (reservedSource ·.target)

/-- Check each dependency target against the prefix independently. -/
theorem dependencyIdentity {d : Namespace.Dependency} {ds : List Namespace.Dependency}
    (target : reservedSource d.target = false) (rest : ds.any (reservedSource ·.target) = false) :
    (d :: ds).any (reservedSource ·.target) = false := by simp [target, rest]

theorem ownerIdentity (p : Package) (owner : reservedSource p.id.source = false)
    (deps : p.dependencies.any (reservedSource ·.target) = false) : usesReservedIdentity p = false := by
  simp [usesReservedIdentity, owner, deps]

/-- Manifest packages identify every owner and dependency using a physical path. -/
theorem manifestIdentities {root : String} {packages : List Package}
    (rootOk : reservedSource root = false) (allOk : packages.any usesReservedIdentity = false) :
    (Wire.reservedIdentities root packages).isOk = true := by
  unfold usesReservedIdentity at allOk
  simp [Wire.reservedIdentities, rootOk, allOk, pure, Except.pure, Except.isOk, Except.toBool]

/-- Compose identity and operator checks on the exact program recovered by the decoder. -/
theorem candidate_of_stages {j : Lean.Json} {raw : Program} (fields : Wire.decodeFields j = .ok raw)
    (ids : (Wire.reservedIdentities raw.root raw.packages).isOk = true)
    (operators : (Wire.operatorNames raw).isOk = true) :
    (Wire.sourceCandidate j).isOk = true := by
  cases hi : Wire.reservedIdentities raw.root raw.packages with
  | error e => simp [hi, Except.isOk, Except.toBool] at ids
  | ok _ =>
    cases hn : Wire.operatorNames raw with
    | error e => simp [hn, Except.isOk, Except.toBool] at operators
    | ok names => simp [Wire.sourceCandidate, fields, hi, hn, bind, Except.bind, pure, Except.pure,
        Except.isOk, Except.toBool]

private theorem graph_of_candidate {wire : Lean.Json} {p : Program} (h : Wire.sourceCandidate wire = .ok p) :
    read wire = .ok (ofProgram p) := by
  unfold Wire.sourceCandidate at h
  cases hf : Wire.decodeFields wire <;> simp [hf, bind, Except.bind] at h
  rename_i raw
  cases hr : Wire.reservedIdentities raw.root raw.packages <;> simp [hr] at h
  cases hn : Wire.operatorNames raw <;> simp [hn, pure, Except.pure] at h
  cases h
  exact graph_of_fields (p := raw) hf

/-- The recovered candidate has the independently supplied owner graph. The public decoder
returns that very candidate exactly when its physical source checks also succeed. -/
theorem replayed_candidate {wire : Lean.Json} {owners : Graph}
    (decoded : (Wire.sourceCandidate wire).isOk = true) (metadata : read wire = .ok owners) :
    ∃ p, Wire.sourceCandidate wire = .ok p ∧ ofProgram p = owners ∧
      (Wire.program wire = .ok p ↔ Wire.exactSources wire p = .ok ()) := by
  cases c : Wire.sourceCandidate wire with
  | error e => simp [c, Except.isOk, Except.toBool] at decoded
  | ok p =>
    refine ⟨p, rfl, Except.ok.inj ((graph_of_candidate c).symm.trans metadata), ?_⟩
    cases src : Wire.exactSources wire p <;> simp [Wire.program, c, src, bind, Except.bind, pure, Except.pure]

/-- Every accepted wire has exactly the file, root, profile, package IDs and
ordered dependency targets read by the independently replayed stage proof. -/
theorem of_decoded {wire : Lean.Json} {p : Program} (h : Wire.program wire = .ok p) :
    read wire = .ok (ofProgram p) := by
  cases c : Wire.sourceCandidate wire with
  | error e => simp [Wire.program, c, bind, Except.bind] at h
  | ok candidate =>
    cases src : Wire.exactSources wire candidate <;>
      simp [Wire.program, c, src, bind, Except.bind, pure, Except.pure] at h
    exact h ▸ graph_of_candidate c

end VastitasOracle.CertificatePackages
