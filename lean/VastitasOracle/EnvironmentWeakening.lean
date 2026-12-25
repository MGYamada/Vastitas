import VastitasOracle.ClassRanks
import VastitasOracle.FrameWeakening
import VastitasOracle.MetricWeakening
import VastitasOracle.NatureWeakening
import VastitasOracle.SpectralWeakening

set_option autoImplicit false

/-! **Weakening of whole environments (#770).** The weakening theorems of the
profiles state the validity of one entry for every fixed table of class ranks.
A whole environment is checked with its own table, `classRanks env`. This
module joins the two: declarations of a profile are no classifications, so
`ClassRanks.classRanks_insert_nonclassification` gives one table for the
environments with and without them.

For `extra`, a list of declarations of one profile, valid or not, at any
position of `pre ++ extra ++ post`:

- **one entry with its own ranks** (`entryValid_frame_ranks`,
  `entryValid_nature_ranks`, `entryValid_metric_ranks`,
  `entryValid_spectral_ranks`, `entryValid_gluing_ranks`): an entry whose check
  does not read the profile is valid in the larger environment with the larger
  environment's ranks exactly when it is valid in the smaller environment with
  the smaller environment's ranks;
- **the whole environment** (`environment_frame_insertion`,
  `environment_nature_insertion`, `environment_metric_insertion`,
  `environment_spectral_insertion`, `environment_gluing_insertion`): the larger
  environment is valid exactly when the smaller one is, the added entries are
  valid, the ids are unique and the length is within the limit. The premise is
  that no entry of `pre ++ post` has a check that reads the profile. No
  declaration check reads a frame, so the statement for frames has no such
  premise;
- **valid declarations keep a valid environment valid**
  (`environment_nature_mono`, `environment_metric_mono`): this direction holds
  for nature declarations and metrics with no premise on `pre ++ post`. The
  other direction needs one: a declaration of `pre ++ post` may name an added
  one, and then it is invalid without it.

Two limits read the whole environment. It has at most 4096 entries, which each
statement names. It has at most `Limits.dimensionBases` base dimensions, which
the check of each base dimension tests, so valid added declarations respect
that limit. -/
namespace VastitasOracle.EnvironmentWeakening

open VastitasKernel VastitasKernel.Indexed
open VastitasOracle.DeclarationExtension
open VastitasOracle.SmoothMetricWeakening
open VastitasOracle.ClassRanks
open VastitasOracle.FrameWeakening (FrameDeclaration frame_weakening_entry)
open VastitasOracle.NatureWeakening (NatureCheck NaturePackageDeclaration NatureExtension natureExtension_insert)
open VastitasOracle.MetricWeakening (MetricCheck)
open VastitasOracle.SpectralWeakening (SpectralDeclaration NamesNoSpectral spectral_weakening_entry)
open VastitasOracle.GluingWeakening (GluingDeclaration entryValid_gluing_insertion)

/-! ## From entries to environments -/

section General

variable {pre extra post : Environment}

theorem bounded_remove (bounded : (pre ++ extra ++ post).length ≤ 4096) : (pre ++ post).length ≤ 4096 := by
  simp only [List.length_append] at bounded ⊢
  omega

theorem unique_remove (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) :
    ((pre ++ post).map Entry.id).Nodup := by
  refine List.Sublist.nodup (List.Sublist.map Entry.id ?_) unique
  exact List.Sublist.append_right (List.sublist_append_left pre extra) post

theorem mem_insert {entry : Entry} :
    entry ∈ pre ++ extra ++ post ↔ entry ∈ pre ++ post ∨ entry ∈ extra := by
  simp only [List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)

/-- Valid entries of the larger environment make it valid, when they are valid
for the ranks of the smaller one. -/
theorem environment_of_entries (other : ∀ entry ∈ extra, ¬ ClassificationDeclaration entry.declaration)
    (bounded : (pre ++ extra ++ post).length ≤ 4096) (unique : ((pre ++ extra ++ post).map Entry.id).Nodup)
    (kept : ∀ entry ∈ pre ++ post, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post)))
    (added : ∀ entry ∈ extra, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post))) :
    (pre ++ extra ++ post).Valid where
  bounded := bounded
  unique := unique
  declarations entry member := by
    rw [classRanks_insert_nonclassification other]
    exact (mem_insert.mp member).elim (kept entry) (added entry)

/-- The whole-environment statement from the statement about one entry: the
entries of `pre ++ post` keep their validity for every table of ranks. -/
theorem environment_insert_iff (other : ∀ entry ∈ extra, ¬ ClassificationDeclaration entry.declaration)
    (same : ((pre ++ extra ++ post).map Entry.id).Nodup → ∀ entry ∈ pre ++ post, ∀ ranks,
      entry.Valid (pre ++ extra ++ post) ranks ↔ entry.Valid (pre ++ post) ranks) :
    (pre ++ extra ++ post).Valid ↔
      (pre ++ post).Valid ∧ (pre ++ extra ++ post).length ≤ 4096 ∧
        ((pre ++ extra ++ post).map Entry.id).Nodup ∧
        ∀ entry ∈ extra, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post)) := by
  constructor
  · intro valid
    have declarations := valid.declarations
    rw [classRanks_insert_nonclassification other] at declarations
    exact ⟨⟨bounded_remove valid.bounded, unique_remove valid.unique, fun entry member =>
        (same valid.unique entry member _).mp (declarations entry (mem_insert.mpr (.inl member)))⟩,
      valid.bounded, valid.unique, fun entry member => declarations entry (mem_insert.mpr (.inr member))⟩
  · rintro ⟨valid, bounded, unique, added⟩
    exact environment_of_entries other bounded unique
      (fun entry member => (same unique entry member _).mpr (valid.declarations entry member)) added

/-- One entry, each environment with its own ranks. -/
theorem entry_ranks_iff (other : ∀ entry ∈ extra, ¬ ClassificationDeclaration entry.declaration) {entry : Entry}
    (same : ∀ ranks, entry.Valid (pre ++ extra ++ post) ranks ↔ entry.Valid (pre ++ post) ranks) :
    entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ extra ++ post)) ↔
      entry.Valid (pre ++ post) (classRanks (pre ++ post)) := by
  rw [classRanks_insert_nonclassification other]
  exact same _

end General

/-! ## No profile declaration is a classification -/

theorem frame_other {declaration : Declaration} (kind : FrameDeclaration declaration) :
    ¬ ClassificationDeclaration declaration := by
  cases declaration <;> simp_all [FrameDeclaration, ClassificationDeclaration]

theorem nature_other {declaration : Declaration} (kind : NaturePackageDeclaration declaration) :
    ¬ ClassificationDeclaration declaration := by
  cases declaration <;> simp_all [NaturePackageDeclaration, ClassificationDeclaration]

theorem metric_other {declaration : Declaration} (kind : MetricDeclaration declaration) :
    ¬ ClassificationDeclaration declaration := by
  cases declaration <;> simp_all [MetricDeclaration, ClassificationDeclaration]

theorem spectral_other {declaration : Declaration} (kind : SpectralDeclaration declaration) :
    ¬ ClassificationDeclaration declaration := by
  cases declaration <;> simp_all [SpectralDeclaration, ClassificationDeclaration]

theorem gluing_other {declaration : Declaration} (kind : GluingDeclaration declaration) :
    ¬ ClassificationDeclaration declaration := by
  cases declaration <;> simp_all [GluingDeclaration, ClassificationDeclaration]

section Profiles

variable {pre extra post : Environment}

/-! ## Frames -/

theorem entryValid_frame_ranks (frames : ∀ entry ∈ extra, FrameDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (entry : Entry) :
    entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ extra ++ post)) ↔
      entry.Valid (pre ++ post) (classRanks (pre ++ post)) :=
  entry_ranks_iff (fun entry member => frame_other (frames entry member))
    fun ranks => (frame_weakening_entry frames unique ranks entry).2

/-- **Frame weakening of whole environments (C13, #770).** An environment with
frame declarations at any position is valid exactly when the environment
without them is valid, the ids are unique, the length is within the limit, and
each frame declaration is valid in the environment without them. -/
theorem environment_frame_insertion (frames : ∀ entry ∈ extra, FrameDeclaration entry.declaration) :
    (pre ++ extra ++ post).Valid ↔
      (pre ++ post).Valid ∧ (pre ++ extra ++ post).length ≤ 4096 ∧
        ((pre ++ extra ++ post).map Entry.id).Nodup ∧
        ∀ entry ∈ extra, entry.Valid (pre ++ post) (classRanks (pre ++ post)) := by
  rw [environment_insert_iff (fun entry member => frame_other (frames entry member))
    fun unique entry _ ranks => (frame_weakening_entry frames unique ranks entry).2]
  constructor
  · rintro ⟨valid, bounded, unique, added⟩
    exact ⟨valid, bounded, unique, fun entry member =>
      (frame_weakening_entry frames unique _ entry).2.mp (added entry member)⟩
  · rintro ⟨valid, bounded, unique, added⟩
    exact ⟨valid, bounded, unique, fun entry member =>
      (frame_weakening_entry frames unique _ entry).2.mpr (added entry member)⟩

/-! ## Nature declarations -/

theorem entryValid_nature_ranks (nature : ∀ entry ∈ extra, NaturePackageDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) {entry : Entry}
    (other : ¬ NatureCheck entry.declaration) :
    entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ extra ++ post)) ↔
      entry.Valid (pre ++ post) (classRanks (pre ++ post)) :=
  entry_ranks_iff (fun entry member => nature_other (nature entry member))
    fun ranks => NatureWeakening.entryValid_of_extension (natureExtension_insert nature unique) ranks other

/-- **Nature weakening of whole environments (C17, #770).** A program without
nature declarations, extended by declarations of the nature packages at any
position, is valid exactly when the program itself is valid, the ids are
unique, the length is within the limit, and each added declaration is valid. -/
theorem environment_nature_insertion (nature : ∀ entry ∈ extra, NaturePackageDeclaration entry.declaration)
    (std : ∀ entry ∈ pre ++ post, ¬ NatureCheck entry.declaration) :
    (pre ++ extra ++ post).Valid ↔
      (pre ++ post).Valid ∧ (pre ++ extra ++ post).length ≤ 4096 ∧
        ((pre ++ extra ++ post).map Entry.id).Nodup ∧
        ∀ entry ∈ extra, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post)) :=
  environment_insert_iff (fun entry member => nature_other (nature entry member))
    fun unique entry member ranks =>
      NatureWeakening.entryValid_of_extension (natureExtension_insert nature unique) ranks (std entry member)

/-! ## Metrics -/

theorem entryValid_metric_ranks (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) {entry : Entry}
    (other : ¬ MetricCheck entry.declaration) :
    entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ extra ++ post)) ↔
      entry.Valid (pre ++ post) (classRanks (pre ++ post)) :=
  entry_ranks_iff (fun entry member => metric_other (metric entry member))
    fun ranks => MetricWeakening.entryValid_metric_insertion metric unique ranks other

/-- **Metric weakening of whole environments (#770).** A program without
metrics, evidence and physical metrics, extended by metric declarations at any
position, is valid exactly when the program itself is valid, the ids are
unique, the length is within the limit, and each added declaration is valid. -/
theorem environment_metric_insertion (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration)
    (free : ∀ entry ∈ pre ++ post, ¬ MetricCheck entry.declaration) :
    (pre ++ extra ++ post).Valid ↔
      (pre ++ post).Valid ∧ (pre ++ extra ++ post).length ≤ 4096 ∧
        ((pre ++ extra ++ post).map Entry.id).Nodup ∧
        ∀ entry ∈ extra, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post)) :=
  environment_insert_iff (fun entry member => metric_other (metric entry member))
    fun unique entry member ranks =>
      MetricWeakening.entryValid_metric_insertion metric unique ranks (free entry member)

/-- **Valid metric declarations keep a valid environment valid (#770)**,
whatever metrics it has. -/
theorem environment_metric_mono (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration)
    (valid : (pre ++ post).Valid) (bounded : (pre ++ extra ++ post).length ≤ 4096)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup)
    (added : ∀ entry ∈ extra, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post))) :
    (pre ++ extra ++ post).Valid :=
  environment_of_entries (fun entry member => metric_other (metric entry member)) bounded unique
    (fun entry member => MetricWeakening.entryValid_metric_mono metric unique _ (valid.declarations entry member))
    added

/-! ## Spectral declarations -/

theorem entryValid_spectral_ranks (spectral : ∀ entry ∈ extra, SpectralDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) {entry : Entry}
    (other : NamesNoSpectral entry.declaration) :
    entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ extra ++ post)) ↔
      entry.Valid (pre ++ post) (classRanks (pre ++ post)) :=
  entry_ranks_iff (fun entry member => spectral_other (spectral entry member))
    fun ranks => (spectral_weakening_entry spectral unique ranks other).2

/-- **Spectral weakening of whole environments (#770).** The same for a program
whose declarations name no spectral declaration, extended by free modules,
fields, spectra, branches and transition averages. -/
theorem environment_spectral_insertion (spectral : ∀ entry ∈ extra, SpectralDeclaration entry.declaration)
    (free : ∀ entry ∈ pre ++ post, NamesNoSpectral entry.declaration) :
    (pre ++ extra ++ post).Valid ↔
      (pre ++ post).Valid ∧ (pre ++ extra ++ post).length ≤ 4096 ∧
        ((pre ++ extra ++ post).map Entry.id).Nodup ∧
        ∀ entry ∈ extra, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post)) :=
  environment_insert_iff (fun entry member => spectral_other (spectral entry member))
    fun unique entry member ranks => (spectral_weakening_entry spectral unique ranks (free entry member)).2

/-! ## Gluing declarations -/

theorem entryValid_gluing_ranks (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) {entry : Entry}
    (other : ¬ GluingDeclaration entry.declaration) :
    entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ extra ++ post)) ↔
      entry.Valid (pre ++ post) (classRanks (pre ++ post)) :=
  entry_ranks_iff (fun entry member => gluing_other (gluing entry member))
    fun ranks => entryValid_gluing_insertion gluing unique ranks other

/-- **Gluing weakening of whole environments (#770).** The same for a program
without gluing declarations, extended by gluing declarations. -/
theorem environment_gluing_insertion (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration)
    (free : ∀ entry ∈ pre ++ post, ¬ GluingDeclaration entry.declaration) :
    (pre ++ extra ++ post).Valid ↔
      (pre ++ post).Valid ∧ (pre ++ extra ++ post).length ≤ 4096 ∧
        ((pre ++ extra ++ post).map Entry.id).Nodup ∧
        ∀ entry ∈ extra, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post)) :=
  environment_insert_iff (fun entry member => gluing_other (gluing entry member))
    fun unique entry member ranks => entryValid_gluing_insertion gluing unique ranks (free entry member)

end Profiles

/-! ## Nature declarations keep every valid entry valid

A nature check names other nature declarations. A valid one names declared
ones, and a declared entry is the same entry in the larger environment. The
one check that reads the whole environment is the bound on the number of base
dimensions. -/

section Nature

variable {small big : Environment} (ext : NatureExtension small big)
include ext

theorem lookup_of_found {id : DeclId} (found : (lookup small id).isSome = true) : lookup big id = lookup small id :=
  lookup_of_isSome ext.metricOrNature found

-- A view that is defined in `small` has the same value in `big`.
local macro "declared_view" ext:term:max view:ident id:term:max declared:ident : tactic => `(tactic| (
  have found : (lookup small $id).isSome = true := by
    unfold $view at $declared:ident
    split at $declared:ident <;> simp_all
  simp only [$view:ident, lookup_of_found $ext found]))

theorem quantityDimension_declared {id : DeclId} (declared : (quantityDimension? small id).isSome = true) :
    quantityDimension? big id = quantityDimension? small id := by
  declared_view ext quantityDimension? id declared

theorem readingData_declared {id : DeclId} (declared : (readingData? small id).isSome = true) :
    readingData? big id = readingData? small id := by
  declared_view ext readingData? id declared

theorem scaleData_declared {id : DeclId} (declared : (scaleData? small id).isSome = true) :
    scaleData? big id = scaleData? small id := by
  declared_view ext scaleData? id declared

theorem conventionData_declared {id : DeclId} (declared : (conventionData? small id).isSome = true) :
    conventionData? big id = conventionData? small id := by
  declared_view ext conventionData? id declared

theorem modelData_declared {id : DeclId} (declared : (modelData? small id).isSome = true) :
    modelData? big id = modelData? small id := by
  declared_view ext modelData? id declared

theorem calibrationData_declared {id : DeclId} (declared : (calibrationData? small id).isSome = true) :
    calibrationData? big id = calibrationData? small id := by
  declared_view ext calibrationData? id declared

theorem datasetData_declared {id : DeclId} (declared : (datasetData? small id).isSome = true) :
    datasetData? big id = datasetData? small id := by
  declared_view ext datasetData? id declared

theorem isBaseDimension_declared {id : DeclId} (declared : isBaseDimension small id = true) :
    isBaseDimension big id = true := by
  have found : (lookup small id).isSome = true := by
    unfold isBaseDimension at declared
    split at declared <;> simp_all
  simpa only [isBaseDimension, lookup_of_found ext found] using declared

theorem canonicalDimension_declared {dimension : DimensionVector}
    (canonical : NatureDimension.canonicalDimension small dimension = true) :
    NatureDimension.canonicalDimension big dimension = true := by
  simp only [NatureDimension.canonicalDimension, Bool.and_eq_true, List.all_eq_true] at canonical ⊢
  exact ⟨fun factor member =>
    ⟨⟨isBaseDimension_declared ext (canonical.1 factor member).1.1, (canonical.1 factor member).1.2⟩,
      (canonical.1 factor member).2⟩, canonical.2⟩

/-- A family of the representation that a check asks for is declared, so the
check of its application is the same. -/
theorem familyApplication_declared {family object : DeclId} {representation : FamilyRepresentation}
    (declared : (familyRepresentation small family == some representation) = true) :
    familyRepresentation big family = familyRepresentation small family ∧
      validApplication big ⟨family, [.object (.global object)]⟩ =
        validApplication small ⟨family, [.object (.global object)]⟩ :=
  ⟨by simp only [familyRepresentation, lookup_of_found ext (found_of_familyRepresentation declared)],
    validApplication_mk_of_found ext.metricOrNature (found_of_familyRepresentation declared)⟩

omit ext in
/-- A step that keeps every defined value keeps a defined list of values. -/
theorem mapM_declared {α β : Type} {f g : α → Option β} (keeps : ∀ a b, f a = some b → g a = some b)
    {items : List α} {results : List β} (defined : items.mapM f = some results) : items.mapM g = some results := by
  induction items generalizing results with
  | nil => simpa using defined
  | cons a items ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at defined ⊢
    obtain ⟨b, first, rest, tail, result⟩ := defined
    exact ⟨b, keeps a b first, rest, ih tail, result⟩

theorem quantityDimension_some {id : DeclId} {dimension : DimensionVector}
    (declared : quantityDimension? small id = some dimension) : quantityDimension? big id = some dimension := by
  rw [quantityDimension_declared ext (by rw [declared]; rfl), declared]

theorem scaleData_some {id : DeclId} {data : DeclId × Rat} (declared : scaleData? small id = some data) :
    scaleData? big id = some data := by
  rw [scaleData_declared ext (by rw [declared]; rfl), declared]

theorem scaleValue_some {scale : DeclId} {value : Rat × DimensionVector}
    (declared : NatureDimension.scaleValue small scale = some value) :
    NatureDimension.scaleValue big scale = some value := by
  simp only [NatureDimension.scaleValue, Option.bind_eq_bind, Option.bind_eq_some_iff] at declared ⊢
  obtain ⟨data, found, guarded, valid, dimension, quantity, result⟩ := declared
  exact ⟨data, scaleData_some ext found, guarded, valid, dimension, quantityDimension_some ext quantity, result⟩

theorem scaleMonomialValue_some {monomial : ScaleMonomial} {value : Rat × DimensionVector}
    (declared : NatureDimension.scaleMonomialValue small monomial = some value) :
    NatureDimension.scaleMonomialValue big monomial = some value := by
  simp only [NatureDimension.scaleMonomialValue, Option.bind_eq_bind, Option.bind_eq_some_iff] at declared ⊢
  obtain ⟨u₁, h₁, u₂, h₂, u₃, h₃, u₄, h₄, scales, found, rest⟩ := declared
  exact ⟨u₁, h₁, u₂, h₂, u₃, h₃, u₄, h₄, scales, mapM_declared (fun _ _ => scaleValue_some ext) found, rest⟩

theorem entryValues_some {n : Nat} {quantities : List DeclId} {entries : PhysicalGram}
    {values : List (List (Rat × DimensionVector))}
    (declared : NatureDimension.entryValues small n quantities entries = some values) :
    NatureDimension.entryValues big n quantities entries = some values := by
  cases entries with
  | euclidean => exact declared
  | gram rows =>
    simp only [NatureDimension.entryValues, Option.bind_eq_bind, Option.bind_eq_some_iff] at declared ⊢
    obtain ⟨guarded, square, found⟩ := declared
    exact ⟨guarded, square, mapM_declared (fun _ _ => mapM_declared fun _ _ => scaleMonomialValue_some ext) found⟩
  | normalized scales =>
    simp only [NatureDimension.entryValues, Option.bind_eq_bind, Option.bind_eq_some_iff] at declared ⊢
    obtain ⟨guarded, square, diagonal, found, result⟩ := declared
    refine ⟨guarded, square, diagonal, mapM_declared (fun pair value => ?_) found, result⟩
    simp only [Option.bind_eq_some_iff]
    rintro ⟨data, scale, kind, same, magnitude, valued, rest⟩
    exact ⟨data, scaleData_some ext scale, kind, same, magnitude, scaleValue_some ext valued, rest⟩

theorem checkReading_mono {family object : DeclId} {quantities : List DeclId}
    (valid : NatureDimension.checkReading small family object quantities = true) :
    NatureDimension.checkReading big family object quantities = true := by
  simp only [NatureDimension.checkReading, isReadingFamily, NatureDimension.declaredAt, Bool.and_eq_true,
    List.all_eq_true] at valid ⊢
  obtain ⟨⟨⟨reading, application⟩, dimension⟩, declared⟩ := valid
  have same := familyApplication_declared ext (object := object) reading
  rw [same.1, same.2, smoothDimension_append ext.profile]
  exact ⟨⟨⟨reading, application⟩, dimension⟩, fun quantity member => by
    rw [quantityDimension_declared ext (declared quantity member)]
    exact declared quantity member⟩

theorem checkScale_mono {quantity : DeclId} {magnitude : Rat}
    (valid : NatureDimension.checkScale small quantity magnitude = true) :
    NatureDimension.checkScale big quantity magnitude = true := by
  simp only [NatureDimension.checkScale, Bool.and_eq_true] at valid ⊢
  rw [quantityDimension_declared ext valid.1]
  exact valid

theorem checkPhysicalMetric_mono {family object metric reading : DeclId} {value : Option DimensionVector}
    {entries : PhysicalGram}
    (valid : NatureDimension.checkPhysicalMetric small family object metric reading value entries = true) :
    NatureDimension.checkPhysicalMetric big family object metric reading value entries = true := by
  simp only [NatureDimension.checkPhysicalMetric, isPhysicalMetricFamily, NatureDimension.declaredAt,
    Bool.and_eq_true] at valid ⊢
  obtain ⟨⟨⟨physical, application⟩, canonical⟩, checked⟩ := valid
  have same := familyApplication_declared ext (object := object) physical
  rw [same.1, same.2, NatureWeakening.metricData_append ext]
  refine ⟨⟨⟨physical, application⟩, ?_⟩, ?_⟩
  · cases value with
    | none => rfl
    | some dimension => exact canonicalDimension_declared ext canonical
  · cases metricFound : metricData? small metric with
    | none => simp [metricFound] at checked
    | some metricData =>
      cases readingFound : readingData? small reading with
      | none => simp [metricFound, readingFound] at checked
      | some readingData =>
        rw [readingData_declared ext (by rw [readingFound]; rfl), readingFound]
        simp only [metricFound, readingFound, Bool.and_eq_true] at checked ⊢
        refine ⟨checked.1, ?_⟩
        have checked := checked.2
        cases quantities : readingData.2.2.mapM (quantityDimension? small) with
        | none => simp [quantities] at checked
        | some dimensions =>
          cases values : NatureDimension.entryValues small metricData.2.1 readingData.2.2 entries with
          | none => simp [quantities, values] at checked
          | some evaluated =>
            rw [mapM_declared (fun _ _ => quantityDimension_some ext) quantities, entryValues_some ext values]
            simpa only [quantities, values] using checked

/-- The family and object of a nature declaration of Stage 6. -/
theorem declaredAt_mono {family object : DeclId} {representation : FamilyRepresentation}
    (valid : SpectralDeclarations.declaredAt small (familyRepresentation small family == some representation) family
      object = true) :
    SpectralDeclarations.declaredAt big (familyRepresentation big family == some representation) family object =
      true := by
  simp only [SpectralDeclarations.declaredAt, Bool.and_eq_true] at valid ⊢
  have same := familyApplication_declared ext (object := object) valid.1.1
  rw [same.1, same.2, smoothDimension_append ext.profile]
  exact valid

theorem prediction_declared {model : DeclId} (declared : (modelData? small model).isSome = true) :
    NatureErrorbar.prediction? big model = NatureErrorbar.prediction? small model := by
  simp only [NatureErrorbar.prediction?, modelData_declared ext declared, transitionAverageData_append ext.profile,
    branchData_append ext.profile]

theorem checkModel_mono {family object hamiltonian reading convention : DeclId} {prepare observe : Nat}
    {predicts : DeclId} {regime : String}
    (valid : NatureModel.checkModel small family object hamiltonian reading convention prepare observe predicts
      regime = true) :
    NatureModel.checkModel big family object hamiltonian reading convention prepare observe predicts regime = true := by
  simp only [NatureModel.checkModel, isModelFamily, Bool.and_eq_true] at valid ⊢
  obtain ⟨⟨⟨⟨declared, field⟩, readings⟩, conventions⟩, average⟩ := valid
  refine ⟨⟨⟨⟨declaredAt_mono ext declared, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa only [endomorphismData_append ext.profile, freeModuleData_append ext.profile] using field
  · have found : (readingData? small reading).isSome = true := by
      cases found : readingData? small reading with
      | none => simp [found] at readings
      | some _ => rfl
    simpa only [readingData_declared ext found] using readings
  · simpa only [conventionData_declared ext conventions] using conventions
  · simpa only [NatureModel.predictsAverage, transitionAverageData_append ext.profile, branchData_append ext.profile,
      spectrumData_append ext.profile] using average

theorem checkCalibration_mono {family object : DeclId} {parameters : List (Nat × Measured)}
    {method : CalibrationMethod} {reference revision : String}
    (valid : NatureErrorbar.checkCalibration small family object parameters method reference revision = true) :
    NatureErrorbar.checkCalibration big family object parameters method reference revision = true := by
  simp only [NatureErrorbar.checkCalibration, isCalibrationFamily, Bool.and_eq_true] at valid ⊢
  exact ⟨declaredAt_mono ext valid.1, by simpa only [smoothDimension_append ext.profile] using valid.2⟩

theorem checkDataset_mono {family object model calibration : DeclId} {coverage : Rat} {points : List DataPoint}
    (valid : NatureErrorbar.checkDataset small family object model calibration coverage points = true) :
    NatureErrorbar.checkDataset big family object model calibration coverage points = true := by
  simp only [NatureErrorbar.checkDataset, isDatasetFamily, Bool.and_eq_true] at valid ⊢
  refine ⟨⟨⟨⟨declaredAt_mono ext valid.1.1.1.1, valid.1.1.1.2⟩, valid.1.1.2⟩, valid.1.2⟩, ?_⟩
  have checked := valid.2
  have modelFound : (modelData? small model).isSome = true := by
    cases found : modelData? small model with
    | none => simp [found] at checked
    | some _ => rfl
  have calibrationFound : (calibrationData? small calibration).isSome = true := by
    cases found : calibrationData? small calibration with
    | none => simp [found] at checked
    | some _ => rfl
  simpa only [smoothDimension_append ext.profile, modelData_declared ext modelFound,
    calibrationData_declared ext calibrationFound, prediction_declared ext modelFound] using checked

theorem checkComparison_mono {family object dataset calibration : DeclId} {fingerprint : String} {verdict : Verdict}
    (valid : NatureErrorbar.checkComparison small family object dataset calibration fingerprint verdict = true) :
    NatureErrorbar.checkComparison big family object dataset calibration fingerprint verdict = true := by
  simp only [NatureErrorbar.checkComparison, isComparisonFamily, Bool.and_eq_true] at valid ⊢
  refine ⟨declaredAt_mono ext valid.1, ?_⟩
  have checked := valid.2
  cases coordinates : smoothCoordinates? small object with
  | none => simp [coordinates] at checked
  | some names =>
    cases datasetFound : datasetData? small dataset with
    | none => simp [coordinates, datasetFound] at checked
    | some data =>
      cases calibrationFound : calibrationData? small calibration with
      | none => simp [coordinates, datasetFound, calibrationFound] at checked
      | some calibrated =>
        rw [smoothCoordinates_append ext.profile, coordinates,
          datasetData_declared ext (by rw [datasetFound]; rfl), datasetFound,
          calibrationData_declared ext (by rw [calibrationFound]; rfl), calibrationFound]
        simp only [coordinates, datasetFound, calibrationFound, Bool.and_eq_true] at checked ⊢
        refine ⟨checked.1, ?_⟩
        have predicted := checked.2
        have modelFound : (modelData? small data.2.2.1).isSome = true := by
          cases found : modelData? small data.2.2.1 with
          | none => simp [NatureErrorbar.prediction?, found] at predicted
          | some _ => rfl
        simpa only [prediction_declared ext modelFound] using predicted

/-- **A valid entry stays valid.** A nature extension keeps every valid entry
valid, nature declarations included, when it respects the bound on the number
of base dimensions. -/
theorem entryValid_nature_of_extension (ranks : List (DeclId × Nat)) {entry : Entry}
    (bases : entry.declaration = .baseDimension → NatureDimension.checkBaseDimension big = true)
    (valid : entry.Valid small ranks) : entry.Valid big ranks := by
  by_cases check : NatureCheck entry.declaration
  · obtain ⟨id, declaration⟩ := entry
    cases declaration with
    | baseDimension => exact bases rfl
    | quantity dimension => exact canonicalDimension_declared ext valid
    | reading family object quantities => exact checkReading_mono ext valid
    | scale quantity magnitude => exact checkScale_mono ext valid
    | physicalMetric family object metric reading value entries => exact checkPhysicalMetric_mono ext valid
    | convention value => rfl
    | model family object hamiltonian reading convention prepare observe predicts regime =>
      exact checkModel_mono ext valid
    | calibration family object parameters method reference revision => exact checkCalibration_mono ext valid
    | dataset family object model calibration coverage points => exact checkDataset_mono ext valid
    | comparison family object dataset calibration fingerprint verdict => exact checkComparison_mono ext valid
    | _ => exact check.elim
  · exact (NatureWeakening.entryValid_of_extension ext ranks check).mpr valid

end Nature

/-- Without an added base dimension the bound on their number is the same
check. -/
theorem baseDimensions_insert {pre extra post : Environment}
    (none : ∀ entry ∈ extra, entry.declaration ≠ .baseDimension) :
    NatureDimension.baseDimensions (pre ++ extra ++ post) = NatureDimension.baseDimensions (pre ++ post) := by
  have added : NatureDimension.baseDimensions extra = [] := by
    unfold NatureDimension.baseDimensions
    rw [List.filterMap_eq_nil_iff]
    intro entry member
    have kind := none entry member
    cases h : entry.declaration <;> simp_all
  simp only [NatureDimension.baseDimensions, List.filterMap_append] at added ⊢
  rw [added, List.append_nil]

/-- **Valid nature declarations keep a valid environment valid (#770)**,
whatever nature declarations it has. -/
theorem environment_nature_mono {pre extra post : Environment}
    (nature : ∀ entry ∈ extra, NaturePackageDeclaration entry.declaration)
    (valid : (pre ++ post).Valid) (bounded : (pre ++ extra ++ post).length ≤ 4096)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup)
    (added : ∀ entry ∈ extra, entry.Valid (pre ++ extra ++ post) (classRanks (pre ++ post))) :
    (pre ++ extra ++ post).Valid := by
  refine environment_of_entries (fun entry member => nature_other (nature entry member)) bounded unique
    (fun entry member => ?_) added
  have kept := valid.declarations entry member
  refine entryValid_nature_of_extension (natureExtension_insert nature unique) _ (fun base => ?_) kept
  by_cases more : ∃ entry ∈ extra, entry.declaration = .baseDimension
  · obtain ⟨entry', member', base'⟩ := more
    have checked := added entry' member'
    simpa only [Entry.Valid, base'] using checked
  · have same := baseDimensions_insert (pre := pre) (post := post) fun entry member base => more ⟨entry, member, base⟩
    simp only [Entry.Valid, base] at kept
    simpa only [NatureDimension.checkBaseDimension, same] using kept

end VastitasOracle.EnvironmentWeakening
