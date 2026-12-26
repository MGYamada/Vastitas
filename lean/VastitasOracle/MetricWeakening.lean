import VastitasOracle.GluingWeakening

set_option autoImplicit false

/-! **Metric weakening of declarations (#770).** `SmoothMetricWeakening` (C12)
states what metric declarations change of the bindings. This module states what
they change of the declarations.

Three checks read a metric declaration (`MetricCheck`): a metric names its
`metric_form` family, an evidence declaration names its metric, and so does a
physical metric. For metric declarations `extra` (`MetricDeclaration`, valid or
not) at any position of an environment `pre ++ extra ++ post` with unique ids:

- **every other entry** has the same validity (`entryValid_metric_insertion`,
  `validEntry_metric_insertion`), for every table of class ranks;
- **every entry**, a metric check included, that is valid without the added
  declarations is valid with them (`entryValid_metric_mono`). The converse
  does not hold for a metric check: it may name an added declaration.

At the end of an environment the first statement holds with no hypothesis on
ids (`entryValid_metric_weakening`). -/
namespace VastitasOracle.MetricWeakening

open VastitasKernel VastitasKernel.Indexed VastitasKernel.Indexed.Core
open VastitasOracle.DeclarationExtension
open VastitasOracle.SmoothMetricWeakening

/-- A declaration whose check reads a metric declaration. -/
def MetricCheck : Declaration → Prop
  | .metric .. | .metricEvidence .. | .physicalMetric .. => True
  | _ => False

/-- `big` extends `small` by metric declarations, and the two environments
agree on the two views that read the entry list, the coefficient kinds of the
implementations and the base dimensions. -/
structure MetricEntryExtension (small big : Environment) : Prop where
  lookup : Extension MetricDeclaration small big
  coefficients : ∀ marker kind, coefficientConsistent big marker kind = coefficientConsistent small marker kind
  baseDimensions : NatureDimension.baseDimensions big = NatureDimension.baseDimensions small

theorem MetricEntryExtension.metricOrNature {small big : Environment} (ext : MetricEntryExtension small big) :
    Extension MetricOrNatureDeclaration small big :=
  MetricExtension.metricOrNature ext.lookup

theorem MetricEntryExtension.profile {small big : Environment} (ext : MetricEntryExtension small big) :
    Extension ProfileDeclaration small big :=
  ext.metricOrNature.profile

/-- Metric declarations are invisible to the gluing checks of Stage 7. -/
theorem metric_invisible : ∀ declaration, MetricDeclaration declaration →
    GluingWeakening.GluingInvisible declaration := by
  intro declaration kind
  cases declaration <;> simp_all [MetricDeclaration, GluingWeakening.GluingInvisible]

section Extension

variable {small big : Environment} (ext : MetricEntryExtension small big)
include ext

/-! ### Views that treat a metric declaration as a missing one -/

-- On an inherited entry a view is unchanged; on an added metric declaration it
-- agrees with `none`.
local macro "added_view" ext:term:max view:ident id:term:max : tactic => `(tactic| (
  rcases MetricEntryExtension.lookup $ext $id with same | ⟨absent, declaration, found, kind⟩
  · simp only [$view:ident, same]
  · simp only [$view:ident, absent, found]
    cases declaration <;> simp_all [MetricDeclaration]))

/-- A `metric_form` family is the only family that a metric extension adds. -/
theorem familyRepresentation_append (id : DeclId) {representation : FamilyRepresentation}
    (other : representation ≠ .metricForm) :
    (familyRepresentation big id == some representation) = (familyRepresentation small id == some representation) := by
  rcases ext.lookup id with same | ⟨absent, declaration, found, kind⟩
  · simp only [familyRepresentation, same]
  · simp only [familyRepresentation, absent, found]
    cases declaration <;> simp_all [MetricDeclaration]
    exact Ne.symm other

theorem isBaseDimension_append (id : DeclId) : isBaseDimension big id = isBaseDimension small id := by
  added_view ext isBaseDimension id

theorem quantityDimension_append (id : DeclId) : quantityDimension? big id = quantityDimension? small id := by
  added_view ext quantityDimension? id

theorem readingData_append (id : DeclId) : readingData? big id = readingData? small id := by
  added_view ext readingData? id

theorem scaleData_append (id : DeclId) : scaleData? big id = scaleData? small id := by
  added_view ext scaleData? id

theorem conventionData_append (id : DeclId) : conventionData? big id = conventionData? small id := by
  added_view ext conventionData? id

theorem modelData_append (id : DeclId) : modelData? big id = modelData? small id := by
  added_view ext modelData? id

theorem calibrationData_append (id : DeclId) : calibrationData? big id = calibrationData? small id := by
  added_view ext calibrationData? id

theorem datasetData_append (id : DeclId) : datasetData? big id = datasetData? small id := by
  added_view ext datasetData? id

/-! ### Applications behind the guard of their family

`validApplication` can see an added `metric_form` family. Every check outside
`MetricCheck` first tests that the family has another representation, so the
family is an entry of `small`. -/

theorem guardedApplication_append (family object : DeclId) {representation : FamilyRepresentation}
    (other : representation ≠ .metricForm) :
    (familyRepresentation big family == some representation &&
        validApplication big ⟨family, [.object (.global object)]⟩) =
      (familyRepresentation small family == some representation &&
        validApplication small ⟨family, [.object (.global object)]⟩) := by
  rw [familyRepresentation_append ext family other]
  cases found : familyRepresentation small family == some representation
  · rfl
  · rw [validApplication_mk_of_found ext.metricOrNature (found_of_familyRepresentation found)]

theorem declaredAt_append {representation : FamilyRepresentation} (other : representation ≠ .metricForm)
    (family object : DeclId) :
    SpectralDeclarations.declaredAt big (familyRepresentation big family == some representation) family object =
      SpectralDeclarations.declaredAt small (familyRepresentation small family == some representation) family
        object := by
  simp only [SpectralDeclarations.declaredAt, guardedApplication_append ext family object other,
    smoothDimension_append ext.profile]

/-! ### Declarations that read no metric -/

theorem representationValid_append (marker : DeclId) (capabilities : List Capability)
    (representation : Representation) :
    representation.Valid big marker capabilities ↔ representation.Valid small marker capabilities := by
  cases representation <;>
    simp only [Representation.Valid, ext.coefficients, scalarBaseProfile_append ext.profile]

theorem lookup_classification_iff (id : DeclId) (parents implementations : List DeclId) :
    lookup big id = some (.classification parents implementations) ↔
      lookup small id = some (.classification parents implementations) := by
  rcases ext.lookup id with same | ⟨absent, declaration, found, kind⟩
  · rw [same]
  · rw [absent, found]
    cases declaration <;> simp_all [MetricDeclaration]

/-- **Weakening of declaration validity.** A metric extension changes the
validity of no entry that is not a metric check, for every table of class
ranks. -/
theorem entryValid_of_extension (ranks : List (DeclId × Nat)) {entry : Entry}
    (other : ¬ MetricCheck entry.declaration) : entry.Valid big ranks ↔ entry.Valid small ranks := by
  have quantities : quantityDimension? big = quantityDimension? small := funext (quantityDimension_append ext)
  obtain ⟨id, declaration⟩ := entry
  cases declaration with
  | marker => exact Iff.rfl
  | finiteCarrier tags => exact Iff.rfl
  | finiteTable inputs output rows => simp only [Entry.Valid, finiteTable_append ext.profile]
  | exactGeometry c => simp only [Entry.Valid, funext (exactView_append ext.profile)]
  | categorySchema | functorSchema | isoSchema | natTransSchema | monadSchema => exact Iff.rfl
  | kleisliSchema | finiteKleisli | composableTable | finiteCategory | finiteOpposite | finiteFunctor | finiteIso
  | finiteNatTrans | finiteMonad => simp only [Entry.Valid, funext (categoryView_append ext.profile)]
  | implementation marker representation capabilities =>
    simp only [Entry.Valid, isMarker_append ext.profile, representationValid_append ext]
  | classification parents implementations =>
    simp only [Entry.Valid, implementationMarker_append ext.profile, lookup_classification_iff ext]
  | global implementation =>
    simp only [Entry.Valid, implementationMarker_append ext.profile, presentedImplementation_append ext.profile,
      smoothImplementation_append ext.profile]
  | family contract => exact familyValid_append ext.profile contract
  | affine implementation data => simp only [Entry.Valid, validAffine_append ext.profile]
  | smoothAffine implementation coordinates =>
    simp only [Entry.Valid, validSmoothAffine, smoothImplementation_append ext.profile]
  | metric | metricEvidence | physicalMetric => exact absurd trivial other
  | frame family object matrix inverse =>
    simp only [Entry.Valid, FrameDeclarations.checkFrame, isFrameFamily,
      guardedApplication_append ext family object (representation := .frame) (by decide),
      smoothDimension_append ext.profile]
  | baseDimension => simp only [Entry.Valid, NatureDimension.checkBaseDimension, ext.baseDimensions]
  | quantity dimension =>
    simp only [Entry.Valid, NatureDimension.checkQuantity, NatureDimension.canonicalDimension,
      isBaseDimension_append ext]
  | reading family object quantities' =>
    simp only [Entry.Valid, NatureDimension.checkReading, isReadingFamily, NatureDimension.declaredAt,
      guardedApplication_append ext family object (representation := .reading) (by decide),
      smoothDimension_append ext.profile, quantities]
  | scale quantity magnitude => simp only [Entry.Valid, NatureDimension.checkScale, quantities]
  | freeModule family object basis =>
    simp only [Entry.Valid, SpectralDeclarations.checkFreeModule, isFreeModuleFamily,
      declaredAt_append ext (representation := .freeModule) (by decide)]
  | endomorphism family object module rows symmetric =>
    simp only [Entry.Valid, SpectralDeclarations.checkEndomorphism, isEndomorphismFamily,
      declaredAt_append ext (representation := .endomorphism) (by decide), smoothDimension_append ext.profile,
      freeModuleData_append ext.profile]
  | spectrum family object endomorphism fiber certificate =>
    simp only [Entry.Valid, SpectralDeclarations.checkSpectrum, isSpectrumFamily,
      declaredAt_append ext (representation := .spectrum) (by decide), smoothCoordinates_append ext.profile,
      endomorphismData_append ext.profile, freeModuleData_append ext.profile]
  | branch family object spectrum localize witness exponent quotient =>
    simp only [Entry.Valid, SpectralDeclarations.checkBranch, isBranchFamily,
      declaredAt_append ext (representation := .branch) (by decide), smoothDimension_append ext.profile,
      spectrumData_append ext.profile, endomorphismData_append ext.profile]
  | transitionAverage family object branch source target numerator denominator certificate =>
    simp only [Entry.Valid, SpectralDeclarations.checkTransitionAverage, isTransitionAverageFamily,
      declaredAt_append ext (representation := .transitionAverage) (by decide), smoothDimension_append ext.profile,
      branchData_append ext.profile, spectrumData_append ext.profile, endomorphismData_append ext.profile]
  | convention value => simp only [Entry.Valid, NatureModel.checkConvention]
  | model family object hamiltonian reading convention prepare observe predicts regime =>
    simp only [Entry.Valid, NatureModel.checkModel, NatureModel.predictsAverage, isModelFamily,
      declaredAt_append ext (representation := .model) (by decide), endomorphismData_append ext.profile,
      freeModuleData_append ext.profile, readingData_append ext, conventionData_append ext,
      transitionAverageData_append ext.profile, branchData_append ext.profile, spectrumData_append ext.profile]
  | calibration family object parameters method reference revision =>
    simp only [Entry.Valid, NatureErrorbar.checkCalibration, isCalibrationFamily,
      declaredAt_append ext (representation := .calibration) (by decide), smoothDimension_append ext.profile]
  | dataset family object model calibration coverage points =>
    simp only [Entry.Valid, NatureErrorbar.checkDataset, NatureErrorbar.prediction?, isDatasetFamily,
      declaredAt_append ext (representation := .dataset) (by decide), smoothDimension_append ext.profile,
      modelData_append ext, calibrationData_append ext, transitionAverageData_append ext.profile,
      branchData_append ext.profile]
  | comparison family object dataset calibration fingerprint verdict =>
    simp only [Entry.Valid, NatureErrorbar.checkComparison, NatureErrorbar.prediction?, isComparisonFamily,
      declaredAt_append ext (representation := .comparison) (by decide), smoothCoordinates_append ext.profile,
      datasetData_append ext, calibrationData_append ext, modelData_append ext,
      transitionAverageData_append ext.profile, branchData_append ext.profile]
  -- The gluing checks of Stage 7 read no metric declaration (#878).
  | smoothOpen implementation data =>
    simp only [Entry.Valid, GluingWeakening.checkSmoothOpen_append ext.lookup metric_invisible]
  | glued implementation first second forward backward =>
    simp only [Entry.Valid, GluingWeakening.checkGlued_append ext.lookup metric_invisible]
  | cover object opens coefficients =>
    simp only [Entry.Valid, GluingWeakening.checkCover_append ext.lookup metric_invisible]
  | separated glued witness =>
    simp only [Entry.Valid, GluingWeakening.checkSeparated_append ext.lookup metric_invisible]
  | manifold glued dimension witness =>
    simp only [Entry.Valid, GluingWeakening.checkManifold_append ext.lookup metric_invisible]
  | projective glued homogeneous charts =>
    simp only [Entry.Valid, GluingWeakening.checkProjective_append ext.lookup metric_invisible]

/-! ### Every declaration, from the smaller environment to the larger one -/

/-- A metric that `small` declares is the same metric in `big`. -/
theorem metricData_of_isSome {metric : DeclId} (declared : (metricData? small metric).isSome = true) :
    metricData? big metric = metricData? small metric := by
  have found : (lookup small metric).isSome = true := by
    unfold metricData? at declared
    split at declared <;> simp_all
  simp only [metricData?, lookup_of_isSome ext.lookup found, smoothDimension_append ext.profile]

theorem validMetric_mono {family object : DeclId} {gram : SmoothRuntime.Matrix}
    (valid : validMetric small family object gram = true) : validMetric big family object gram = true := by
  have family' : isMetricFamily small family = true := by
    simp only [validMetric, Bool.and_eq_true] at valid
    exact valid.1.1.1.1
  have found : (lookup small family).isSome = true := by
    unfold isMetricFamily at family'
    split at family' <;> simp_all
  have same : isMetricFamily big family = isMetricFamily small family := by
    simp only [isMetricFamily, lookup_of_isSome ext.lookup found]
  rw [← valid]
  simp only [validMetric, same, validApplication_mk_of_found ext.metricOrNature found,
    smoothDimension_append ext.profile]

theorem validMetricEvidence_mono {metric : DeclId} {evidence : MetricEvidence}
    (valid : validMetricEvidence small metric evidence = true) : validMetricEvidence big metric evidence = true := by
  have declared : (metricData? small metric).isSome = true := by
    unfold validMetricEvidence at valid
    split at valid <;> simp_all
  rw [← valid]
  simp only [validMetricEvidence, metricData_of_isSome ext declared]

theorem checkPhysicalMetric_mono {family object metric reading : DeclId} {value : Option DimensionVector}
    {entries : PhysicalGram}
    (valid : NatureDimension.checkPhysicalMetric small family object metric reading value entries = true) :
    NatureDimension.checkPhysicalMetric big family object metric reading value entries = true := by
  have declared : (metricData? small metric).isSome = true := by
    unfold NatureDimension.checkPhysicalMetric at valid
    cases found : metricData? small metric with
    | some _ => rfl
    | none => simp [found] at valid
  have dimensions : NatureDimension.canonicalDimension big = NatureDimension.canonicalDimension small := by
    funext dimension
    simp only [NatureDimension.canonicalDimension, isBaseDimension_append ext]
  have quantities : quantityDimension? big = quantityDimension? small := funext (quantityDimension_append ext)
  have scale : ∀ scale, NatureDimension.scaleValue big scale = NatureDimension.scaleValue small scale := by
    intro scale
    simp only [NatureDimension.scaleValue, scaleData_append ext, quantities]
  have monomials : NatureDimension.scaleMonomialValue big = NatureDimension.scaleMonomialValue small := by
    funext monomial
    simp only [NatureDimension.scaleMonomialValue, scale]
  have values : ∀ n names, NatureDimension.entryValues big n names entries =
      NatureDimension.entryValues small n names entries := by
    intro n names
    cases entries <;> simp only [NatureDimension.entryValues, monomials, scaleData_append ext, scale]
  rw [← valid]
  simp only [NatureDimension.checkPhysicalMetric, isPhysicalMetricFamily, NatureDimension.declaredAt,
    guardedApplication_append ext family object (representation := .physicalMetric) (by decide), dimensions,
    metricData_of_isSome ext declared, readingData_append ext, quantities, values]

/-- **A valid entry stays valid.** A metric extension keeps every valid entry
valid, metrics, their evidence and physical metrics included. -/
theorem entryValid_mono_of_extension (ranks : List (DeclId × Nat)) {entry : Entry}
    (valid : entry.Valid small ranks) : entry.Valid big ranks := by
  by_cases check : MetricCheck entry.declaration
  · obtain ⟨id, declaration⟩ := entry
    cases declaration with
    | metric family object gram => exact validMetric_mono ext valid
    | metricEvidence metric evidence => exact validMetricEvidence_mono ext valid
    | physicalMetric family object metric reading value entries => exact checkPhysicalMetric_mono ext valid
    | _ => exact check.elim
  · exact (entryValid_of_extension ext ranks check).mpr valid

end Extension

/-! ### Metric declarations at the end or anywhere -/

theorem coefficientConsistent_metric {extra : Environment}
    (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration) (marker : DeclId) (kind : CoefficientKind) :
    coefficientConsistent extra marker kind = true := by
  unfold coefficientConsistent
  rw [List.all_eq_true]
  intro entry member
  have kind' := metric entry member
  cases h : entry.declaration <;> simp_all [MetricDeclaration]

theorem baseDimensions_metric {extra : Environment}
    (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration) :
    NatureDimension.baseDimensions extra = [] := by
  unfold NatureDimension.baseDimensions
  rw [List.filterMap_eq_nil_iff]
  intro entry member
  have kind := metric entry member
  cases h : entry.declaration <;> simp_all [MetricDeclaration]

/-- **Inserting.** Metric declarations inserted at any position of an
environment with unique ids form a metric extension of the environment without
them. -/
theorem metricEntryExtension_insert {pre extra post : Environment}
    (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) :
    MetricEntryExtension (pre ++ post) (pre ++ extra ++ post) where
  lookup := metricExtension_insert metric unique
  coefficients marker kind := by
    have added := coefficientConsistent_metric metric marker kind
    simp only [coefficientConsistent, List.all_append] at added ⊢
    rw [added, Bool.and_true]
  baseDimensions := by
    have added := baseDimensions_metric metric
    simp only [NatureDimension.baseDimensions, List.filterMap_append] at added ⊢
    rw [added, List.append_nil]

/-- **Appending.** At the end of an environment no hypothesis on ids is
needed. -/
theorem metricEntryExtension_append {env extra : Environment}
    (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration) : MetricEntryExtension env (env ++ extra) where
  lookup := metricExtension_append metric
  coefficients marker kind := by
    have added := coefficientConsistent_metric metric marker kind
    simp only [coefficientConsistent, List.all_append] at added ⊢
    rw [added, Bool.and_true]
  baseDimensions := by
    have added := baseDimensions_metric metric
    simp only [NatureDimension.baseDimensions, List.filterMap_append] at added ⊢
    rw [added, List.append_nil]

/-- **Weakening of declaration validity, anywhere.** Metric declarations
inserted at any position of an environment with unique ids, valid or not,
change the validity of no entry that is not a metric check, for every table of
class ranks. -/
theorem entryValid_metric_insertion {pre extra post : Environment}
    (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (ranks : List (DeclId × Nat)) {entry : Entry}
    (other : ¬ MetricCheck entry.declaration) :
    entry.Valid (pre ++ extra ++ post) ranks ↔ entry.Valid (pre ++ post) ranks :=
  entryValid_of_extension (metricEntryExtension_insert metric unique) ranks other

/-- The executable check is unchanged as well. -/
theorem validEntry_metric_insertion {pre extra post : Environment}
    (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (ranks : List (DeclId × Nat)) {entry : Entry}
    (other : ¬ MetricCheck entry.declaration) :
    validEntry (pre ++ extra ++ post) ranks entry = validEntry (pre ++ post) ranks entry := by
  rw [Bool.eq_iff_iff, Audit.validEntry_iff, Audit.validEntry_iff]
  exact entryValid_metric_insertion metric unique ranks other

/-- **Every valid entry stays valid**, metric checks included, when metric
declarations are inserted. -/
theorem entryValid_metric_mono {pre extra post : Environment}
    (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (ranks : List (DeclId × Nat)) {entry : Entry}
    (valid : entry.Valid (pre ++ post) ranks) : entry.Valid (pre ++ extra ++ post) ranks :=
  entryValid_mono_of_extension (metricEntryExtension_insert metric unique) ranks valid

/-- **At the end**, with no hypothesis on ids. -/
theorem entryValid_metric_weakening {env extra : Environment}
    (metric : ∀ entry ∈ extra, MetricDeclaration entry.declaration) (ranks : List (DeclId × Nat))
    {entry : Entry} (other : ¬ MetricCheck entry.declaration) :
    entry.Valid (env ++ extra) ranks ↔ entry.Valid env ranks :=
  entryValid_of_extension (metricEntryExtension_append metric) ranks other

end VastitasOracle.MetricWeakening
