import VastitasKernel.FrameDeclarations
import VastitasKernel.OrderedDistinct
import VastitasKernel.NatureDimension
import VastitasKernel.SpectralDeclarations
import VastitasKernel.NatureModel
import VastitasKernel.NatureErrorbar
import VastitasKernel.GluingValidity
import VastitasKernel.FiniteIso
import VastitasKernel.FiniteMonads
import VastitasKernel.KleisliViews

/-! The validity of indexed declaration entries (`Entry.Valid`, `validEntry`)
and of the whole declaration environment (`Environment.Valid`,
`validEnvironment`), over the data model of `Indexed`.

The checks of the frame declarations (`FrameDeclarations`) and of the nature
declarations (`NatureDimension`) of Stage 4 (#759), and of the spectral
declarations (`SpectralDeclarations`) of Stage 5 (#806), and of the Stage 6
declarations (`SpectralDeclarations`, `NatureModel`, `NatureErrorbar`, #841),
read the environment
through the views of `Indexed`, so this module imports them and they import
`Indexed`. -/
namespace VastitasKernel.Indexed

/-- A presented object: its implementation is a presented representation, its
base chain is finite and stays within presented objects of the same marker,
and its stored data verifies against its base's stored data. -/
def validAffine (env : Environment) (id implementation : DeclId)
    (data : AlgebraDeclarations.AffineData) : Bool :=
  presentedImplementation env implementation &&
  (match chainOf env id with | some chain => decide chain.Nodup | none => false) &&
  (match data.base with
    | none => true
    | some base => match lookup env base with
      | some (.affine baseImplementation _) =>
          implementationMarker env baseImplementation == implementationMarker env implementation
      | _ => false) &&
  AlgebraDeclarations.validAffineData data (data.base.bind (affineData? env)) &&
  AlgebraDeclarations.validConstruction data (affineData? env)

/-- A smooth object: its implementation is a smooth representation and its
coordinates are distinct and within the generator limit. -/
def validSmoothAffine (env : Environment) (implementation : DeclId) (coordinates : List String) : Bool :=
  smoothImplementation env implementation && decide (coordinates.length ≤ Limits.algebraGenerators) &&
    decide coordinates.Nodup

/-! ## Metrics (Stage 3) -/

/-- A metric `MetricForm<object>`: an application of a `metric_form` family
to a declared smooth object, and a Gram matrix that `checkGram` accepts at the
object's dimension, with entries within `Limits.metricEntryBits` and the whole
matrix within `Limits.metricMatrixBits`. The matrix bound is the last
conjunct: it is computed for a square matrix with bounded entries. -/
def validMetric (env : Environment) (family object : DeclId) (gram : SmoothRuntime.Matrix) : Bool :=
  isMetricFamily env family && validApplication env ⟨family, [.object (.global object)]⟩ &&
    SmoothDeclarations.gramBounded gram &&
    (match smoothDimension? env object with
    | some n => (SmoothDeclarations.checkGram n gram).isOk
    | none => false) &&
    SmoothDeclarations.matrixBounded gram

/-- The exact identities of a certificate for an `n × n` Gram matrix. -/
def MetricEvidence.check (n : Nat) (gram : SmoothRuntime.Matrix) : MetricEvidence → Bool
  | .nondegenerate inverse => SmoothDeclarations.checkNondegenerate n gram inverse
  | .riemannian lower pivots lowerInverse =>
      SmoothDeclarations.checkRiemannian n gram lower pivots lowerInverse

/-- Evidence for a declared metric, checked against that metric's Gram matrix. -/
def validMetricEvidence (env : Environment) (metric : DeclId) (evidence : MetricEvidence) : Bool :=
  match metricData? env metric with
  | some (_, n, gram) => evidence.check n gram
  | none => false

def Entry.Valid (env : Environment) (ranks : List (DeclId × Nat)) (entry : Entry) : Prop :=
  match entry.declaration with
  | .marker => True
  | .exactGeometry c => c.valid (exactView env) = true
  | .finiteCarrier tags => FiniteTables.validCarrier tags = true
  | .finiteTable inputs output rows => FiniteTables.validTable env inputs output rows = true
  | .categorySchema | .functorSchema | .isoSchema | .natTransSchema | .monadSchema => True
  | .kleisliSchema _ base => KleisliViews.validSchema (FiniteCategories.view env) base = true
  | .finiteKleisli kind schema monad => KleisliViews.valid (FiniteCategories.view env) kind schema monad = true
  | .finiteMonad schema fields => FiniteMonads.valid (FiniteCategories.view env) schema fields = true
  | .finiteIso schema fields => FiniteIso.valid (FiniteCategories.view env) schema fields = true
  | .finiteNatTrans schema fields => FiniteNatTrans.valid (FiniteCategories.view env) schema fields = true
  | .finiteOpposite schema base => FiniteCategories.oppositeValid (FiniteCategories.view env) schema base = true
  | .finiteFunctor schema maps => FiniteFunctors.valid (FiniteCategories.view env) schema maps = true
  | .composableTable ins out src dst rows => FiniteCategories.compositionValid (FiniteCategories.view env) ins out src dst rows = true
  | .finiteCategory schema graph => FiniteCategories.valid (FiniteCategories.view env) schema graph = true
  | .implementation marker representation capabilities =>
      isMarker env marker = true ∧ capabilities.Nodup ∧ representation.Valid env marker capabilities
  | .classification parents implementations =>
      parents.Nodup ∧ implementations.Nodup ∧ implementations ≠ [] ∧
      implementations.length ≤ 64 ∧
      (∀ id ∈ implementations, (implementationMarker env id).isSome = true) ∧
      (∀ parent ∈ parents, ∃ ps ds,
        lookup env parent = some (.classification ps ds) ∧
        (∀ id ∈ implementations, id ∈ ds) ∧
        classRank ranks parent < classRank ranks entry.id)
  | .global implementation => (implementationMarker env implementation).isSome = true ∧
      presentedImplementation env implementation = false ∧ smoothImplementation env implementation = false
  | .family f => f.Valid env
  | .affine implementation data => validAffine env entry.id implementation data = true
  | .smoothAffine implementation coordinates => validSmoothAffine env implementation coordinates = true
  | .metric family object gram => validMetric env family object gram = true
  | .metricEvidence metric evidence => validMetricEvidence env metric evidence = true
  | .frame family object matrix inverse =>
      FrameDeclarations.checkFrame env family object matrix inverse = true
  | .baseDimension => NatureDimension.checkBaseDimension env = true
  | .quantity dimension => NatureDimension.checkQuantity env dimension = true
  | .reading family object quantities => NatureDimension.checkReading env family object quantities = true
  | .scale quantity magnitude => NatureDimension.checkScale env quantity magnitude = true
  | .physicalMetric family object metric reading value entries =>
      NatureDimension.checkPhysicalMetric env family object metric reading value entries = true
  | .freeModule family object basis => SpectralDeclarations.checkFreeModule env family object basis = true
  | .endomorphism family object module rows symmetric =>
      SpectralDeclarations.checkEndomorphism env family object module rows symmetric = true
  | .spectrum family object endomorphism fiber certificate =>
      SpectralDeclarations.checkSpectrum env family object endomorphism fiber certificate = true
  | .branch family object spectrum localize witness exponent quotient =>
      SpectralDeclarations.checkBranch env family object spectrum localize witness exponent quotient = true
  | .transitionAverage family object branch source target numerator denominator certificate =>
      SpectralDeclarations.checkTransitionAverage env family object branch source target numerator denominator
        certificate = true
  | .convention value => NatureModel.checkConvention env value = true
  | .model family object hamiltonian reading convention prepare observe predicts regime =>
      NatureModel.checkModel env family object hamiltonian reading convention prepare observe predicts regime = true
  | .calibration family object parameters method reference revision =>
      NatureErrorbar.checkCalibration env family object parameters method reference revision = true
  | .dataset family object model calibration coverage points =>
      NatureErrorbar.checkDataset env family object model calibration coverage points = true
  | .comparison family object dataset calibration fingerprint verdict =>
      NatureErrorbar.checkComparison env family object dataset calibration fingerprint verdict = true
  | .smoothOpen implementation data => Gluing.checkSmoothOpen env implementation data = true
  | .glued implementation first second forward backward =>
      Gluing.checkGlued env implementation first second forward backward = true
  | .cover object opens coefficients => Gluing.checkCover env object opens coefficients = true
  | .separated glued witness => Gluing.checkSeparated env glued witness = true
  | .manifold glued dimension witness => Gluing.checkManifold env glued dimension witness = true
  | .projective glued homogeneous charts => Gluing.checkProjective env glued homogeneous charts = true

/-- A separately structured executable parent check, avoiding unbounded search
for a classification record in the finite validation procedure. -/
def validParents (env : Environment) (ranks : List (DeclId × Nat)) (entry : Entry)
    (parents implementations : List DeclId) : Bool := parents.all fun parent =>
  match lookup env parent with
  | some (.classification _ ds) =>
      implementations.all (fun id => ds.contains id) &&
      classRank ranks parent < classRank ranks entry.id
  | _ => false

def validEntry (env : Environment) (ranks : List (DeclId × Nat)) (entry : Entry) : Bool :=
  match entry.declaration with
  | .marker => true
  | .exactGeometry c => c.valid (exactView env)
  | .finiteCarrier tags => FiniteTables.validCarrier tags
  | .finiteTable inputs output rows => FiniteTables.validTable env inputs output rows
  | .categorySchema | .functorSchema | .isoSchema | .natTransSchema | .monadSchema => true
  | .kleisliSchema _ base => KleisliViews.validSchema (FiniteCategories.view env) base
  | .finiteKleisli kind schema monad => KleisliViews.valid (FiniteCategories.view env) kind schema monad
  | .finiteMonad schema fields => FiniteMonads.valid (FiniteCategories.view env) schema fields
  | .finiteIso schema fields => FiniteIso.valid (FiniteCategories.view env) schema fields
  | .finiteNatTrans schema fields => FiniteNatTrans.valid (FiniteCategories.view env) schema fields
  | .finiteOpposite schema base => FiniteCategories.oppositeValid (FiniteCategories.view env) schema base
  | .finiteFunctor schema maps => FiniteFunctors.valid (FiniteCategories.view env) schema maps
  | .composableTable ins out src dst rows => FiniteCategories.compositionValid (FiniteCategories.view env) ins out src dst rows
  | .finiteCategory schema graph => FiniteCategories.valid (FiniteCategories.view env) schema graph
  | .implementation marker representation capabilities =>
      isMarker env marker && decide capabilities.Nodup && decide (representation.Valid env marker capabilities)
  | .classification parents implementations =>
      decide parents.Nodup && decide implementations.Nodup && !implementations.isEmpty &&
      implementations.length ≤ 64 &&
      implementations.all (fun id => (implementationMarker env id).isSome) &&
      validParents env ranks entry parents implementations
  | .global implementation => (implementationMarker env implementation).isSome &&
      !presentedImplementation env implementation && !smoothImplementation env implementation
  | .family f => decide (f.Valid env)
  | .affine implementation data => validAffine env entry.id implementation data
  | .smoothAffine implementation coordinates => validSmoothAffine env implementation coordinates
  | .metric family object gram => validMetric env family object gram
  | .metricEvidence metric evidence => validMetricEvidence env metric evidence
  | .frame family object matrix inverse => FrameDeclarations.checkFrame env family object matrix inverse
  | .baseDimension => NatureDimension.checkBaseDimension env
  | .quantity dimension => NatureDimension.checkQuantity env dimension
  | .reading family object quantities => NatureDimension.checkReading env family object quantities
  | .scale quantity magnitude => NatureDimension.checkScale env quantity magnitude
  | .physicalMetric family object metric reading value entries =>
      NatureDimension.checkPhysicalMetric env family object metric reading value entries
  | .freeModule family object basis => SpectralDeclarations.checkFreeModule env family object basis
  | .endomorphism family object module rows symmetric =>
      SpectralDeclarations.checkEndomorphism env family object module rows symmetric
  | .spectrum family object endomorphism fiber certificate =>
      SpectralDeclarations.checkSpectrum env family object endomorphism fiber certificate
  | .branch family object spectrum localize witness exponent quotient =>
      SpectralDeclarations.checkBranch env family object spectrum localize witness exponent quotient
  | .transitionAverage family object branch source target numerator denominator certificate =>
      SpectralDeclarations.checkTransitionAverage env family object branch source target numerator denominator
        certificate
  | .convention value => NatureModel.checkConvention env value
  | .model family object hamiltonian reading convention prepare observe predicts regime =>
      NatureModel.checkModel env family object hamiltonian reading convention prepare observe predicts regime
  | .calibration family object parameters method reference revision =>
      NatureErrorbar.checkCalibration env family object parameters method reference revision
  | .dataset family object model calibration coverage points =>
      NatureErrorbar.checkDataset env family object model calibration coverage points
  | .comparison family object dataset calibration fingerprint verdict =>
      NatureErrorbar.checkComparison env family object dataset calibration fingerprint verdict
  | .smoothOpen implementation data => Gluing.checkSmoothOpen env implementation data
  | .glued implementation first second forward backward =>
      Gluing.checkGlued env implementation first second forward backward
  | .cover object opens coefficients => Gluing.checkCover env object opens coefficients
  | .separated glued witness => Gluing.checkSeparated env glued witness
  | .manifold glued dimension witness => Gluing.checkManifold env glued dimension witness
  | .projective glued homogeneous charts => Gluing.checkProjective env glued homogeneous charts

structure Environment.Valid (env : Environment) : Prop where
  bounded : env.length ≤ 4096
  unique : (env.map Entry.id).Nodup
  declarations : ∀ entry ∈ env, entry.Valid env (classRanks env)

def validEnvironment (env : Environment) : Bool :=
  decide (env.length ≤ 4096) && Namespace.distinctIds (env.map Entry.id) &&
    env.all (validEntry env (classRanks env))

/-! ### One check for each distinct evidence declaration

The check of an evidence declaration multiplies its certificate with the Gram
matrix of its metric. Evidence declarations that repeat one metric and one
kind carry one certificate, so the compiled audit runs that check once and
accepts an equal declaration by comparison. `validEnvironment` above stays the
definition that `Entry.Valid` and every theorem read;
`validEnvironment_eq_once` proves that the compiled audit computes it. -/

/-- An evidence declaration: the declarations that `validEntriesOnce` checks
once. -/
def Declaration.isEvidence : Declaration → Bool
  | .metricEvidence .. => true
  | _ => false

/-- The only entry check that needs a composite to a base. -/
def auditEntry (env : Environment) (ranks : List (DeclId × Nat)) (entry : Entry)
    (cache : StructureImages.Cache env) : Bool × StructureImages.Cache env :=
  match entry.declaration with
  | .glued implementation first second forward backward =>
    Gluing.auditGlued cache implementation first second forward backward
  | _ => (validEntry env ranks entry, cache)

theorem auditEntry_eq (env : Environment) (ranks : List (DeclId × Nat)) (entry : Entry)
    (cache : StructureImages.Cache env) :
    (auditEntry env ranks entry cache).1 = validEntry env ranks entry := by
  unfold auditEntry
  split
  · rename_i h
    rw [Gluing.auditGlued_eq, validEntry, h]
  · rfl

/-- `entries.all (validEntry env ranks)`. The declarations in `accepted`
have passed their metric evidence check. The structure maps computed for
glued objects pass on to the primitive checks in the same environment. -/
def validEntriesOnce (env : Environment) (ranks : List (DeclId × Nat)) :
    List Declaration → List Entry → StructureImages.Cache env → Bool × StructureImages.Cache env
  | _, [], cache => (true, cache)
  | accepted, entry :: rest, cache =>
    if entry.declaration.isEvidence then
      if accepted.contains entry.declaration then validEntriesOnce env ranks accepted rest cache
      else if validEntry env ranks entry then
        validEntriesOnce env ranks (entry.declaration :: accepted) rest cache
      else (false, cache)
    else
      let result := auditEntry env ranks entry cache
      if result.1 then validEntriesOnce env ranks accepted rest result.2 else (false, result.2)

/-- The check of an evidence entry reads its declaration, not its id. -/
theorem validEntry_evidence (env : Environment) (ranks : List (DeclId × Nat)) {entry other : Entry}
    (evidence : entry.declaration.isEvidence = true) (same : other.declaration = entry.declaration) :
    validEntry env ranks other = validEntry env ranks entry := by
  cases h : entry.declaration <;> simp [h, Declaration.isEvidence] at evidence
  simp [validEntry, h, same]

theorem validEntriesOnce_eq_all (env : Environment) (ranks : List (DeclId × Nat)) :
    ∀ (entries : List Entry) (accepted : List Declaration) (cache : StructureImages.Cache env),
      (∀ entry : Entry, entry.declaration ∈ accepted → validEntry env ranks entry = true) →
      (validEntriesOnce env ranks accepted entries cache).1 = entries.all (validEntry env ranks)
  | [], _, _, _ => rfl
  | entry :: rest, accepted, cache, invariant => by
    simp only [validEntriesOnce, List.all_cons]
    by_cases evidence : entry.declaration.isEvidence = true
    · simp only [evidence, ite_true]
      by_cases seen : accepted.contains entry.declaration = true
      · simp only [seen, ite_true]
        rw [invariant entry (List.contains_iff_mem.mp seen), Bool.true_and]
        exact validEntriesOnce_eq_all env ranks rest accepted cache invariant
      · simp only [seen]
        cases valid : validEntry env ranks entry with
        | false => simp
        | true =>
          simp only [ite_true, Bool.true_and]
          refine validEntriesOnce_eq_all env ranks rest _ cache fun other member => ?_
          cases List.mem_cons.mp member with
          | inl same => rw [validEntry_evidence env ranks evidence same, valid]
          | inr member => exact invariant other member
    · simp only [evidence, auditEntry_eq]
      cases validEntry env ranks entry with
      | false => simp
      | true =>
        simp only [ite_true, Bool.true_and]
        exact validEntriesOnce_eq_all env ranks rest accepted _ invariant

def auditEnvironment (env : Environment) : Bool × StructureImages.Cache env :=
  if decide (env.length ≤ 4096) && Namespace.distinctIds (env.map Entry.id) then
    validEntriesOnce env (classRanks env) [] env {}
  else (false, {})

theorem auditEnvironment_eq (env : Environment) : (auditEnvironment env).1 = validEnvironment env := by
  unfold auditEnvironment validEnvironment
  split
  · rename_i ok
    rw [ok, Bool.true_and, validEntriesOnce_eq_all env (classRanks env) env [] _ (fun _ h => nomatch h)]
  · rename_i bad
    simp [bad]

/-- `validEnvironment`, with one check for each distinct evidence declaration. -/
def validEnvironmentOnce (env : Environment) : Bool :=
  (auditEnvironment env).1

/-- The compiled audit is `validEnvironment`. -/
@[csimp] theorem validEnvironment_eq_once : @validEnvironment = @validEnvironmentOnce :=
  funext fun env => (auditEnvironment_eq env).symm

/-- Backend checks, tied to the exact input. No public wire reader accepts a
frontend-authored CheckedEnvironment or CheckedApplication. -/
structure CheckedEnvironment where
  environment : Environment
  accepted : validEnvironment environment = true

def checkEnvironment (env : Environment) : Except String CheckedEnvironment :=
  if accepted : validEnvironment env = true then .ok ⟨env, accepted⟩
  else .error "invalid indexed declaration environment"

structure CheckedApplication (env : CheckedEnvironment) where
  application : Application
  accepted : validApplication env.environment application = true

def checkApplication (env : CheckedEnvironment) (app : Application) :
    Except String (CheckedApplication env) :=
  if accepted : validApplication env.environment app = true then .ok ⟨app, accepted⟩
  else .error "invalid indexed family application"

end VastitasKernel.Indexed
