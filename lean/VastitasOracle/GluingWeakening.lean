import VastitasOracle.SmoothMetricWeakening

set_option autoImplicit false

/-! **Gluing checks under extensions (Stage 7, #878).** The checks of the
Stage 7 declarations read the environment only through implementations,
presented objects, smooth objects, smooth opens and glued objects
(`GluingInvisible` lists the rest). An extension whose added declarations are
none of these, as the metric, frame, nature and spectral extensions are,
changes none of those checks (`checkSmoothOpen_append`, `checkGlued_append`,
`checkCover_append`, `checkSeparated_append`, `checkManifold_append`,
`checkProjective_append`). The weakening theorems of the earlier stages use
them for the Stage 7 entries.

**Weakening by gluing declarations (#883).** The other direction: adding
gluing declarations (`GluingDeclaration`, valid or not) changes nothing else.
For every list `extra` of gluing declarations, at any position of an
environment `pre ++ extra ++ post` with unique ids:

- **declarations** (`entryValid_gluing_insertion`,
  `validEntry_gluing_insertion`): every entry that is not a gluing
  declaration has the same validity, for every table of class ranks;
- **bindings** (`validPrimitiveBinding_gluing_insertion`,
  `primitiveBindingValid_gluing_insertion`): every binding has the same
  validity, `flat` and `sharp` included (`flat_sharp_gluing_free`);
- **values** (`evalPrimitive_gluing_free`): every binding has the same value.

At the end of an environment the same statements hold with no hypothesis on
ids (`…_gluing_weakening`). All forms are instances of one statement about a
`GluingExtension small big`. A gluing declaration can change the validity of
another gluing declaration, which these theorems do not cover: a cover names
its opens, and a claim its glued object. -/
namespace VastitasOracle.GluingWeakening

open VastitasKernel VastitasKernel.Indexed VastitasKernel.Indexed.Gluing VastitasKernel.AlgebraRuntime
open VastitasKernel.AlgebraDeclarations VastitasKernel.GluingDeclarations
open VastitasOracle.DeclarationExtension
open VastitasOracle.SmoothMetricWeakening (lookup_append lookup_entry lookup_insert)

/-- A declaration that no gluing check reads: not an implementation, a
presented object, a smooth object, a smooth open or a glued object. -/
def GluingInvisible : Declaration → Prop
  | .implementation .. | .affine .. | .smoothAffine .. | .smoothOpen .. | .glued .. => False
  | _ => True

/-- Metric and nature declarations are invisible to the gluing checks. -/
theorem metricOrNature_invisible :
    ∀ declaration, MetricOrNatureDeclaration declaration → GluingInvisible declaration := by
  intro declaration kind
  cases declaration <;> simp_all [MetricOrNatureDeclaration, GluingInvisible]

/-- A gluing declaration of Stage 7: a smooth open, a glued object, a cover,
or a separation, manifold or projective claim. -/
def GluingDeclaration : Declaration → Prop
  | .smoothOpen .. | .glued .. | .cover .. | .separated .. | .manifold .. | .projective .. => True
  | _ => False

theorem gluing_profile : ∀ declaration, GluingDeclaration declaration → ProfileDeclaration declaration := by
  intro declaration kind
  cases declaration <;> simp_all [GluingDeclaration, ProfileDeclaration]

/-- **Weakening of evaluation (C11, C14).** Adding gluing declarations changes
the value of no primitive: no evaluation reads a gluing declaration. -/
theorem evalPrimitive_gluing_free {small big : Environment} (ext : Extension GluingDeclaration small big)
    (binding : PrimitiveBinding) (values : List Indexed.Core.Semantics.Value) :
    Indexed.Core.Semantics.evalPrimitive big binding values =
      Indexed.Core.Semantics.evalPrimitive small binding values :=
  DeclarationExtension.evalPrimitive_of_extension (ext.mono gluing_profile) binding values

/-- The presented objects, smooth objects and families that every other check
reads are unchanged by gluing declarations. -/
theorem views_gluing_free {small big : Environment} (ext : Extension GluingDeclaration small big) (id : DeclId) :
    affineData? big id = affineData? small id ∧ smoothCoordinates? big id = smoothCoordinates? small id ∧
      implementationMarker big id = implementationMarker small id :=
  ⟨affineData_append (ext.mono gluing_profile) id, smoothCoordinates_append (ext.mono gluing_profile) id,
    implementationMarker_append (ext.mono gluing_profile) id⟩

section Any

variable {Hidden : Declaration → Prop} {small big : Environment} (ext : Extension Hidden small big)
  (hidden : ∀ declaration, Hidden declaration → GluingInvisible declaration)
include ext hidden

-- On an inherited entry a view is unchanged; on an added declaration that
-- the gluing checks do not read it agrees with `none`.
local macro "gluing_view" id:term:max : tactic => `(tactic| (
  rcases ext $id with same | ⟨none, declaration, found, kind⟩
  · rw [same]
  · rw [found, none]
    have invisible := hidden declaration kind
    cases declaration <;> simp_all [GluingInvisible]))

theorem presentedImplementation_append' (id : DeclId) :
    presentedImplementation big id = presentedImplementation small id := by
  unfold presentedImplementation
  gluing_view id

theorem smoothImplementation_append' (id : DeclId) :
    smoothImplementation big id = smoothImplementation small id := by
  unfold smoothImplementation
  gluing_view id

theorem affineData_append' (id : DeclId) : affineData? big id = affineData? small id := by
  unfold affineData?
  gluing_view id

theorem chainImages_append' (fuel : Nat) (object base : DeclId) :
    chainImages big fuel object base = chainImages small fuel object base := by
  induction fuel generalizing object with
  | zero => rfl
  | succ fuel ih => simp only [chainImages, affineData_append' ext hidden, ih]

theorem structureImages_append' (object base : DeclId) :
    structureImages? big object base = structureImages? small object base := by
  simp only [structureImages?, structureImagesWithin, chainImages_append' ext hidden]

theorem site_append (implementation : DeclId) : site? big implementation = site? small implementation := by
  simp only [site?, presentedImplementation_append' ext hidden, smoothImplementation_append' ext hidden]

theorem chartData_append (site : Site) (implementation chart : DeclId) :
    chartData? big site implementation chart = chartData? small site implementation chart := by
  unfold chartData?
  rcases ext chart with same | ⟨none, declaration, found, kind⟩
  · rw [same]
  · rw [found, none]
    have invisible := hidden declaration kind
    cases site <;> cases declaration <;> simp_all [GluingInvisible]

theorem openData_append (site : Site) (implementation id : DeclId) :
    openData? big site implementation id = openData? small site implementation id := by
  unfold openData?
  rcases ext id with same | ⟨none, declaration, found, kind⟩
  · rw [same]
  · rw [found, none]
    have invisible := hidden declaration kind
    cases site <;> cases declaration <;> simp_all [GluingInvisible]

theorem open_append (site : Site) (implementation : DeclId) :
    open? big site implementation = open? small site implementation := by
  funext id
  simp only [open?, openData_append ext hidden, chartData_append ext hidden]

theorem gluingOpens_append (implementation first second : DeclId) :
    gluingOpens? big implementation first second = gluingOpens? small implementation first second := by
  simp only [gluingOpens?, site_append ext hidden, open_append ext hidden]

theorem baseImages_append (site : Site) (first second : DeclId) (a b : Open) :
    baseImages? big site first second a b = baseImages? small site first second a b := by
  simp only [baseImages?, baseImagesWith, structureImages_append' ext hidden]

theorem checkSmoothOpen_append (implementation : DeclId) (data : AffineData) :
    checkSmoothOpen big implementation data = checkSmoothOpen small implementation data := by
  unfold checkSmoothOpen
  rw [smoothImplementation_append' ext hidden]
  cases construction : data.construction with
  | localization object element inverse relations =>
    dsimp only
    rcases ext object with same | ⟨none, declaration, found, kind⟩
    · rw [same]
    · rw [found, none]
      have invisible := hidden declaration kind
      cases declaration <;> simp_all [GluingInvisible]
  | presented => rfl
  | fiber => rfl

theorem checkGlued_append (implementation first second : DeclId) (forward backward : List Poly) :
    checkGlued big implementation first second forward backward =
      checkGlued small implementation first second forward backward := by
  simp only [checkGlued, gluingOpens_append ext hidden, baseImages_append ext hidden]

theorem coverObject_append (object : DeclId) : coverObject? big object = coverObject? small object := by
  unfold coverObject?
  simp only [presentedImplementation_append' ext hidden, smoothImplementation_append' ext hidden]
  rcases ext object with same | ⟨none, declaration, found, kind⟩
  · rw [same]
  · rw [found, none]
    have invisible := hidden declaration kind
    cases declaration <;> simp_all [GluingInvisible]

theorem checkCover_append (object : DeclId) (opens : List DeclId) (coefficients : List Poly) :
    Indexed.Gluing.checkCover big object opens coefficients =
      Indexed.Gluing.checkCover small object opens coefficients := by
  simp only [Indexed.Gluing.checkCover, coverObject_append ext hidden, open_append ext hidden]

theorem glued_append (glued : DeclId) : glued? big glued = glued? small glued := by
  unfold glued?
  simp only [gluingOpens_append ext hidden]
  rcases ext glued with same | ⟨none, declaration, found, kind⟩
  · rw [same]
  · rw [found, none]
    have invisible := hidden declaration kind
    cases declaration <;> simp_all [GluingInvisible]

theorem checkSeparated_append (glued : DeclId) (witness : Poly) :
    checkSeparated big glued witness = checkSeparated small glued witness := by
  simp only [checkSeparated, glued_append ext hidden]

theorem checkManifold_append (glued : DeclId) (dimension : Nat) (witness : Poly) :
    checkManifold big glued dimension witness = checkManifold small glued dimension witness := by
  simp only [checkManifold, glued_append ext hidden]

theorem baseFree_append (chart : AffineData) : baseFree big chart = baseFree small chart := by
  simp only [baseFree, affineData_append' ext hidden]

theorem checkProjective_append (glued : DeclId) (homogeneous : List String) (charts : List ProjectiveChart) :
    checkProjective big glued homogeneous charts = checkProjective small glued homogeneous charts := by
  simp only [checkProjective, glued_append ext hidden, baseFree_append ext hidden]

end Any

/-! ## Gluing extensions (#883)

The other direction: the gluing declarations are the added ones. Only the
gluing checks read a gluing declaration, so every other entry and every
binding is as valid with them as without them. -/

/-- `big` extends `small` by gluing declarations: each lookup in `big` is the
lookup in `small`, or a gluing declaration where `small` has nothing, and the
two environments agree on the two views that read the entry list, the
coefficient kinds of the implementations and the base dimensions. -/
structure GluingExtension (small big : Environment) : Prop where
  lookup : Extension GluingDeclaration small big
  coefficients : ∀ marker kind, coefficientConsistent big marker kind = coefficientConsistent small marker kind
  baseDimensions : NatureDimension.baseDimensions big = NatureDimension.baseDimensions small

theorem GluingExtension.profile {small big : Environment} (ext : GluingExtension small big) :
    Extension ProfileDeclaration small big :=
  ext.lookup.mono gluing_profile

section Gluing

variable {small big : Environment} (ext : GluingExtension small big)
include ext

/-! ### Views that treat a gluing declaration as a missing one

The views that no profile declaration changes are those of
`DeclarationExtension`. A gluing declaration is neither a family nor a
declaration of the metric, frame or nature profiles, so the views of those
profiles do not change either. -/

-- On an inherited entry a view is unchanged; on an added gluing declaration it
-- agrees with `none`.
local macro "added_view" ext:term:max view:ident id:term:max : tactic => `(tactic| (
  rcases GluingExtension.lookup $ext $id with same | ⟨absent, declaration, found, kind⟩
  · simp only [$view:ident, same]
  · simp only [$view:ident, absent, found]
    cases declaration <;> simp_all [GluingDeclaration]))

theorem familyRepresentation_append (id : DeclId) :
    familyRepresentation big id = familyRepresentation small id := by
  added_view ext familyRepresentation id

theorem isMetricFamily_append (id : DeclId) : isMetricFamily big id = isMetricFamily small id := by
  added_view ext isMetricFamily id

theorem metricData_append (id : DeclId) : metricData? big id = metricData? small id := by
  rcases ext.lookup id with same | ⟨absent, declaration, found, kind⟩
  · simp only [metricData?, same, smoothDimension_append ext.profile]
  · simp only [metricData?, absent, found]
    cases declaration <;> simp_all [GluingDeclaration]

theorem frameData_append (id : DeclId) : frameData? big id = frameData? small id := by
  added_view ext frameData? id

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

theorem frameFamily_append (id : DeclId) : frameFamily? big id = frameFamily? small id := by
  simp only [frameFamily?, frameData_append ext]

theorem frameObject_append (id : DeclId) : frameObject? big id = frameObject? small id := by
  simp only [frameObject?, frameData_append ext]

theorem frameDeclared_append (frame : FrameRef) : frameDeclared big frame = frameDeclared small frame := by
  simp only [frameDeclared, frameData_append ext]

theorem endoDeclared_append (endo : EndoRef) : endoDeclared big endo = endoDeclared small endo := by
  simp only [endoDeclared, endomorphismData_append ext.profile]

theorem spectrumDeclared_append (spectrum : SpectrumRef) :
    spectrumDeclared big spectrum = spectrumDeclared small spectrum := by
  simp only [spectrumDeclared, spectrumData_append ext.profile, endoDeclared_append ext]

theorem branchDeclared_append (branch : BranchRef) : branchDeclared big branch = branchDeclared small branch := by
  simp only [branchDeclared, branchData_append ext.profile, spectrumDeclared_append ext]

/-! ### Applications

A gluing declaration is no family, no frame, and no object of a family, so
every index accepts the same declarations and every application is valid
alike. -/

theorem accepts_append (parameter : Indexed.Parameter) (index : Index) :
    parameter.Accepts big index ↔ parameter.Accepts small index := by
  cases parameter <;> cases index <;>
    simp only [Parameter.Accepts, isDomain_append ext.profile, isMarker_append ext.profile, type_append ext.profile,
      objectTypeValid_append ext.profile, implementations_append ext.profile, domain_append ext.profile,
      frameFamily_append ext]

theorem validApplication_append : validApplication big = validApplication small := by
  funext application
  unfold validApplication
  rcases ext.lookup application.family with same | ⟨absent, declaration, found, kind⟩
  · simp only [same, accepts_append ext, constraintHolds_append' ext.profile]
  · rw [absent, found]
    cases declaration <;> simp_all [GluingDeclaration]

theorem relativeConstantValid_append (application : Application) (map : AlgebraRuntime.Map) :
    relativeConstantValid big application map = relativeConstantValid small application map := by
  simp only [relativeConstantValid, relativeConstantValidWith, isRelativeFamily_append ext.profile,
    affineData_append ext.profile, structureImages_append ext.profile, validApplication_append ext]

/-! ### Bindings -/

/-- **Weakening of binding validity (#883).** A gluing extension changes the
validity of no binding, `flat` and `sharp` included: no binding contract reads
a gluing declaration. -/
theorem validPrimitiveBinding_of_extension (binding : PrimitiveBinding) :
    validPrimitiveBinding big binding = validPrimitiveBinding small binding := by
  cases binding with
  | cotangentJacobian cotangent application map =>
    have contract : ∀ env, validPrimitiveBinding env (.cotangentJacobian cotangent application map) =
        cotangentJacobianValid env cotangent application map := by
      intro env
      simp only [validPrimitiveBinding, PrimitiveBinding.contract]
      split <;> rfl
    rw [contract, contract]
    simp only [cotangentJacobianValid, smoothConstantValid, isSmoothFamily_append ext.profile,
      smoothEndpoints_append ext.profile, fiberVariance_append ext.profile, validApplication_append ext]
  | metricSharp metric evidence object gram inverse cotangent tangent =>
    simp only [validPrimitiveBinding, PrimitiveBinding.contract, PrimitiveDescriptor.ofBool, metricSharpValid,
      metricData_append ext, fiberVariance_append ext.profile, validApplication_append ext]
    rcases ext.lookup evidence with same | ⟨absent, declaration, found, kind⟩
    · rw [same]
    · rw [absent, found]
      cases declaration <;> simp only [GluingDeclaration] at kind <;>
        (cases metricData? small metric <;> rfl)
  | spectralInvariant application map invariant =>
    cases invariant <;>
      simp only [validPrimitiveBinding, PrimitiveBinding.contract, SpectralRegistry.spectralInvariant,
        PrimitiveDescriptor.ofBool, spectralInvariantValid, smoothConstantValid, isSmoothFamily_append ext.profile,
        smoothEndpoints_append ext.profile, validApplication_append ext, SpectralInvariant.declared,
        endoDeclared_append ext, spectrumDeclared_append ext]
  | _ =>
    simp only [validPrimitiveBinding, PrimitiveBinding.contract, PrimitiveDescriptor.ofBool,
      PrimitiveDescriptor.evidence, implementationType_append ext.profile, affineImplementation_append ext.profile,
      objectTypeValid_append ext.profile, affineGlobal_append ext.profile, refValid_append ext.profile,
      supports_append ext.profile, isRelativeFamily_append ext.profile, onChain_append ext.profile,
      affineData_append ext.profile, affineArity_append ext.profile, plainFiber_append ext.profile,
      freeAffine_append ext.profile, pointBase_append ext.profile, familyRepresentation_append ext,
      originContract, identityContract, validApplication_append ext, relativeConstantValid_append ext,
      relativeIsoValid, relativeIsoCheck, relativeIsoCheckWith, relativeCartesianValid, relativeCartesianCheck,
      relativeCartesianCheckWith,
      -- The smooth, fiber and metric entries of Stage 3.
      smoothConstantValid, smoothEndpoints_append ext.profile, smoothIntPointValid, fiberVectorValid,
      fiberComponentValid, isSmoothFamily_append ext.profile, fiberAtValid, fiberEqualValid, fiberPairingValid,
      cotangentPullbackValid, differentialValid, linearizeValid, cotangentBackwardValid, smoothApplyValid,
      fiberVariance_append ext.profile, isTapeFamily_append ext.profile, smoothDimension_append ext.profile,
      smoothArity_append ext.profile, metricFlatValid, metricData_append ext,
      -- The frame entries of Stage 4.
      FrameRegistry.frameEncode, FrameRegistry.frameDecode, FrameRegistry.frameVector, FrameRegistry.frameMatrix,
      FrameRegistry.frameTransition, FrameRegistry.frameApply, FrameRegistry.frameCoapply,
      FrameRegistry.frameCompose, FrameRegistry.framePairing, FrameRegistry.frameComponent,
      FrameRegistry.frameEntry, FrameRegistry.frameEqual, FrameRegistry.frameAt, frameEncodeValid,
      frameDecodeValid, frameVectorValid, frameMatrixValid, frameTransitionValid, frameApplyValid,
      frameCoapplyValid, frameComposeValid, framePairingValid, frameComponentValid, frameEntryValid,
      frameEqualValid, frameAtValid, frameFiberVariance_append ext.profile, isFrameMapFamily_append ext.profile,
      frameDeclared_append ext, frameObject_append ext,
      -- The spectral entries of Stage 5 and the average observation of Stage 6.
      SpectralRegistry.annihilates, SpectralRegistry.actionEntry, SpectralRegistry.onBranch,
      SpectralRegistry.branchDifferential, SpectralRegistry.branchProjector, SpectralRegistry.averageAt,
      annihilatesValid, actionEntryValid, onBranchValid, branchDifferentialValid, branchProjectorValid,
      averageAtValid, averageDeclared, transitionAverageData_append ext.profile, spectralElementValid,
      spectrumDeclared_append ext, branchDeclared_append ext]

/-- The propositional contract is unchanged as well. -/
theorem primitiveBindingValid_of_extension (binding : PrimitiveBinding) :
    binding.Valid big ↔ binding.Valid small := by
  rw [← Audit.validPrimitiveBinding_iff, ← Audit.validPrimitiveBinding_iff,
    validPrimitiveBinding_of_extension ext binding]

/-! ### Declarations -/

theorem representationValid_append (marker : DeclId) (capabilities : List Capability)
    (representation : Representation) :
    representation.Valid big marker capabilities ↔ representation.Valid small marker capabilities := by
  cases representation <;>
    simp only [Representation.Valid, ext.coefficients, scalarBaseProfile_append ext.profile]

theorem validParents_append (ranks : List (DeclId × Nat)) (entry : Entry) (parents implementations : List DeclId) :
    validParents big ranks entry parents implementations = validParents small ranks entry parents implementations := by
  unfold validParents
  congr 1
  funext parent
  rcases ext.lookup parent with same | ⟨absent, declaration, found, kind⟩
  · rw [same]
  · rw [absent, found]
    cases declaration <;> simp_all [GluingDeclaration]

theorem checkPhysicalMetric_append (family object metric reading : DeclId) (value : Option DimensionVector)
    (entries : PhysicalGram) :
    NatureDimension.checkPhysicalMetric big family object metric reading value entries =
      NatureDimension.checkPhysicalMetric small family object metric reading value entries := by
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
  simp only [NatureDimension.checkPhysicalMetric, isPhysicalMetricFamily, familyRepresentation_append ext,
    NatureDimension.declaredAt, validApplication_append ext, dimensions, metricData_append ext,
    readingData_append ext, quantities, values]

/-- **Weakening of declaration validity (#883).** A gluing extension changes
the validity of no entry that is not a gluing declaration, for every table of
class ranks. -/
theorem validEntry_of_extension (ranks : List (DeclId × Nat)) {entry : Entry}
    (other : ¬ GluingDeclaration entry.declaration) :
    validEntry big ranks entry = validEntry small ranks entry := by
  have quantities : quantityDimension? big = quantityDimension? small := funext (quantityDimension_append ext)
  cases h : entry.declaration with
  | marker => simp only [validEntry, h]
  | finiteCarrier tags => simp only [validEntry, h]
  | finiteTable inputs output rows => simp only [validEntry, h, finiteTable_append ext.profile]
  | exactGeometry c => simp only [validEntry, h, funext (exactView_append ext.profile)]
  | categorySchema | functorSchema | isoSchema | natTransSchema | monadSchema => simp only [validEntry, h]
  | kleisliSchema | finiteKleisli | composableTable | finiteCategory | finiteOpposite | finiteFunctor | finiteIso
  | finiteNatTrans | finiteMonad => simp only [validEntry, h, funext (categoryView_append ext.profile)]
  | implementation marker representation capabilities =>
    simp only [validEntry, h, isMarker_append ext.profile, representationValid_append ext]
  | classification parents implementations =>
    simp only [validEntry, h, implementationMarker_append ext.profile, validParents_append ext]
  | global implementation =>
    simp only [validEntry, h, implementationMarker_append ext.profile, presentedImplementation_append ext.profile,
      smoothImplementation_append ext.profile]
  | family family => simp only [validEntry, h, familyValid_append ext.profile]
  | affine implementation data => simp only [validEntry, h, validAffine_append ext.profile]
  | smoothAffine implementation coordinates =>
    simp only [validEntry, h, validSmoothAffine, smoothImplementation_append ext.profile]
  | metric family object gram =>
    simp only [validEntry, h, validMetric, isMetricFamily_append ext, validApplication_append ext,
      smoothDimension_append ext.profile]
  | metricEvidence metric evidence => simp only [validEntry, h, validMetricEvidence, metricData_append ext]
  | frame family object matrix inverse =>
    simp only [validEntry, h, FrameDeclarations.checkFrame, isFrameFamily, familyRepresentation_append ext,
      validApplication_append ext, smoothDimension_append ext.profile]
  | baseDimension => simp only [validEntry, h, NatureDimension.checkBaseDimension, ext.baseDimensions]
  | quantity dimension =>
    simp only [validEntry, h, NatureDimension.checkQuantity, NatureDimension.canonicalDimension,
      isBaseDimension_append ext]
  | reading family object quantities' =>
    simp only [validEntry, h, NatureDimension.checkReading, isReadingFamily, familyRepresentation_append ext,
      NatureDimension.declaredAt, validApplication_append ext, smoothDimension_append ext.profile, quantities]
  | scale quantity magnitude => simp only [validEntry, h, NatureDimension.checkScale, quantities]
  | physicalMetric family object metric reading value entries =>
    simp only [validEntry, h, checkPhysicalMetric_append ext]
  | freeModule family object basis =>
    simp only [validEntry, h, SpectralDeclarations.checkFreeModule, SpectralDeclarations.declaredAt,
      isFreeModuleFamily, familyRepresentation_append ext, validApplication_append ext,
      smoothDimension_append ext.profile]
  | endomorphism family object module rows symmetric =>
    simp only [validEntry, h, SpectralDeclarations.checkEndomorphism, SpectralDeclarations.declaredAt,
      isEndomorphismFamily, familyRepresentation_append ext, validApplication_append ext,
      smoothDimension_append ext.profile, freeModuleData_append ext.profile]
  | spectrum family object endomorphism fiber certificate =>
    simp only [validEntry, h, SpectralDeclarations.checkSpectrum, SpectralDeclarations.declaredAt,
      isSpectrumFamily, familyRepresentation_append ext, validApplication_append ext,
      smoothDimension_append ext.profile, smoothCoordinates_append ext.profile, endomorphismData_append ext.profile,
      freeModuleData_append ext.profile]
  | branch family object spectrum localize witness exponent quotient =>
    simp only [validEntry, h, SpectralDeclarations.checkBranch, SpectralDeclarations.declaredAt,
      isBranchFamily, familyRepresentation_append ext, validApplication_append ext,
      smoothDimension_append ext.profile, spectrumData_append ext.profile, endomorphismData_append ext.profile]
  | transitionAverage family object branch source target numerator denominator certificate =>
    simp only [validEntry, h, SpectralDeclarations.checkTransitionAverage, SpectralDeclarations.declaredAt,
      isTransitionAverageFamily, familyRepresentation_append ext, validApplication_append ext,
      smoothDimension_append ext.profile, branchData_append ext.profile, spectrumData_append ext.profile,
      endomorphismData_append ext.profile]
  | convention value => simp only [validEntry, h, NatureModel.checkConvention]
  | model family object hamiltonian reading convention prepare observe predicts regime =>
    simp only [validEntry, h, NatureModel.checkModel, NatureModel.predictsAverage, SpectralDeclarations.declaredAt,
      isModelFamily, familyRepresentation_append ext, validApplication_append ext, smoothDimension_append ext.profile,
      endomorphismData_append ext.profile, freeModuleData_append ext.profile, readingData_append ext,
      conventionData_append ext, transitionAverageData_append ext.profile, branchData_append ext.profile,
      spectrumData_append ext.profile]
  | calibration family object parameters method reference revision =>
    simp only [validEntry, h, NatureErrorbar.checkCalibration, SpectralDeclarations.declaredAt, isCalibrationFamily,
      familyRepresentation_append ext, validApplication_append ext, smoothDimension_append ext.profile]
  | dataset family object model calibration coverage points =>
    simp only [validEntry, h, NatureErrorbar.checkDataset, NatureErrorbar.prediction?,
      SpectralDeclarations.declaredAt, isDatasetFamily, familyRepresentation_append ext, validApplication_append ext,
      smoothDimension_append ext.profile, modelData_append ext, calibrationData_append ext,
      transitionAverageData_append ext.profile, branchData_append ext.profile]
  | comparison family object dataset calibration fingerprint verdict =>
    simp only [validEntry, h, NatureErrorbar.checkComparison, NatureErrorbar.prediction?,
      SpectralDeclarations.declaredAt, isComparisonFamily, familyRepresentation_append ext,
      validApplication_append ext, smoothDimension_append ext.profile, smoothCoordinates_append ext.profile,
      datasetData_append ext, calibrationData_append ext, modelData_append ext,
      transitionAverageData_append ext.profile, branchData_append ext.profile]
  | smoothOpen | glued | cover | separated | manifold | projective => rw [h] at other; exact absurd trivial other

/-- The propositional check is unchanged as well. -/
theorem entryValid_of_extension (ranks : List (DeclId × Nat)) {entry : Entry}
    (other : ¬ GluingDeclaration entry.declaration) : entry.Valid big ranks ↔ entry.Valid small ranks := by
  rw [← Audit.validEntry_iff, ← Audit.validEntry_iff, validEntry_of_extension ext ranks other]

end Gluing

/-! ### Gluing declarations at the end or anywhere -/

theorem coefficientConsistent_gluing {extra : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration) (marker : DeclId) (kind : CoefficientKind) :
    coefficientConsistent extra marker kind = true := by
  unfold coefficientConsistent
  rw [List.all_eq_true]
  intro entry member
  have kind' := gluing entry member
  cases h : entry.declaration <;> simp_all [GluingDeclaration]

theorem baseDimensions_gluing {extra : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration) :
    NatureDimension.baseDimensions extra = [] := by
  unfold NatureDimension.baseDimensions
  rw [List.filterMap_eq_nil_iff]
  intro entry member
  have kind := gluing entry member
  cases h : entry.declaration <;> simp_all [GluingDeclaration]

/-- **Appending.** Gluing declarations appended to any environment form a
gluing extension. An appended entry never shadows an entry of `env`, because
`lookup` returns the first entry with an id. -/
theorem gluingExtension_append {env extra : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration) : GluingExtension env (env ++ extra) where
  lookup id := by
    rw [lookup_append]
    cases found : lookup env id with
    | some declaration => exact .inl rfl
    | none =>
      cases appended : lookup extra id with
      | none => exact .inl rfl
      | some declaration =>
        obtain ⟨entry, member, _, entryDeclaration⟩ := lookup_entry appended
        refine .inr ⟨rfl, declaration, rfl, ?_⟩
        rw [← entryDeclaration]
        exact gluing entry member
  coefficients marker kind := by
    have added := coefficientConsistent_gluing gluing marker kind
    simp only [coefficientConsistent, List.all_append] at added ⊢
    rw [added, Bool.and_true]
  baseDimensions := by
    have added := baseDimensions_gluing gluing
    simp only [NatureDimension.baseDimensions, List.filterMap_append] at added ⊢
    rw [added, List.append_nil]

/-- **Inserting.** Gluing declarations inserted at any position of an
environment with unique ids form a gluing extension of the environment
without them. -/
theorem gluingExtension_insert {pre extra post : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) :
    GluingExtension (pre ++ post) (pre ++ extra ++ post) where
  lookup id := by
    rw [lookup_insert unique id]
    exact (gluingExtension_append gluing).lookup id
  coefficients marker kind := by
    have added := coefficientConsistent_gluing gluing marker kind
    simp only [coefficientConsistent, List.all_append] at added ⊢
    rw [added, Bool.and_true]
  baseDimensions := by
    have added := baseDimensions_gluing gluing
    simp only [NatureDimension.baseDimensions, List.filterMap_append] at added ⊢
    rw [added, List.append_nil]

/-- **Weakening of declaration validity, anywhere (#883).** Gluing
declarations inserted at any position of an environment with unique ids, valid
or not, change the validity of no entry that is not a gluing declaration, for
every table of class ranks. The kernel keeps declarations in source order, so
this is the form that applies to it. Read from right to left: removing gluing
declarations changes nothing either. -/
theorem entryValid_gluing_insertion {pre extra post : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (ranks : List (DeclId × Nat)) {entry : Entry}
    (other : ¬ GluingDeclaration entry.declaration) :
    entry.Valid (pre ++ extra ++ post) ranks ↔ entry.Valid (pre ++ post) ranks :=
  entryValid_of_extension (gluingExtension_insert gluing unique) ranks other

theorem validEntry_gluing_insertion {pre extra post : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (ranks : List (DeclId × Nat)) {entry : Entry}
    (other : ¬ GluingDeclaration entry.declaration) :
    validEntry (pre ++ extra ++ post) ranks entry = validEntry (pre ++ post) ranks entry :=
  validEntry_of_extension (gluingExtension_insert gluing unique) ranks other

/-- **Weakening of binding validity, anywhere (#883).** No binding, `flat` and
`sharp` included, changes its validity. -/
theorem validPrimitiveBinding_gluing_insertion {pre extra post : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (binding : PrimitiveBinding) :
    validPrimitiveBinding (pre ++ extra ++ post) binding = validPrimitiveBinding (pre ++ post) binding :=
  validPrimitiveBinding_of_extension (gluingExtension_insert gluing unique) binding

theorem primitiveBindingValid_gluing_insertion {pre extra post : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (binding : PrimitiveBinding) :
    binding.Valid (pre ++ extra ++ post) ↔ binding.Valid (pre ++ post) :=
  primitiveBindingValid_of_extension (gluingExtension_insert gluing unique) binding

/-- In a valid environment the ids are unique, so the insertion forms need no
further hypothesis. -/
theorem entryValid_gluing_insertion_of_valid {pre extra post : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration) (valid : (pre ++ extra ++ post).Valid)
    (ranks : List (DeclId × Nat)) {entry : Entry} (other : ¬ GluingDeclaration entry.declaration) :
    entry.Valid (pre ++ extra ++ post) ranks ↔ entry.Valid (pre ++ post) ranks :=
  entryValid_gluing_insertion gluing valid.unique ranks other

theorem validPrimitiveBinding_gluing_insertion_of_valid {pre extra post : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration) (valid : (pre ++ extra ++ post).Valid)
    (binding : PrimitiveBinding) :
    validPrimitiveBinding (pre ++ extra ++ post) binding = validPrimitiveBinding (pre ++ post) binding :=
  validPrimitiveBinding_gluing_insertion gluing valid.unique binding

/-- **At the end (#883).** Gluing declarations appended to any environment
change no entry that is not a gluing declaration, with no hypothesis on ids. -/
theorem entryValid_gluing_weakening {env extra : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration) (ranks : List (DeclId × Nat))
    {entry : Entry} (other : ¬ GluingDeclaration entry.declaration) :
    entry.Valid (env ++ extra) ranks ↔ entry.Valid env ranks :=
  entryValid_of_extension (gluingExtension_append gluing) ranks other

theorem validEntry_gluing_weakening {env extra : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration) (ranks : List (DeclId × Nat))
    {entry : Entry} (other : ¬ GluingDeclaration entry.declaration) :
    validEntry (env ++ extra) ranks entry = validEntry env ranks entry :=
  validEntry_of_extension (gluingExtension_append gluing) ranks other

theorem validPrimitiveBinding_gluing_weakening {env extra : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration) (binding : PrimitiveBinding) :
    validPrimitiveBinding (env ++ extra) binding = validPrimitiveBinding env binding :=
  validPrimitiveBinding_of_extension (gluingExtension_append gluing) binding

/-- **`flat` and `sharp` do not depend on gluing.** Gluing declarations at any
position leave their validity and their values unchanged. -/
theorem flat_sharp_gluing_free {pre extra post : Environment}
    (gluing : ∀ entry ∈ extra, GluingDeclaration entry.declaration)
    (unique : ((pre ++ extra ++ post).map Entry.id).Nodup) (metric evidence object : DeclId)
    (gram inverse : SmoothRuntime.Matrix) (tangent cotangent : DeclId)
    (values : List Indexed.Core.Semantics.Value) :
    validPrimitiveBinding (pre ++ extra ++ post) (.metricFlat metric object gram tangent cotangent) =
        validPrimitiveBinding (pre ++ post) (.metricFlat metric object gram tangent cotangent) ∧
      validPrimitiveBinding (pre ++ extra ++ post) (.metricSharp metric evidence object gram inverse cotangent tangent) =
        validPrimitiveBinding (pre ++ post) (.metricSharp metric evidence object gram inverse cotangent tangent) ∧
      Indexed.Core.Semantics.evalPrimitive (pre ++ extra ++ post)
          (.metricFlat metric object gram tangent cotangent) values =
        Indexed.Core.Semantics.evalPrimitive (pre ++ post) (.metricFlat metric object gram tangent cotangent) values ∧
      Indexed.Core.Semantics.evalPrimitive (pre ++ extra ++ post)
          (.metricSharp metric evidence object gram inverse cotangent tangent) values =
        Indexed.Core.Semantics.evalPrimitive (pre ++ post)
          (.metricSharp metric evidence object gram inverse cotangent tangent) values :=
  ⟨validPrimitiveBinding_gluing_insertion gluing unique _, validPrimitiveBinding_gluing_insertion gluing unique _,
    evalPrimitive_gluing_free (gluingExtension_insert gluing unique).lookup _ values,
    evalPrimitive_gluing_free (gluingExtension_insert gluing unique).lookup _ values⟩

end VastitasOracle.GluingWeakening
