# Historical Stages 2–7

This chapter is the roadmap of the language after its first executable core,
the finite Stage 1. It has six Stages and keeps their historical numbers. Each
Stage states a mathematical target and an acceptance example, an example that
could establish the completion of the Stage. Stages 2 to 5 are Implemented
as finite profiles over the rational numbers: each has a Status paragraph,
Reference chapters and a [delivery record](../appendix/history.md). Stage 6
is Implemented as a finite profile, with its tests, proofs, continuous
integration and independent review. Stage 7 is Implemented as a
finite profile of gluing two charts, with its tests, proofs, continuous
integration and independent review.

The Stages answer a sequence of mathematical questions. What structure does a
point see? How does a differential travel back along a map? Which quantities
survive a change of coordinates, an eigenvalue collision, or a change of
physical convention?

The GitHub issues that the chapter links govern the plan, including changes to
earlier proposals. Their states were checked on 12 November 2026 (JST),
those of Stage 4 on 14 November 2026 and those of Stage 5 on 15 November
2026. The Status paragraphs of Stages 2, 3 and 4 describe the delivered
profiles, and the opening of Stage 3 gives the
declaration forms of its profile. Every other
implementation claim refers to the finite Stage 1 delivery at `7d612a4`.
[Stage 1 acceptance map](https://github.com/MGYamada/Vastitas/blob/7d612a4b76ef54a17bd859c466fb3407912ac14b/docs/stage1-acceptance.md)

Where the chapter says "the retired draft", it means the design draft v0.3 of
26 October 2026. The repository retired it on 4 November 2026, and Git keeps
it at `cc4922f`.

## Stage 2. Ordinary affine geometry

Stage 1 already distinguishes the objects supplied by
`std::geometry::scheme` and `std::geometry::smooth`. A point carries its
target and test object. Stage 2 gives the ordinary affine fragment coordinate
rings, polynomial maps, module presentations and fiber products over a
specified base. A ring homomorphism from A to B induces a scheme morphism
from Spec(B) to Spec(A), including its action on the structure sheaves.
[Spectrum correspondence, #362](https://github.com/MGYamada/Vastitas/issues/362)

**Acceptance example.** Over a field K, the ring K[ε]/(ε²) contains a
nonzero element whose square is zero. Its spectrum D has the same underlying
point set as Spec(K), yet the D-valued point of the affine line that sends
its coordinate to ε carries first-order information. Preserve ε through the
construction. For base change, recover Spec(A ⊗<sub>R</sub> B) from the two
specified maps to Spec(R). The three-index `MorphismOver(X,Y,S)` that #385
specifies records the structure maps and their commuting triangle separately
from the two-index, same-base `Morphism`. The delivered profile declares such
a morphism at a `relative` family of three indices, as
[Morphisms over a base](../affine-geometry.md#morphisms-over-a-base)
specifies. A Cartesian square needs the corresponding universal property. Reject a candidate square over a different base.
[Relative morphisms and base change, #385](https://github.com/MGYamada/Vastitas/issues/385)

**Status.** A finite, checked profile over QQ implements these examples
([guide](affine-geometry.md), [Reference](../affine-geometry.md),
[acceptance map](../stage2-acceptance.md), closed tracker #571). It has
presented objects and morphisms over a base with their triangles. It has fiber
products with Cartesian evidence, and principal opens with the action on the
structure sheaf. The acceptance example runs natively. The mathlib bridge
proves Buchberger's criterion and connects the accepted data to
`MvPolynomial`, `Spec.map`, `IsPullback` and `Localization.Away`. Planned, in
open issues: module presentations (#259, #261), the algebraic Kähler
differentials Ω (#688), ZZ and F_p coefficients (#251–#253), and gluing (#104,
#151).

## Stage 3. Smooth affine geometry and reverse AD

The retired draft uses `Affine(CInfReal, n)` in examples. In function bodies that
spelling keeps its Stage 1 meaning, a descriptor of the smooth setting, and
the Stage 1 compatibility adapter continues to resolve its historical inputs.
Smooth real affine space is declared as `Affine(n)[c₁, …, cₙ]`, and ordinary
affine space over an explicit algebraic base as `Affine(K, n)[…]`. ADR 0001
decides that a smooth manifold is a `CInfScheme` with checked local and
topological evidence and has no type of its own; that evidence and gluing are
Planned (#606). [Affine constructors, #103](https://github.com/MGYamada/Vastitas/issues/103) · [Geometric refinements, closed #360](https://github.com/MGYamada/Vastitas/issues/360) · [Implemented geometry migration](../internals/indexed-checker.md#finite-geometry-migration-acceptance)

**Acceptance example.** Given smooth maps f and g, start with a covector at
g(f(x)). Pull it back first along g at f(x), then along f at x. Check that
the result agrees with the pullback along the composite and belongs to the
cotangent space at x. A seed from a different point must fail. The mathematical
operation belongs to `std::differential`. A reverse pass for admitted smooth
primitives must agree with it on the checked program, including any
saved or recomputed forward values. Where the retired draft writes
`grad(loss)`, a
gradient is an ordinary function that applies a declared `sharp` to the
differential. `sharp` names a metric and evidence of its nondegeneracy, even
in Euclidean coordinates. The comparison with analytic Fréchet
derivatives and the comparison with polynomial Kähler differentials are
distinct proof obligations. [Cotangent semantics, #381](https://github.com/MGYamada/Vastitas/issues/381) · [Compiled pullbacks, #361](https://github.com/MGYamada/Vastitas/issues/361) · [Explicit metric operations, #264](https://github.com/MGYamada/Vastitas/issues/264)

**Status.** A finite, checked profile over QQ implements this example
([guide](smooth-geometry.md), [Reference](../language/smooth-declarations.md),
[acceptance map](../stage3-acceptance.md), closed tracker #604). It has smooth
affine objects and exact polynomial maps, and covectors and vectors at
rational points. Its reverse pass runs with saved or recomputed forward
values over the program that checked Core builds. Its metrics are named and
constant, with checked nondegeneracy and Riemannian evidence. The acceptance
example uses `std::differential::gradient` with three metrics (#626).
The checked Core returns zero before and after reverse compilation.
LLVM lowering for smooth maps is pending. The oracle proves
the chain rule without mathlib, and the mathlib bridge proves the Fréchet and
Kähler comparisons as separate theorems. The kernel compiles each reverse
pass that it can read into Core and checks that Core again. The oracle and
the bridge prove what each generated function computes. The oracle also
proves what each compiled site computes, under premises that no theorem
discharges (#665). The compiled-entry theorems keep premises of their own
(#668). Whole modules agree with their source in tests, and the theorem of
their refinement is Planned (#665;
[compiled reverse Core acceptance](../reverse-core-acceptance.md), closed
tracker #623). Planned, in open issues: forward execution by a third party
(#161), the semantics of Hessian-vector products (#381), custom rules (#163),
gluing (#606), position-dependent metrics (#264) and performance (#222).
Compiled reverse Core keeps its residuals as immutable pure Core values,
retained or recomputed, as
[Residual retention](../storage-ownership.md#residual-retention) of the storage model
records. Storage-backed residual retention, with its value versions and
invalidation, remains open. The tape of this profile is an immutable runtime
value that records none of that metadata.

## Stage 4. Bundles and tensor diagrams

Stage 1 checks nominal bases, explicit dual and conjugate operations, storage
loans and the single use of each contraction port in its finite numerical
profiles. The next mathematical targets include finite locally free module
sheaves, Grassmannians classifying subbundles, and tensor diagrams with
dimension grades. For the common `⊗`, the current plan selects one certified
monoidal model and its owned implementation. Ordinary and graded models may
share a carrier. If implicit selection is ambiguous, the caller must select
a model explicitly to determine the laws and signs. [Bundles, #261](https://github.com/MGYamada/Vastitas/issues/261) · [Tensor coherence, #201](https://github.com/MGYamada/Vastitas/issues/201) · [Model selection, #387](https://github.com/MGYamada/Vastitas/issues/387)

**Acceptance example.** Lower one accepted linear map in two different valid,
nonorthogonal ordered bases. The arrays may differ. Decoding either array
must recover the same map between the same spaces. For point-dependent
frames, retain the basepoint and fiber as well. Contraction must preserve the
endpoints and the caller's ownership of buffers. On a chart with a length
coordinate x and a time coordinate t, reject dx² + dt². A declared metric
using compatible scales can make the sum meaningful. Issue #518 adapts
basis-adequacy arguments from the *Grassmann* language, starting with finite
real inner-product spaces and selected positive metrics. It calls for a proof
about the same accepted Vastitas Core in both bases. An optimized change of
representation also needs a validated lowering, including its floating-point
and ownership obligations. [Basis adequacy, #518](https://github.com/MGYamada/Vastitas/issues/518) · [Metric operations, #264](https://github.com/MGYamada/Vastitas/issues/264)

**Status.** A finite, checked profile over QQ implements this example
([acceptance map](../stage4-acceptance.md), tracker #759, closed after its
continuous integration and its independent whole-stage review). It has
ordered frames of smooth affine objects, constant or polynomial in the
point: the kernel computes the inverse of a constant frame and checks the
declared inverse of a polynomial frame as a polynomial identity. Arrays of
vectors and covectors keep their frames statically and their points at run
time. It has change of frame, contraction in frames, and the matrix of an
accepted smooth map in a pair of frames, whose rows come from the reverse
pass. A minimal `nature::dimension` declares base dimensions, quantity
kinds, readings of a chart and scales. It rejects `dx² + dt²` under a length
and a time coordinate and accepts a metric with compatible scales, without
changing the validity of any `std` declaration. The oracle proves adequacy,
the transition laws, change of frame, the chain rule in frames, Gram
transport, both weakenings and the soundness of physical metrics, for
accepted programs. The mathlib bridge proves that frames are bases and that
the matrices are `LinearMap.toMatrix` of the Fréchet derivative, without the
kernel chain rule. The acceptance example runs natively.
[ADR 0001 §11](../adr/0001-mathematics-first-stdlib.md#11-ordered-frames-of-smooth-affine-objects-amendment-2026-11-13)
and [ADR 0002](../adr/0002-nature-dimension.md) admit the two modules.
Planned, in open issues: frames whose determinant is not constant (#606),
generic frame primitives in the standard library, the realization of exact
arrays in floating-point storage, unit systems and the physical reading of
frames (#300), pushforward (#161), bundles beyond global frames and
Grassmannians (#261), a monoidal model (#201, #387), validated lowering
(#417) and performance (#222).

## Stage 5. Spectral observations

The retired draft's lazy eigenvalue and SVD descriptions allow a program to request
an invariant or an externally separated Hermitian cluster. For an exact
finite endomorphism H, the current spectral plan retains both its
characteristic scheme and the module on which the coordinate acts as H.
A scalar matrix and a nontrivial Jordan block can have the same characteristic
polynomial and different module actions. A numerical adapter must identify
the observation it computes. [Exact spectral pair, #337](https://github.com/MGYamada/Vastitas/issues/337)

**Acceptance example.** For the symmetric matrix with rows (x, y) and
(y, −x), the eigenvalues ±√(x² + y²) meet at the origin. The invariant
tr(H²) = 2(x² + y²) has gradient (4x, 4y) everywhere for the declared
dimensionless Euclidean chart. A cluster derivative additionally needs a
gap to the rest of the spectrum. A merged Lean bridge already proves a
finite-spectrum derivative of functional calculus on self-adjoint inputs,
including repeated eigenvalues. Its codomain is the ambient algebra. The
typed Hermitian lift, cotangent action and agreement with emitted reverse
Core remain open. [Proved Daleckii–Krein statement](https://github.com/MGYamada/Vastitas/blob/7d612a4b76ef54a17bd859c466fb3407912ac14b/docs/daleckii-krein.md) · [Spectral AD obligations, #471](https://github.com/MGYamada/Vastitas/issues/471)

**Status.** A finite, checked profile over QQ implements this example
([acceptance map](../stage5-acceptance.md), tracker #806, closed after its
continuous integration and the fixes of its independent whole-stage review).
It has free modules with a named basis on smooth affine
objects and polynomial matrix fields of them, with a `symmetric` claim that
the kernel checks. The kernel computes the characteristic polynomial and the
adjugate by the Faddeev–LeVerrier recursion, checks them by cofactor
expansion and six more identities, and keeps the module action, so that a
scalar matrix and a Jordan block with one characteristic polynomial stay
different. Trace powers and characteristic coefficients are smooth maps,
whose gradients come from the reverse pass: tr(H²) has the gradient
(4x, 4y) on the dimensionless Euclidean chart, the origin included. A simple
eigenvalue branch lives on a principal open that a unit witness certifies,
with the branch differential and the eigenprojector at rational branch
points; no primitive computes an eigenvalue, and the origin is off every
chart of the example. The oracle proves the identities of accepted spectra
and branches, what the invariants and the branch observations compute, the
differential of the roadmap invariant at every rational point and
weakening, for accepted programs; the gradient vector through the declared
metric is tested. The mathlib bridge proves that the characteristic polynomial and
the trace powers are those of Mathlib, steps 1 and 2 of #471, and that the
emitted reverse Core of a trace power of a symmetric field computes the
Daleckii–Krein cotangent composed with the derivative of the field, under
the premises of the compiled reverse entries and without the kernel chain
rule; for the field of the example that cotangent is (4x, 4y) at every real
point. It also proves that an accepted branch differential is the derivative
of every differentiable branch through its point; the existence of the
branch is not claimed. The acceptance example runs natively.
[ADR 0001 §12](../adr/0001-mathematics-first-stdlib.md#12-exact-spectral-pairs-and-simple-branches-of-polynomial-matrix-fields-amendment-2026-11-15)
admits the module `std::linalg::spectral`. Planned, in open issues: covers,
image opens and cluster splits (#765), the branch as a smooth function on an
open and the characteristic scheme as a presented object (#606, #814),
spectral derivatives beyond trace powers (#815), Hermitian fields over
QQ(i) (#816), similarity, base change and the band-crossing consumer (#337,
#247), numerical eigensolvers (#324), steps 3 to 5 of #471 (#361, #290,
#164), the proof gaps of the review (#813) and performance (#222).

## Stage 6. A first physical model

Follow a single finite model from assumptions to a comparison with data.
For a two-level Hamiltonian, declare what the parameters mean, their units,
the state preparation, the observable and the regime in which the model is
intended to apply. The current library plan assigns pure mathematics to
`std`, explicit computational policies and effects to `monad`, and physical
interpretation, conventions and uncertainty to `nature`. [Library responsibilities, #304](https://github.com/MGYamada/Vastitas/issues/304) · [Physics conventions, #374](https://github.com/MGYamada/Vastitas/issues/374)

**Acceptance example.** Record the model's exact prediction, the result
obtained under a named solver and approximation policy, and a comparison
against a calibrated dataset with stated uncertainty. Change the calibration.
The comparison depending on it becomes stale. A mathematical derivation whose
assumptions are unchanged can still be checked. The numerical error bound
and physical measurement uncertainty each need their own evidence.
[Uncertainty and provenance, #299](https://github.com/MGYamada/Vastitas/issues/299)

**Status.** Implemented: tracker #841, with the
[acceptance map](../stage6-acceptance.md). A finite, exact profile over QQ
implements the exact prediction and the comparison with data of this
example. A
symmetric two-level field and its simple branch give a dephased transition
average, declared as a closed form `ratio(N, D)` that the kernel checks
against the trace form of the branch, with a unit certificate of the
denominator on the chart (ADR 0001 §13). `nature::model` names the meaning
of the field: its reading, the convention ħ = 1, the prepared and the
observed state, the predicted average and the regime, which it records as
an assumption. `nature::errorbar` holds a calibration with its fingerprint,
a dataset with a coverage factor, and a recorded comparison whose verdict
the kernel computes again exactly, with first-order propagation of the
calibration (ADR 0002 §4 and §5). A changed calibration makes the comparison
stale (`E_STALE`), while the derivation and the `std` declarations still
check and generate the same code. The acceptance example runs natively. The
oracle proves the identities and the observed values of accepted averages,
the references of accepted models, the recorded fingerprint and the exact
verdict of accepted comparisons, and that models and data change no `std`
validity or value; the mathlib bridge proves that an accepted average is
Σₖ (Pₖ)²ⱼᵢ, the sum of the squared entries of Mathlib's eigenprojectors, at
every real point of its chart. The reading of that sum as a long-time
average of the dynamics stays Assumed, and the code of a stale comparison
and the byte identity of the generated code are tested. Its continuous
integration and its independent whole-stage review are recorded in the
[acceptance map](../stage6-acceptance.md). The named solver and the
numerical error bound stay Planned with #318.

## Stage 7. Broader geometry and physics

The historical stage groups gluing, additional monoidal structures and
domain libraries. The current issues specify individual constructions and
their prerequisites. For gluing, choose the site, certify a cover, and check
that local data agree on overlaps. General site machinery and the
geometry-specific choice of smooth or Zariski opens have separate owners.
[Verified covers, #98](https://github.com/MGYamada/Vastitas/issues/98) · [Gluing-first geometry, closed #360](https://github.com/MGYamada/Vastitas/issues/360)

**Acceptance example.** Glue two algebraic affine lines along their
punctured Zariski opens by y = 1/x and exhibit an isomorphism with the
projective line over K. For the smooth-real construction, gluing the
corresponding smooth opens gives a `CInfScheme`. Identifying the real
projective line as a smooth manifold requires additional evidence. Swapping
the sites or using a map without a certified inverse must fail. A further
physics library would also have to specify the numerical realization and the
physical meaning of any reported observation. [Algebraic projective line, #104](https://github.com/MGYamada/Vastitas/issues/104) · [Smooth gluing and the real projective line, #606](https://github.com/MGYamada/Vastitas/issues/606)

**Status.** Implemented: tracker #878, with the
[acceptance map](../stage7-acceptance.md), under the Fast like C rule of
#877. A finite, checked profile of gluing two charts implements the
algebraic and the smooth part of this example
([guide](gluing.md), [Reference](../language/gluing.md)). The implementation
of the charts chooses the site: presented objects and their principal opens
give the Zariski site over QQ, and `Affine(n)` objects with their smooth
opens {f ≠ 0} give the smooth site. `indexed glued` glues two charts along
a transition and its inverse, which the kernel checks as an isomorphism
between the opens; a third chart is rejected, because it would need
cocycles (#151). `indexed cover` certifies a cover by a unit-ideal identity.
A gluing proves neither separation nor the manifold property. A separation
claim and a manifold claim give an exact witness that makes the ring map
from the two charts onto the overlap, and a projective claim exhibits the
glued line as Proj QQ[s, t] by homogeneous coordinates on each chart. The
projective line y = 1/x is accepted with its claims, the doubled origin is
glued and fails them, and swapped sites and maps without an inverse are
rejected. None of these declarations has a run-time value, and the
generated code is the same, byte for byte, without them. The oracle proves
the identities of every accepted check and the site of every open that it
reads, and the mathlib bridge proves that an accepted cover spans the unit
ideal and that an accepted witness gives a surjective ring map. The glued
scheme, its isomorphism with Proj, and the closed graph, the Hausdorff
property and the smooth manifold of a manifold claim stay Planned in
Mathlib (#879). The oracle proves that the declarations change the validity
of no other declaration (#883). A standard library module of the two
projective lines is #882. Its continuous integration and its independent
whole-stage review are recorded in the
[acceptance map](../stage7-acceptance.md). The follow-ups #879 and #882 carry
the label `0.3.0 TODO`.

## Release gates and performance

Historical stage numbers describe research goals. The release issues name
work that a version must ship. Each version has a label on GitHub, which
lists all its open issues. The lists below name the main issues of each label
on 17 December 2026.

- **v0.1.0** ships the scope that its
  [admission index](../v0.1.0-admission.md) records as complete. The
  functions, category and tensor rows are complete in every executable
  dimension: source, Core, MidIR, LLVM bytes, Official proof, Fast coverage,
  native tests and performance. The type-name row is a naming contract with
  no executable claim. The numerical, scalar-indexed, resource and
  edition-verification rows keep their complete cells as evidence. One CI run
  timed a fixed set of workloads for each performance row at one commit, on
  GitHub-hosted Linux x86-64 and macOS arm64 runners. Six rows passed the
  bulk budget against equivalent C. The edition-verification row passed its
  absolute budget of 120 seconds for each command, `check` and both modes, on
  one boxed program.
  Every pull request rechecks the committed records but does not time them
  again. The LLVM path runs as `build --llvm-preview` in a compiler built with
  the `llvm-native` feature, and its Fast and Official verification modes are
  opt-in. The default `build` emits Lean and uses the Lean/C toolchain. The
  semantic aliases `Vector`, `Matrix` and `Tensor` are frozen (#689, closed).
  On 17 December 2026 the remaining entries moved to v0.2.0: 20 issues and
  eight dimension cells, which the index lists as deferred. Their open work
  includes the remaining evidence of the owner issues of the complete rows.
  Verification by default is planned after v0.1.0 (#991). The label
  `0.1.0 TODO` carries only the release preparation.
  [Release preparation, #1095](https://github.com/MGYamada/Vastitas/issues/1095) · [Compiler IR v1](../spec/compiler-ir.md)
- **v0.1.5** brings one part of the v0.2.0 plan forward. On 23 December 2026
  the user moved `for`, `while` and `loop` of pure functions (#411) to this
  version. Lean proves that every accepted loop ends. The correspondence of
  Core, MidIR and LLVM for every iteration count (#1199), certificates for
  both verification modes (#1200) and more loops that end (#1201) follow later.
  The measured loops take 1.35 to 17.7 times as long as equivalent C, and their
  speed (#1202) belongs to v0.2.0. The other work of v0.1.1 to v0.1.9 follows the
  [migration plan](../appendix/lean-migration-plan.md).
- **v0.1.9** brings one part of the v0.3.0 plan forward. On 1 January 2027
  the user moved the update of a cell of a local vector, `v[i] = x` (#1325), to
  this version, after stage 2 of the joined compiler routes (#1323). Growth,
  general elements and loans stay in v0.3.0 (#392, #409, #410). The speed of
  vector cells belongs to #1202 and to Stage 10 of #877.
- **v0.2.0**, with the label `0.2.0 TODO`, completes the entries that
  v0.1.0 deferred and measures them. After the v0.1.0 release the user split
  the label on 17 December 2026, and the label keeps these issues:
  - one static family per named `fn` (#462), structured `assemble` blocks for
    each function family (#455), the finite edition 2026 (#762) and the
    single wire epoch with its retirement policy (#533);
  - finite carriers and named instances (#756), `std::category` (#199) and
    `monad::kleisli` (#206);
  - the bounded exact complex base (#757), the fixed-order numerical reference
    (#758), `monad::float` (#318) and the numerical realizations of RR and CC
    in F32 and F64 (#686);
  - the production path from accepted Lean Core through a single MidIR with
    optimization and execution phases to the exact LLVM IR bytes: its
    specification (#749), MidIR (#750), the opcode registry (#751),
    translation validation (#752) and LLVM emission (#753);
  - the release gate of the Fast mode with the nanoda checker and the
    Official mode with the pinned Lean kernel (#282), the finite constitutional theorems (#763),
    the conformance matrix (#755) and the compiler release gate (#417);
  - the follow-ups of the v0.1.0 review (#1099 to #1103) and the Stage 7
    proof follow-up #883;
  - the plan for Stages 8 to 12 (#877) and its Stage 8, the measurement of
    the BLAS-bound path against C (#874) with a budget for tiny calls (#875).

  [Release preparation of v0.1.0, #1095](https://github.com/MGYamada/Vastitas/issues/1095) · [Fast like C plan, #877](https://github.com/MGYamada/Vastitas/issues/877)
- **v0.3.0**, with the label `0.3.0 TODO`, adds the runtime language and
  compiles it fast:
  - the Core implementation of generic memory, algebraic data types and
    iteration (#405), and the Core design issues #407 to #413
    without #411, which v0.1.5 delivers;
  - the finite container, named algorithm and string interfaces implemented
    in ordinary `.vast` (#388), and `#[test]` with a native test harness
    (#927);
  - the freeze of the Rust-style surface language and of `edition = "2026"`
    (#458), with the design questions that it depends on (#914, #920, #922,
    #924);
  - Stage 10 of #877: bounded integer division (#845, #850), packed exact
    runtime values (#676, #777) and a budget for the total check time of a
    program (#769);
  - the flagship gate from certified tensors through scheme morphisms to
    geometric automatic differentiation (#688), with type-checked
    tensor-network contraction (#69) and the Stage 7 follow-ups #879 and #882;
  - lazy generics with partial JIT (#596), the admission of semantic
    generics (#642), the virtual DSL LLVV (#1052), the constitutional
    contract (#192) and the proposal of a constitutional governance framework
    (#693).

  [Standard library, #388](https://github.com/MGYamada/Vastitas/issues/388) · [Core, #405](https://github.com/MGYamada/Vastitas/issues/405)
- **v0.4.0**, with the label `0.4.0 TODO`, moves the compiler into Lean and
  reuses its work:
  - the Lean-native production frontend and CLI (#152), the direct
    Lean-to-LLVM backend (#892) and the verified LLVM IR optimizer that runs
    before libLLVM (#898);
  - the certified LLVV compiler and the CertifiedLLVMIR families (#1053 to
    #1058);
  - proof-aware incremental compilation (#339), deterministic code-generation
    units with an authenticated object cache (#487) and incremental
    verification (#648);
  - Stage 11 of #877, reverse-mode automatic differentiation on storage (#544,
    #666, #667, #673).

  [Frontend, #152](https://github.com/MGYamada/Vastitas/issues/152) · [Cache, #339](https://github.com/MGYamada/Vastitas/issues/339)
- **v0.5.0**, with the label `0.5.0 TODO`, carries the Vastitas dependent type
  system (#967 to #974 and #983 to #988), Certified Vastitas (#934, #940 and
  the pilot #942), the effect monads (#744 and #1005 to #1009) and the
  numerical monad profiles (#1002, #1003).
- **v1.0.0**, with the label `1.0.0 TODO`, carries proof-driven development
  (#472), the proof harness (#474) and the thinking compiler with its trace,
  diagnostics, security charter, bot and dialectic (#488, #489, #493, #494,
  #496, #498).

From v0.3.0 to v1.0.0 the proposed constitutional theorem statements receive
their kernel-checked proofs for the declared certified scope. The basis work
can enter a release only through an explicitly admitted fragment.
[Constitutional plan, #192](https://github.com/MGYamada/Vastitas/issues/192) · [Theorem transfer, #518](https://github.com/MGYamada/Vastitas/issues/518)

**Fast like C** is the primary performance goal: the C/C++-class target of
the language.
Stage 1 closed with its finite safety and execution evidence and its known
performance differences. Stages 2 and 3 closed without a performance claim.
The acceptance of the target is Planned (#222): the comparison with
equivalent standalone C, which runs in continuous integration, the absolute
tiny-call overhead budget set before acceptance, and the remaining Lean,
allocator and OpenBLAS cost attribution. From Stage 7 on, every Stage tracker
states the runtime footprint, the cost contract, the comparison with C and
the check time of its work, and
[#877](https://github.com/MGYamada/Vastitas/issues/877) plans Stages 8 to 12
toward the target. v0.1.0 claims only the performance rows of its admission
index: six bulk rows against C and one absolute verification-time row. The
library workloads record tiny calls, which no budget accepts (#875). The C
baseline of the boxed integer rows calls the same runtime functions, and both
arms of a GEMM workload spend their time in the same OpenBLAS calls, so the
rows do not show C-class integer arithmetic. The default `build` is not
timed. Release labels group individual issues. Stage 8 measurement
(#874, #875) and the deferred Stage 9 work belong to the v0.2.0 plan. Later
work includes Stage 10 and tensor networks (#69) for v0.3.0 and Stage 11
for v0.4.0. The plan also refers to the long-term performance goal (#222),
opt-in `fastfloat` (#860) and the application acceptance gate (#688).
Those references do not assign a release label to a whole stage.
[Performance evidence and acceptance](../storage-ownership.md#performance-evidence-and-acceptance)
states the conditions of that comparison. Preserve
both full-lifecycle and prepared/reuse measurements with matching algorithms,
layouts, scalar types, thread counts and output contracts. Shared-host
observations retain their original comparator and uncertainty.
[Delivery decision, #179](https://github.com/MGYamada/Vastitas/issues/179#issuecomment-6602653283) · [Cost attribution, #183](https://github.com/MGYamada/Vastitas/issues/183#issuecomment-6602672759) · [Performance acceptance, #222](https://github.com/MGYamada/Vastitas/issues/222#issuecomment-6602667492)
