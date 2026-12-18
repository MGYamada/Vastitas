# Standard-library admission and trust

This chapter is ADR 0001, the architecture decision record "Mathematics-first
standard-library admission and trust boundary". It decides what the standard
library `std` admits. It gives the test that a public mathematical family or
operation must pass. It divides the work between the Core of the compiler,
`std`, `monad`, `nature` and the algorithms of the ecosystem, and it gives the procedure of an
admission. The record
governs admission. It does not claim that an admitted contract is implemented
or proved.

The record keeps the wording of its adoption and of its dated amendments,
apart from single words that the word rules of this book exclude. It
writes its requirements with MUST and MUST NOT. What the compiler and the
standard library hold of it:

- Implemented, for the finite smooth affine profile: the families
  `std::differential` and `std::geometry::metric` and the module
  `std::geometry::smooth::affine`, which §10 admits.
  [Smooth affine declarations](../language/smooth-declarations.md) gives their
  rules. The [Stage 3 acceptance record](../stage3-acceptance.md) and the
  [compiled reverse Core acceptance record](../reverse-core-acceptance.md)
  state what is Tested and what is Proved.
- Tested: the dependency boundary of §9. The kernel and the oracle depend on
  no Mathlib package and do not import the bridge, and
  `scripts/check_boundaries.py` checks it in the continuous integration.
  [Verification boundaries](../verification.md) describes the packages.
- Proved, in the bridge: the implementation correspondence. The bridge
  requires the `lean-kernel/` and `lean/` packages by path, one way only. It
  holds the correspondence with Mathlib of the kernel's exact affine algebra
  checker, of its smooth affine definitions and of its frame runtime.
  [The amendment of 12 November 2026](#implementation-correspondence-in-the-bridge-amendment-2026-11-12)
  in §9 records the dependency and its conditions, and
  [Verification boundaries](../verification.md) states the theorems and their
  assumptions.
- Implemented, for the finite profile of frames and change of frame: the
  module `std::geometry::frame`, which §11 admits. It declares the families;
  the application declares its frames and frame primitives. The
  [Stage 4 acceptance record](../stage4-acceptance.md) states what is Tested
  and what is Proved, and lists the parts of §11 that stay outside.
- Planned, for the finite profile of spectral observations: the module
  `std::linalg::spectral`, which §12 admits. The tracker
  [#806](https://github.com/MGYamada/Vastitas/issues/806) follows it.
- Planned: the families of §4 that the standard library does not hold, among
  them `std::algebra`, `std::analysis` and `std::linalg` beyond
  `std::linalg::spectral`. The tracker
  [#160](https://github.com/MGYamada/Vastitas/issues/160) follows them.

## Record

- **Status:** Adopted for standard-library admission in [PR #166](https://github.com/MGYamada/Vastitas/pull/166).
- **Date:** 2026-10-28
- **Scope:** Standard-library governance and mathematical contracts, **not** a claim of implemented or proved functionality
- **Decision issue:** [#107](https://github.com/MGYamada/Vastitas/issues/107)
- **Implementation tracker:** [#160](https://github.com/MGYamada/Vastitas/issues/160)
- **Dependency boundary:** §9 records the merged local-kernel-only oracle and the separate mathematical bridge, and its amendment of 2026-11-12 records that the bridge reads the kernel and the oracle one way. [#285](https://github.com/MGYamada/Vastitas/issues/285) tracks the broader alignment work.
- **Stage 3 admission:** §10 admits `std::differential`, `std::geometry::metric` and `std::geometry::smooth::affine` for the finite smooth affine profile ([#604](https://github.com/MGYamada/Vastitas/issues/604)).
- **Stage 4 admission:** §11 admits `std::geometry::frame` for the finite profile of frames and change of frame ([#759](https://github.com/MGYamada/Vastitas/issues/759)). [ADR 0002](0002-nature-dimension.md) admits `nature::dimension` for the same profile.
- **Stage 5 admission:** §12 admits `std::linalg::spectral` for the finite profile of exact spectral observations of polynomial matrix fields ([#806](https://github.com/MGYamada/Vastitas/issues/806)).

## Context and decision

Vastitas aims to make textbook mathematical objects directly usable in one language for Math 2.0 and Physics 2.0. This requires a substantial, coherent `std`, but does not imply that every useful numerical algorithm belongs there.

**The standard library admits foundational mathematical denotations and the contracts needed to manipulate them; it does not become a catalogue of competing approximation schemes.** The policy below governs each public mathematical operation or family that enters `std`. It freezes **admission rules**, not a closed list of all future standard-library families and not a release deadline.

The word `ε` in the exclusion rule means a numerical approximation tolerance, not a nilpotent element of a Weil algebra.

### 1. Responsibility boundaries

These are **responsibility roles**, not five consecutive import layers. The three user-facing library families `std`, `monad`, and `nature` are governed by mathematical versus operational versus physical meaning (#304). Their dependency graph is intentionally acyclic.

1. **Core:** generic indexed identities and types, whole-function ownership/borrowing, explicit authority/delegation, dispatch/coherence, checked IR, evidence validation and structural compiler transformations. It owns no expanding mathematical-type-specific privileged exception.
2. **Mathematical `std`:** the closed mathematical and pure reference universe: selected mathematical objects, models, maps, laws and exact/reference denotations, with all mathematical parameters and hypotheses explicit. This includes finite reference formats when independently admitted; it excludes hidden runtime, physical identification and selected approximation algorithms. Abstract meanings need not have universal executable representatives.
3. **`monad`:** opt-in **operational/computational interpretations and policies**: failure and sequencing, resource/capability effects, selected numerical execution and flag observations, asynchronous/parallel/device execution adapters. The package name does *not* assert that each submodule is an instance of the categorical Monad: each module must declare whether it supplies a certified Monad, graded effect, or a non-monadic execution/policy adapter. Mere import grants neither authority nor mandatory monadic syntax.
4. **`nature`:** pure **empirical/physical interpretations** that attach selected physical meaning to mathematical objects without changing the mathematical denotation. Fundamental families are `dimension` (quantities/units), `error` (measurement/model uncertainty) and `symmetry` (selected physical actions), plus facade-only `vector3d` and `relativity` (#299–#301/#372/#373). It does not own a second mathematical theory, a device effect or a general physics-algorithm catalogue.
5. **Ecosystem / Harness:** optional numerical algorithms, simulations, security/physical protocols, scientific applications, measurements, experiment-specific models and explicit bridges combining the above. Selected approximation schedules, iterative solvers, DMRG, Monte Carlo, device orchestration and empirical comparisons belong here or in a specified execution adapter. **First-party bundled realization backends** (e.g. OpenBLAS/C ABI and native sparse kernels, #92/#243) are supported infrastructure rather than mathematical `std` definitions or independent user-facing families. They implement checked Core/`std` contracts behind explicit `monad`/backend execution policy, numerical/ABI provenance and refinement obligations; bundled code does not inherit proof authority.

**Dependency rule:** Core is the trusted base; `std → Core`, `monad → std`, `nature → std`, and the ecosystem may consume all three. `std` MUST NOT import `monad` or `nature`, and no foundational `monad` or `nature` package imports the other; device/measurement bridges live in the ecosystem. Specialized proof-only dependencies (`VastitasMath`, Oracle, Bridge) are governed separately by §9/#285. Package splitting and revision policies must respect these dependencies; they do not imply completed public packages.

An operation may have a mathematically pure implementation yet belong to `monad` because its **semantic responsibility** is an opt-in execution/failure policy. Conversely, explicit mathematical choices (e.g. metric, measure, topology, term order) remain in `std` when they determine a mathematical object and are stated as data. A finite IEEE bit-pattern/reference-operation contract can be `std::ieee754` after admission; FMA/ABI/native sequencing and flag observation are `monad::float` / backend matters (#244/#318/#322). Numerical approximation/truncation error, statistical sampling uncertainty and physical measurement/model uncertainty are distinct responsibilities.

**Admission rule for `monad`:** require a declared target computational interpretation, its effects/capabilities (or explicit absence), laws/evaluation order/failure behavior, ownership/cancellation/cleanup, source-to-accepted-Core refinement and negative tests. Abstract Monad and its Kleisli category belong to `std::category`; strong/commutative Monad structures and PROPs that need a selected monoidal product, and graded monoidal laws, belong downstream to `std::monoidal` (#199/#201/#204). The strength is *data* in closure-free Core, not inferred from unavailable capture/currying; an execution module that is not itself a Monad must say so (#199/#206/#207/#303). Physical admission follows #304's two-tier foundational/facade test; a convention alone is insufficient unless it changes or records which physical quantity/action/world interpretation is selected.

**Constructive fast `std::structure`:** algorithm-first named operations have selected, revision-bound ordinary `.vast` bodies and mandatory declared correctness claims. Apply #184 to all code: Ownership/Borrow and Core Safety are mandatory, while every mathematically applicable Domain obligation is also mandatory; there is **no namespace-wide Ownership/Borrow-only exemption**. Extensional set/group/ring claims require independent Lean evidence bound to the accepted Core. Finite group/ring tables are *presentations and checked constructors of #311/#312 models*, not independent competing `FinGroup`/`FinRing` mathematical types (#263/#401/#402). No CS/MS/CF or Universe Charter exception is created.

A Core mechanism may support a mathematical `std` contract without making its concrete mathematical operations compiler intrinsics. Importing a package must not silently expand edit authority, executable capabilities, physical claims or the trusted proof boundary.

### 2. Normative admission test

A proposed `std` mathematical operation **MUST** document all of the following.

**A. Mathematical denotation, or named computational algorithm (see §2A′).** Mathematical `std` operations have an implementation-independent denotation with explicit data and hypotheses (coefficient domain, order, topology, measure, domain, representation, metric, branch or phase). Two exact implementations target that denotation up to the **declared equivalence/canonical form**. A `std::structure` named algorithm instead has an explicit versioned accepted `.vast` operational body and a **mandatory stated result claim**, with checked evidence status. Neither names nor matching shapes establish identity.

**A′. Computational operations and representation-dependence (`std::structure` only).** For each public named operation declare its inputs, chosen representation, observable behavior, error/termination boundary, **required correctness claim** (e.g. sorted permutation or stable sorted permutation), extensional equivalence and evidence status (`specified`, `tested`, `kernel-proved`, `conditional`, `unsupported`). Distinguish:
- **Invariant** operations, which descend along the declared quotient/equivalence and meet §2A's result-denotation test (e.g. `FinSet.contains/cardinality`, DSU `same/size/count`, and stable sorting under a lawful total preorder; use Lean core's `List.mergeSort` lemmas when suitable).
- **Representation-dependent** operations, which are only meaningful relative to an explicit representation/view and must not masquerade as extensional maps (e.g. quicksort equal-key order, DSU `find` root, HashMap iteration and order-sensitive FinSet traversal). Changing an observable pivot/tie/iteration policy is an API/revision change; a correct quotient lift needs a checked well-definedness relation (#350).
A named algorithm's body fixes **execution**, not an automatic proof of its promised sorting/search/data-structure postcondition. A claim is mandatory even when a proof is pending. #389/#391/#394/#395/#399 are design owners; #388 freezes the release subset.

**B. Foundational target, not a selected approximation protocol.** The public operation specifies an object, map, invariant, equation or structurally canonical computation in the mathematical theory itself. Its meaning is **not** the output of one chosen iterative/discretization/sampling strategy for approximating a different target. A refinement count or stopping rule supplied to obtain an approximate answer remains a realization policy, even if that algorithm is deterministic and well defined.

**C. No hidden numerical choice in the mathematical result.** The denotation MUST NOT depend on a default approximation tolerance, mesh, sampling rule, truncation threshold, convergence check, numeric branch heuristic or secretly chosen solver. Resource exhaustion may produce a reported failure or unsupported result; it must not silently redefine success. Mathematical choices that truly change the object (e.g. a term order, measure or boundary condition) are explicit **semantic data**, not hidden numerical options.

**D. Law, domain, equivalence and evidence contract.** State algebraic/analytic hypotheses, relevant domains, regularity, object/basepoint identity, equality notion, admissible scalar/profile, error and failure behavior, and which obligations are checked, assumed or not supported. No general termination, existence, equality decision, numerical guarantee or formal theorem may be inferred from an abstract type name.

The test is **necessary but not an automatic theorem of admission**. A mathematical formula can define an unbounded number of distinct algorithms. A proposal must justify that its public operation is foundational rather than simply one selectable method in an approximation family. Admission decisions, including exclusions, are made explicitly and versioned through the procedure below.

### 3. Deliberate positive and negative boundary examples

| Mathematical target in `std` | Permitted implementation / external realization | Deliberate exclusion from the `std` semantic API |
| --- | --- | --- |
| Reduced Gröbner basis over an admitted **exact field**, with fixed monomial order | Buchberger or F4 and independently checked certificates | Claims that machine Float satisfies exact `Field` laws or an effective exact-arithmetic capability, or an unspecified term order |
| Typed finite composition/contraction | Dense, sparse, GEMM/BLAS kernels with explicit numerical policies | One mandatory BLAS implementation or exact-equality claims from floating output |
| Abstract Lebesgue integral for an explicit measure | External quadrature/cubature | Implicit `integrate` using a hidden step/tolerance |
| Typed ODE/PDE equation and its mathematically specified solution object/space | External Runge–Kutta, FEM and other solver packages | A built-in default time step, mesh, adaptive convergence policy |
| `eigen(H) = (Σ_H, ℱ_H)` for an admitted finite endomorphism | Optional numerical LAPACK observations with basis/error provenance | Implicit numerical diagonalization or canonical eigenvectors at degeneracy |
| Spectral measure of an admitted infinite-dimensional self-adjoint operator | Explicit numerical approximation of projections/spectral integrals | Automatic discrete eigenbasis for continuous spectrum |
| Equivariant `Hom_G(V,W)` and typed tensor meaning | Optional block-sparse and fusion-tree representation | DMRG or symmetric-TN optimization as mandatory std algorithms |

**Why the quadrature boundary needs both A and B:** a fixed Gauss–Legendre rule `Q_n` is a perfectly precise mathematical functional and exact on its specified polynomial subspace. That fact alone does not make the *selection of `Q_n` to approximate an integral* a foundational `std` evaluator. Its `n` is a method/refinement decision for an independently specified integral, not an intrinsic requirement of the input measure/function. Orthogonal-polynomial structures may be mathematical objects in `std`; a quadrature package remains an optional consumer of them.

For finite spectral semantics, `eigen(H)` is the spectral scheme together with its module, retaining multiplicity/Jordan information. A dense eigensolver may implement an observation backend; its eigenvector ordering, gauge, degeneracy handling and numerical errors are not intrinsic. The infinite-dimensional spectral theorem has the distinct projection-valued-measure contract.

An algorithm-free abstract definition may be admitted as **specified but not executable**. The absence of a universal solution procedure for infinite-dimensional Hilbert spaces, general schemes, or nonlinear PDEs is not a reason to expel their mathematical vocabulary from `std`.

### 4. Mathematical family boundaries

The initial *responsibility spine* consists of:

- `std::algebra::{group,ring,field,representation}`: groups/actions/homomorphisms; rings/modules/ideals/quotients; fields/extensions/finite Galois structures; representations, characters, tensor multiplicities and `Hom_G`. Exact executable profiles and hypotheses are explicit. For `Rep(SU(2))`, a multiplicity-free CG map still needs basis, normalization and phase conventions. `Hom_G` exists for larger multiplicity without selecting a preferred intertwiner.
- `std::geometry`: ordinary `Scheme`, affine/projective constructions, indexed opens, covers, sheaves and checked object gluing; separate `CInfScheme` and smooth gluing; and appropriate jets. Algebraic-variety and smooth-manifold classifications are independently checked `IsVariety` / `IsSmoothManifold` properties on the relevant schemes, **not** standalone `Variety` / `Manifold` abstract types or privileged modules (#360). `std::geometry::complex` owns almost-complex structure (`J² = -id`) only; integrability is a separately proved property, not an implicit std guarantee. `std::geometry::symplectic` owns closed, nondegenerate forms and their exact evidence under existing checkers (#211). Kähler geometry is a downstream ecosystem composition of these mathematical ingredients and additional compatible integrability/metric proofs, **not** a privileged std namespace or a separate checker. Charts/atlases are optional local certificates rather than mandatory stored representations. No implicit `Scheme ↔ CInfScheme` coercion.
- `std::analysis`: functional-analytic Banach/dual/distribution objects; **genuinely infinite-dimensional** complex Hilbert spaces with domain-bearing unbounded operators and distinct symmetry/self-adjointness; measure and abstract integration; typed ODE/PDE equations, weak/regular solutions and jet relations. `𝒟`-modules are a **linear** differential-equation specialization, not a representation of arbitrary nonlinear equations. No compulsory numerical probability/sampling subsystem.
- `std::linalg`: finite linear maps, tensor ports, duality, bases and contractions with object/endpoint identity. Neither complex conjugation nor a metric/Hermitian dagger is inserted by tensor contraction. The `Hom_G` equivariance contract is shared with representation theory; sparse/fusion-tree storage is a chosen realization with tracked gauge/basis.
- `std::differential`: universal C∞ differentials, comparison with analytic Fréchet and polynomial Kähler profiles, certified reverse cotangent pullback and mathematical Weil/HVP semantics (#381/#161). Reverse mode is the **single mandatory standard numerical AD route**; a metric is required for vector `grad`, not cotangent HVP. Selected backward conventions remain explicit.
- `std::structure`: constructive finite algorithms and containers; exact claims are divided between extensional/invariant and explicitly representation-dependent operations under §2A′. `FinSet` is an executable set presentation; `fingroup`/`finring` are table/certificate fronts to the existing #311/#312 Lawvere models, not separate mathematical types. Named sorting claims are mandatory even when only tested; C/C++ parity is a measurement target (#263/#389/#391/#401/#402).
- `std::validated`: finite proof-carrying numerical enclosures and certificate interpretation (#244/#293), separate from exact polynomial/field algorithms and native rounding/FMA policy.
- `std::ieee754`: explicitly named pure finite IEEE reference contracts (#322), distinct from the `monad::float` execution/flag policy and first-party bundled realization backends.
- **Spectral vocabulary:** algebraic finite `eigen(H)` and infinite Hilbert spectral measures use their different declared mathematical profiles.

The names above identify intended responsibility boundaries, **not** a claim that all nested APIs, algorithms or syntax have been implemented or that the exact final module nesting is already frozen.

### 5. Exact coefficients, smooth meaning and numerical realizations

Machine floating-point representations **MUST NOT** instantiate the exact mathematical `Field` laws or satisfy an effective exact-arithmetic algorithm's requirements by name. `ExactField` is **not** a separate mathematical theory: a supported exact algorithm requires a selected `Field` model plus verified computational capabilities (effective exact operations, equality/zero decisions and applicable evidence; #313). Historical prose mentioning `Float32`, `Float64` and `Complex<Float64>` is **not** the implemented syntax: the present resource parser accepts bare `F64` and `Complex<F64>`. #318/#322 propose typed `F32<RR>`, `F64<RR>` and `F64<CC>` representations; migration must resolve bare-`F64` ambiguity by edition/versioned desugaring or explicit rejection and preserve source provenance, with finite IEEE reference semantics separate from `monad::float` execution policy. In particular, a type checker must not accept a floating-point-coefficient Gröbner basis as an exact-field algorithm without an explicit supported exact reinterpretation/conversion.

Machine floats are not themselves `C∞`-rings. A numerical scalar profile **realizes an ideal real/complex smooth operation** through a declared representation and accuracy/rounding/exception policy. A floating input's finite bit pattern may be interpreted as an exact represented number at an explicit boundary; later machine operations do not thereby become exact field operations.

Certified interval/ball/enclosure arithmetic may be admitted as **separate numerical profiles** with soundness obligations, not as automatic exact-field instances. Native-library choice, ABI, rounding, finite/nonfinite behavior, error estimates and certificate provenance remain visible where required. A numerically successful GEMM/eigensolver is not a proof of a symbolic identity, and different BLAS providers need not return the same bits.

### 6. Differentiation and the extension boundary

For a supported smooth map `f: X → Y`, the standard numerical AD result is a basepoint-indexed **cotangent** pullback

`pullback(f, x, eta): CoTangent<X,x>` with `eta: CoTangent<Y,f(x)>`.

The compiler/std contract may linearize admitted typed IR and structurally transpose the certified linearization using the **algebraic dual pairing**. Reverse execution need not create closures or silently conjugate complex values; `grad` additionally requires an explicit compatible metric. This privileges a verified whole-program route, not a claim that library-based tracing is logically impossible.

Forward mode is a legitimate *optional execution interpretation* of admitted smooth programs; `std::differential` owns the mathematical Weil-lift and forward-over-reverse/HVP comparison semantics (#381/#161), while third-party packages may supply execution engines. It uses base change to a Weil algebra such as `ℝ[ε]/(ε²)`. Although `std::algebra` can construct the quotient ring, this is usable only when `std` smooth primitives (`sin`, `exp`, etc.) expose lawful generic `C∞`/derivative-tower interpretations: a float-only `exp` method is insufficient. Third-party forward interpretation must not require exclusive method edits to `std` owners. The reverse transformation must preserve the coefficient/rule and residual dependencies needed for admitted higher-order composition. The required conformance demonstration is **forward-over-reverse Hessian-vector product**, not merely a stand-alone dual-number demo (tracked in #161). No public standard forward/JVP engine is required.

**Custom pullback contract:** generic owner/capability attachment and checked IR hooks belong to Core; `std::differential` defines linearization/pullback rule semantics and validation obligations; external packages own their concrete implicit/adjoint rules. A rule must retain its function identity, authority/delegation, validity domain, basepoints, scalar/basis/metric restrictions, residuals, evidence status, source/package version and dependency provenance. Imports and successful type checking **MUST NOT** silently turn a third-party rule into a `std`-verified theorem. Unauthorized foreign-function rule injection or a globally winning override is rejected (tracked in #163).

**Optimizer obligation:** the rewrite judgment in differentiable contexts concerns the declared **(primal, selected pullback)** contract, not just primal equality. For example, `relu(x)` and `(x+abs(x))/2` agree as values, but with zero-selected slopes for both nonsmooth primitives at zero their selected backward slopes are 0 and 1/2. Such a rewrite is illegal without an appropriate domain/selected-rule equivalence. On a shared admitted smooth open, ordinary derivative equality can justify a rewrite. Numerical re-association also remains subject to its declared floating-point policy. Coordinate the IR/Lean checker with #159; the concrete optimizer regression is tracked in #164.

### 7. Provenance and acceptance states

Keep at least the following *independent* information dimensions; they are **not** one total trust ranking:

- **Mathematical denotation:** specified object/map, assumptions, equivalence and regularity.
- **Executable support:** unsupported, supported exact/reference profile, or a selected numerical backend with declared preconditions.
- **Proof status:** unverified, assumed, tested, or checked against the actual declarations by admitted Lean-kernel-checkable evidence.
- **Numerical evidence:** unverified estimate, measured residual, certified enclosure or separately proved error bound, with backend/policy identity.
- **Source and authority:** owning function/module/package, rule contributor, delegation, version and dependencies.
- **Physical meaning:** separately stated model/experiment/limit assumptions, not inferred merely from a derivative or solver result.

The checked source-to-IR/Core-to-codegen boundary cannot accept forged evidence, stale assumptions, or a third-party solver's assertion of success as a proof. The general independent semantic-checker architecture and exact Lean acceptance obligations belong to #159 and related implementation issues. This ADR does not assert those checkers have already been implemented.

### 8. Admission and amendment procedure

The shared [issue and PR review guide](../std-issue-governance.md) is a non-normative shorthand for documenting this procedure without duplicating all governance boilerplate in every tracker. It does not alter the admissions or proof gates below.

A frozen charter and a growing mathematics-first standard library are compatible **only if admission is reviewable**. Adding a `std` family or an operation that changes admitted semantics **MUST** come through an ADR/amendment proposal containing:

1. **Contract and jurisdiction.** Proposed name/ownership, mathematical target, exact domain and hypotheses, input/output and basepoint identities, structural laws, intended other-`std` interactions, and an explicit Core/`std`/backend split.
2. **Admission argument.** Apply A–D above and explain the denotation's uniqueness up to stated equivalence. Explain why the proposed API is foundational rather than one numerical approximation scheme; identify excluded algorithms and implicit-choice pitfalls.
3. **Execution and evidence profile.** Give an executable reference implementation and independent conformance for **profiles claimed executable**, or explicitly mark an abstract structure as **specification-only** with a worked well-formedness example and unsupported-execution boundary. State checking/proof assumptions, native numerical trust and provenance obligations. Do **not** demand a universal reference evaluator for arbitrary Hilbert spaces, schemes or PDEs.
4. **Negative tests.** Include rejected wrong domains, base/endpoint/coefficient/metric/equivariance/regularity, illicit authority escalation, hidden approximation choices and forged/certification-laundered evidence, as applicable. Identify which tests are proposed and which were executed.
5. **Compatibility and public-name audit.** Check existing method/function owners, ambiguous dispatch, current public names and prior ADRs. Cross-link the implementation tracker, record version/migration effects and reconcile conflicting draft text without rewriting historical source records.

The family is admitted by an explicitly reviewed charter change; the prior charter is not silently expanded by an implementation PR, import, popular package, or an internal compiler convenience. The ADR itself can be superseded through a later recorded decision.

### 9. Mathematical alignment and Oracle dependency independence

This amendment records the first, bounded increment of
[#285](https://github.com/MGYamada/Vastitas/issues/285) through the §8 review
procedure. It does not adopt an implementation or completion claim for the
entire future four-package architecture.

**Mathematical alignment and build dependencies are separate contracts.**
Following [#278](https://github.com/MGYamada/Vastitas/issues/278), applicable
`std` mathematical definitions, laws, hypotheses and operation conventions
must agree with the corresponding pinned Lean/mathlib definitions. In
particular, exact field inversion remains totalized at zero; a formula's
applicability hypotheses must still be checked. Machine floats do not acquire
exact field laws. This migration retains mathlib v4.35.0, commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, as the mathematical reference, not
as an Oracle package requirement. An upstream semantic change requires review;
removing an import is neither a different mathematical definition nor a conformance proof.

The current executable kernel and proof-only Oracle **MUST NOT** depend directly
or transitively on Mathlib. For this increment, `lean/` may require only the
actual local `lean-kernel/`, which itself has no external Lake dependencies.
Both stay on the pinned Lean v4.35.0 distribution. Core proofs replace the
Oracle's rational-cast and sorted-permutation wrappers; the existing pointwise
list correspondence uses a proof-local nil/cons relation instead of a transitive
Batteries import. Existing theorem hypotheses, source-to-Core connections and
proof scope must be preserved. Proof deletion, `sorry`, `admit` and additional
unproved axioms are not migration mechanisms.

The official Lean kernel remains authoritative. The allowed axioms remain
exactly `propext`, `Classical.choice`, and `Quot.sound`. An optional independent
export audit cannot replace this acceptance or expand the allowed set.
CI must build and audit the complete Oracle without a Mathlib cache, check
source imports and both Lake configurations/complete manifests, and reject
deliberate direct and transitive dependency regressions. The separate ordinary
compiler CI must continue to work with the Oracle directory absent.

This amendment introduces no public `std` API, executable numerical profile or
mathematical family. The declaration-local `Forall₂` relation preserves
length and positional correspondence; it does not claim a reusable mathematics
library or occupy Batteries' global name. The associated regression checks and
their execution status are recorded separately from mathematical conformance.
The [verification boundary](../verification.md) documents the changed proof
dependencies and required official build/axiom checks.

#### Daleckii–Krein mathematical foundation (bounded addition, 2026-11-02)

Introduce `lean-bridge/` as an independent, proof-only Lake package for the
important [Daleckii–Krein theorem](../daleckii-krein.md). It uses the exact
Mathlib reference and Lean version in §9. Its initial dependency is only pinned
Mathlib and its locked transitive packages; it is not a library target inside
`lean/`, nor a dependency of the kernel, Oracle, runtime or ordinary build.
Separate CI builds it, audits all bridge declarations against the unchanged
three-axiom allowlist, and replays its proof modules with the official kernel.

The result identifies the real Fréchet derivative of Mathlib's actual continuous
functional calculus at a finite-spectrum self-adjoint element. Its complex
Hermitian matrix specialization includes repeated eigenvalues. This is a
mathematical foundation for future spectral AD, not a public `std` operation,
an executable spectral algorithm or a proof about a fabricated Core model.
The documentation fixes the exact hypotheses and records the missing
representation, cotangent-rule and source/native correspondence obligations.

This increment introduces no public mathematical family or method authority,
and does not complete #285's four-package architecture. `VastitasMath` and
the implementation correspondence layer remain future work.
The kernel/Oracle dependency policy in §9 stays closed; future bridge imports
of implementation or independent mathematics packages require an explicit
policy amendment.

Independent `VastitasMath`, conformance manifests and correspondence
proofs remain subsequent work under #285. The first separate pinned-Mathlib
`VastitasBridge` package is the bounded mathematical increment described above.
The oracle dependency boundary and the mathematical correspondence obligations are verified separately.

#### Implementation correspondence in the bridge (amendment, 2026-11-12)

The bounded addition above requires an explicit policy amendment for a bridge
import of an implementation package. This is that amendment, for two packages
of the repository: the kernel, which is the implementation, and the oracle,
which holds the proofs about it. The bridge has required them since
4 November 2026 (commit `449b02d`). The acceptance records of
[Stage 2](../stage2-acceptance.md) and [Stage 3](../stage3-acceptance.md)
state the dependency, and no amendment of this record stated it before this
one. The amendment records the dependency as it stands and sets its limits.
It changes no code.

**The bridge may read the kernel and the oracle, one way.** `lean-bridge/` may
require the local packages `lean-kernel/` and `lean/` by path, and its modules
may import `VastitasKernel` and `VastitasOracle`. The purpose is the
implementation correspondence. A bridge theorem that speaks of the compiler
**MUST** read the definitions of the kernel and of the oracle themselves. A
copy or a model of them in the bridge is not a correspondence.

The policy of §9 on the kernel and the oracle is unchanged, and these
conditions hold for the bridge:

1. **One direction.** The kernel, the oracle, the generated programs, the
   native runtimes and the ordinary build **MUST NOT** depend on the bridge or
   on Mathlib, directly or transitively. `lean-kernel/` has no Lake dependency,
   and `lean/` requires `lean-kernel/` alone.
2. **No part in acceptance.** The acceptance of a program by the compiler
   **MUST NOT** depend on the bridge. No check, code generator or runtime
   reads a bridge theorem.
3. **A closed package graph.** The bridge **MUST** use the Lean toolchain of
   the kernel. Its path dependencies are `../lean-kernel` and `../lean` and no
   other. Its only direct Git dependency is the pinned Mathlib reference of
   §9, and its manifest locks every transitive dependency to a commit.
4. **Proof only.** The bridge **MUST NOT** have an executable target, and
   every module of the bridge **MUST** be in the import closure of its root
   module `VastitasBridge`. `sorry`, `admit` and an axiom outside `propext`,
   `Classical.choice` and `Quot.sound` are not admitted.
   `lean-bridge/Audit.lean` audits every declaration of that closure against
   the list.
5. **Changes.** A change to the kernel, to the oracle or to the bridge
   **MUST** keep the bridge building and audited. A bridge theorem that a
   specification cites keeps its statement, or the change updates the
   citation and its pin under review. A bridge theorem that an acceptance
   record cites keeps its name and its statement, because the acceptance
   records are archived and are not edited. Proof deletion, `sorry`, `admit`
   and additional unproved axioms are not migration mechanisms here either,
   as §9 says of the oracle.

A bridge theorem is a theorem of mathematics in Mathlib. A correspondence
theorem among them states the mathematical meaning of a definition of the
kernel. Neither is checker acceptance. Neither states anything about
floating-point results, and neither is a proof that an executable computes
what the checked program denotes.

These checks enforce the conditions:

- Conditions 1 and 3: `scripts/check_boundaries.py` checks the Lake graphs
  and the Lean imports of the kernel, of the two runtimes, of the oracle and
  of the bridge, with regressions in `scripts/test_check_boundaries.py`.
- Conditions 1 and 2, for the ordinary build: the job
  `compiler-without-mathlib` of the workflow `ci.yml` builds and tests the
  compiler in a checkout that holds neither `lean/` nor `lean-bridge/`.
- Condition 4: the workflow `lean-bridge.yml` builds the bridge, runs
  `Audit.lean` and replays the bridge modules with the official kernel.
  `Audit.lean` also requires the principal theorems of the bridge by name,
  so a missing theorem fails the audit. It does not compare statements.
- Condition 5, for a theorem that a specification cites: `docs/spec/pins/`
  holds its name, its module, its kind and a hash of its statement.
  `scripts/check_spec.py` checks that every cited theorem is pinned, and
  `scripts/spec_resolve.lean`, which `lean-bridge.yml` runs for the bridge,
  checks each pin against the declaration.

No script checks that the bridge has no executable target, or that every
file under `lean-bridge/VastitasBridge/` is in the import closure of the
root module. At this date both hold. No check compares the statement of a
theorem that only an acceptance record cites. Review keeps these three
points.

> **Update, 2026-11-13.** `scripts/check_boundaries.py` checks the first two
> points ([#743](https://github.com/MGYamada/Vastitas/issues/743)): the
> bridge declares one library, `VastitasBridge`, with its default root, and
> no executable, and every file under `lean-bridge/VastitasBridge/` is in the
> import closure of the root module. `Audit.lean` requires by name the
> bridge theorems that the acceptance records cite. Review keeps the third
> point: the statement of a theorem that only an acceptance record cites.

At this date the bridge holds three groups of theorems, by directory:

- `VastitasBridge.Analysis`: the Daleckii–Krein foundation, which is not
  about a definition of the kernel;
- `VastitasBridge.AlgebraicGeometry`: the correspondence of the exact affine
  algebra checker with Mathlib;
- `VastitasBridge.Differential`: the correspondence of smooth affine
  differentials, of the compiled reverse Core and of metrics.

[Verification boundaries](../verification.md) states the theorems and their
assumptions.

This amendment admits no `std` family and no public API, and it changes no
admission of §10. It does not complete the four-package architecture of #285:
`VastitasMath` and the conformance manifests remain subsequent work. An import
of any further package by the bridge, and any import in the other direction,
requires its own amendment.

### 10. Smooth affine differentials and metrics (amendment, 2026-11-04)

This amendment admits two families through the §8 procedure:
`std::differential` and `std::geometry::metric`. It also admits the module
`std::geometry::smooth::affine` under the `std::geometry` family of §4. All
three serve the finite profile of historical Stage 3. The amendment also
records the decision that a smooth manifold has no type of its own. It admits
these contracts; it does not claim that they are implemented or proved. The
History section at the end of this chapter links the tracker and the issues
that this section refers to.

#### Terms

- A *smooth affine object* is a declared smooth real affine space
  `Affine(n)[c₁, …, cₙ]` with named coordinates. It denotes `ℝⁿ`.
- A *sealed classification* is a classification whose members are fixed by its
  declaration. The smooth affine objects form the sealed classification
  `CInfAffine`.
- A *seed* is the covector that a pullback starts from.
- *Executable kernel* means the Vastitas checker and runtime in
  `lean-kernel/`, written in Lean. It is distinct from the official Lean
  kernel of §9.
- The *wire* is the JSON request from the Rust frontend to the executable
  kernel.

#### Contract and jurisdiction

- **Smooth affine objects.**
  - Each declaration introduces one object. Two declarations of the same
    dimension introduce different objects.
  - Smooth affine objects belong to `CInfAffine`. They must not index the
    Stage 1 `Scheme` or `CInfScheme` families, or the Stage 2 presented
    families. Objects of those families must not index the smooth families.
  - Reconciling `CInfAffine` with the Stage 1 `CInfScheme` remains open.
- **Smooth maps.**
  - A smooth map `ℝⁿ → ℝᵐ` is given by `m` polynomials with exact rational
    coefficients in the source coordinates. It denotes the real polynomial
    map.
  - Two smooth maps are equal when their coordinate polynomials are equal.
    Over ℝ this is equality of the real maps.
- **No manifold type.**
  - A smooth manifold is a `CInfScheme` object together with checked
    `IsSmoothManifold(X, n)` evidence. That evidence requires Hausdorffness,
    second countability and locally standard C∞ charts.
  - There is no `Manifold`, `CInfManifold` or `Variety` type, and no
    `std::geometry::smooth::manifold` module.
  - Gluing and `IsSmoothManifold` evidence are outside this amendment.
- **`std::differential`** owns metric-free differentiation, the
  `pullback(f, x, eta)` of §6. This supersedes the earlier assignment of metric-free
  differentiation to `std::geometry::smooth`.
  - For a smooth map `f`, a point `x` and a seed `η` over `f(x)`, the pullback
    is the covector `η ∘ Df(x)` over `x`.
  - In this profile, points are run-time values, so the basepoint index of §6
    is checked at run time. A seed over another point gives the failure value
    ⊥. ⊥ is absorbing, and it equals no covector.
  - The differential `dφ` at `x` of a smooth function `φ: X → Affine(1)` is the
    pullback of the coordinate covector `dt` at `φ(x)`.
  - `std::differential` also owns `gradient(φ, x, using = g, evidence = e)`,
    the `grad` of §4 and §6. It is the ordinary library composition
    `sharp(dφ_x, using = g, evidence = e)`, not a differentiation primitive.
    This also supersedes the earlier assignment of `gradient`
    to `std::geometry::metric`.
- **`std::geometry::metric`.**
  - A metric `MetricForm<X>` is a symmetric bilinear form on a smooth affine
    object. It is given by a symmetric rational Gram matrix `G` in the declared
    coordinates of `X`.
  - Evidence is declared separately. It has two kinds, `nondegenerate(g)` and
    `riemannian(g)`, and it names the metric it certifies.
  - `flat(v, using = g)` maps a vector `v` at `x` to the covector `Gv` at `x`.
  - `sharp(α, using = g, evidence = e)` maps a covector `α` at `x` to the
    vector `G⁻¹α` at `x`. `e` must be `nondegenerate(g)` evidence;
    `riemannian(g)` evidence is the wrong kind for `sharp`.
  - The general metric design requires `IsSmoothManifold` evidence for its
    base. This profile uses
    declared smooth affine objects only.
- **Split between Core, `std` and backends.**
  - Core supplies generic indexed families, checked declarations, evidence
    records and code generation. Core gains no rule keyed by a type name.
  - `std` declarations bind the executable kernel's runtime routines as
    primitives, as the Stage 2 presented-algebra profile does.
  - The reverse pass is a runtime routine of the executable kernel. The
    compiler emits no reverse Core in this profile. The
    [amendment of 2026-11-06](#compiled-reverse-core-amendment) admits
    compiled reverse Core and keeps this routine for the steps that compiled
    Core does not open.
  - The executable kernel checks every declaration before code generation.
  - There is no selectable backend. Floating-point backends are outside this
    profile.

#### Laws

- The pullback is linear in the seed.
- Pullback along the identity is the identity.
- Pullback along `g ∘ f` at `x` equals pullback along `g` at `f(x)` followed by
  pullback along `f` at `x`.
- `sharp(flat(v)) = v` and `flat(sharp(α)) = α` for a metric with
  nondegeneracy evidence (the `using` and `evidence` arguments are elided).

#### Admission argument

- **A, intrinsic denotation.**
  - The pullback of a seed `η` is `Df(x)ᵀη = η ∘ Df(x)`, where `Df(x)` is the
    Fréchet derivative of the real polynomial map at `x`. It does not depend on
    the algorithm that computes it.
  - Two covectors over one point are equal when their components in the dual
    basis of the declared coordinates are equal.
  - `flat` and `sharp` are the linear maps given by `G` and `G⁻¹`.
- **B, foundational target.**
  - The pullback is the action of the cotangent functor on a smooth map at a
    point.
  - `flat` and `sharp` are the musical isomorphisms of a selected metric.
  - Finite differences and floating-point AD are realizations, not this
    denotation.
- **C, no hidden numerical choice.**
  - Arithmetic is exact over the rationals.
  - The profile infers no metric, including the Euclidean metric.
  - Nondegeneracy and positivity are never inferred from a sample, a tolerance
    or a type name.
- **D, contract.**
  - Basepoints, objects and variance (vector or covector) are explicit.
  - A wrong object, a wrong variance or a wrong metric selection is a static
    error. A wrong basepoint gives ⊥.
  - Polynomial maps are smooth on all of ℝⁿ, so the profile has no domain or
    regularity hypothesis.
  - The planned Stage 3 acceptance map must keep four kinds of claim
    apart:
    - structural facts about the runtime, whose proofs belong in the oracle;
    - the Fréchet comparison, whose proof belongs in the mathlib bridge;
    - the polynomial Kähler comparison, whose proof belongs in the mathlib
      bridge;
    - tests, which are evidence but not proofs.

#### Execution and evidence profile

- **Executable profile.** The profile consists of:
  - exact rational polynomial maps between smooth affine objects of dimension
    at most 16, the value of the `algebraGenerators`
    [limit](../appendix/limits.md). The implementation records this use in
    that table;
  - rational points;
  - constant rational metrics.
- **Saved and recomputed forward values.**
  - The *saved-tape* reverse pass stores every intermediate point during a
    forward pass.
  - The *recomputing* reverse pass evaluates each intermediate point again.
  - Both passes must give the same covector.
- **Scalars.** Exact rationals stay inside the runtime. They surface as `Int`
  inputs and `Pair<Int>` observations.
- **Wire.** The profile's forms are optional records of the wire protocol.
  A request of another version is an error (`E_PROTOCOL`).
- **Independent reference.**
  - The executable kernel must match a fixture generated from
    `scripts/metric_free_reference.py` and `scripts/metric_reference.py`.
  - These references cover the real plane only: maps ℝ² → ℝ², functions
    ℝ² → ℝ and 2 × 2 Gram matrices. Dimensions 3 to 16 have no independent
    reference.
- **Certificates.**
  - Nondegenerate evidence is an exact inverse. Riemannian evidence is an exact
    `L D Lᵀ` factorization with positive `D`.
  - The executable kernel must compute each certificate and check it again
    before acceptance. Certificates never come from the wire.
  - Evidence is sound because the kernel re-checks it. That the kernel's
    certificate computation succeeds for every invertible or
    positive-definite form is tested, not proved.
- **Trust.** Native tests are evidence, not proofs. Native refinement of the
  runtime is not claimed.

#### Outside this admission

- Compiler-emitted reverse Core. The
  [amendment of 2026-11-06](#compiled-reverse-core-amendment) admits it within
  its boundary.
- The forward-over-reverse Hessian-vector product that §6 requires, with its
  Weil-lift semantics. This profile does
  not discharge that requirement. Forward mode stays a third-party
  interpretation (§6).
- C∞-ring differentials as modules. This amendment does not admit
  them.
- Custom derivative rules and non-polynomial primitives. Without custom
  rules, authority escalation does not apply.
- Complex AD, closures and checkpointing
  beyond save-all and recompute-all.
- Gluing and `IsSmoothManifold` evidence.
- Position-dependent metrics, `signature`, `causal_kind` and orthogonal
  complements.
- Floating-point realizations and performance.

#### Negative tests

The Stage 3 profile must reject each of the following with its own diagnostic.
The [Stage 3 acceptance map](../stage3-acceptance.md#acceptance-conditions)
records the test that runs each case. A case without a test there remains
proposed.

- **Objects:** an implementation mismatch, a dimension that differs from the
  coordinate count, `spec` under a smooth implementation, and a smooth global
  (`E_SMOOTH`).
- **Families:** smooth objects in Stage 1 or Stage 2 families, and the reverse.
- **Maps:** a map whose image polynomials use the target's coordinates instead
  of the source's.
- **Pullbacks:**
  - a seed over another object;
  - a vector where a covector is required;
  - a tape from another point.
- **Metrics:**
  - an asymmetric, wrong-size, non-constant or foreign-object metric;
  - an omitted metric, including an implicit Euclidean default;
  - an ambiguous metric selection.
- **Evidence:**
  - a singular metric claimed nondegenerate;
  - an indefinite metric claimed Riemannian;
  - `sharp` without evidence, with wrong-kind evidence, or with evidence for
    another metric.
- **Inputs and transport:** floating-point inputs, a wire payload that
  carries a certificate, and tampered Core.

The profile must also show failure semantics: a seed over another point
gives ⊥, and ⊥ propagates through a wrong intermediate basepoint.

#### Compatibility and public-name audit

- **Operation names.**
  - `std::differential` admits `pullback`, `differential`, `linearize`,
    `backward` and `gradient`. `pullback` is the operation of §6, and its wire
    operation is `cotangent_pullback`. `gradient` is the `grad` of §4 and §6.
    The first four exports are primitives. The fifth is an ordinary checked function.
  - The smooth map type is `Smooth<X, Y>`, and the tape type is `Tape<X, Y>`.
  - These names must not shadow existing names. Smooth-map `compose` and the identity must not be ambiguous
    with `std::geometry::compose` and `std::geometry::smooth::id`.
- **`MetricForm`.**
  - `MetricForm` is nominally distinct from the diagonal Hermitian `Metric`
    of resource programs. Neither converts to the other.
  - `MetricForm` is also distinct from `MetricSpace`.
- **`Affine` forms.**
  - The declaration forms `Affine(n)[c₁, …, cₙ]` and `Affine(K, n)[…]` appear
    in declarations only. `Affine(K, n)[…]` is sugar for the Stage 2
    `spec[…] over K`.
  - In function bodies, `Affine(n)` keeps its Stage 1 meaning as the
    descriptor primitive of `std::geometry::scheme` or `std::geometry::smooth`.
  - `geometry_compat` resolves `Affine(QQ, n)` and `Affine(CInfReal, n)`.
  - A smooth affine declaration names its implementation, for example
    `SmoothR`. So the goal of declaring smooth space without naming a `CInfReal`
    implementation is met only partly.
- **Packages.**
  - The `std::differential` package depends on the geometry package, including
    `std::geometry::metric`.
  - The geometry package does not depend on `std::differential`.
  - The pullback and `differential` must not depend on any metric declaration.
- **Versions and migration.**
  - The profile adds no wire protocol version.
  - Existing programs keep their meaning.
  - The `Metric` of resource programs keeps its name. A rename is a separate
    decision.

#### Canonical object parameters for derived operations

For [#626](https://github.com/MGYamada/Vastitas/issues/626), use the
finite specialization path for an ordinary function over a declared
smooth affine object. A static parameter `X: Canonical<CInfAffine>` ranges
over declared objects of that classification. Every occurrence in the
function's input families must agree on one canonical declaration ID.
An object passed at runtime, an equal dimension and an expected return type
cannot supply this ID.

The definition resolves the families and the fixed endpoints in its own
scope. The checker checks the symbolic signature and body even if no call
selects the definition. A call supplies the substitution from its input
types. The two compiler passes discover the required instances, seal the
keys and check the concrete Core for each instance. The existing work,
specialization and declaration limits apply. There is no runtime object
argument and no change to the signatures of `Fn` values.

#### Static metric and evidence parameters

Use the following declaration in `std::differential`.

```vast
pub fn gradient<X: Canonical<CInfAffine>, g: MetricOn<X>, e: Nondegenerate<g, Cotangent, Tangent>>(
    phi: Smooth<X, Line>, x: Smooth<Pt, X>
) -> Tangent<X> {
    e::sharp(differential(phi, x))
}
```

The call `gradient(phi, x, using = G, evidence = E)` names two declarations
in the caller's scope. Both selectors are required, in that order. The
`MetricOn<X>` binder lets the caller supply the metric family. The
compiler checks its `metric_form` representation and its nominal domain.
It checks that `G` belongs to that family over the inferred object and
that `E` certifies nondegeneracy of that exact metric. The differential
package therefore needs no import of the metric module.
Both declaration IDs enter the key. `E` cannot be used as a value.
Its `sharp` projection selects the existing checked inverse operation for
the two fiber families named at the definition. The compiler can bind
that operation without requiring a caller-written wrapper. Generated
bindings must preserve all source declarations and pass the independent
Core audit. They carry no edit authority.

The call uses the static arguments of `finite_call` in wire epoch 10.
The definition's name has no role in checking the body or instantiating
a key. A library may export the same composition under any visible name.
The wire has no gradient operation. The proof obligations for the
metric-free differential and the inverse metric remain separate.

<a id="compiled-reverse-core-amendment"></a>

#### Amendment: compiled reverse Core (2026-11-06)

This amendment admits compiled reverse Core for the finite profile of this
section, through the §8 procedure. It changes no public name, operation, wire
form or protocol version. It changes how the executable kernel realizes
`pullback`, `differential` and `backward`. It admits the contract; the
[compiled reverse Core acceptance map](../reverse-core-acceptance.md) records
what is implemented, tested and proved.

- **Contract.**
  - <a id="compiled-reverse-core-forward"></a>After acceptance, the executable kernel may replace a reverse pass by Core
    that it generates from the checked Core. Forward Core computes the primal
    value and the residual points as ordinary Core values. A generated
    backward function computes the pullback from the residuals and the seed.
  - <a id="compiled-reverse-core-denotation"></a>The generated Core must denote the operation that it replaces: the
    covector `η ∘ Df(x)` over `x` for a seed over `f(x)`, and ⊥ for any other
    seed.
  - <a id="compiled-reverse-core-rules"></a>The derivative rule of each primitive is part of its registry entry. A
    declared polynomial map is pulled back by its Jacobian table, which the
    executable kernel computes from the map with exact rational coefficients.
  - A map whose structure the compilation does not open is one step. The
    runtime routine of this section pulls the seed back along it, so that
    routine stays part of the profile.
  - <a id="compiled-reverse-core-policies"></a>The saved policy passes every
    point to the backward function: the residuals and the primal value. The
    recomputed policy passes the input point, and the backward function
    evaluates again the points that it reads; a step that the compilation
    does not open runs the runtime routine in the same policy. Both must give
    the same covector.
  - Residuals are immutable pure Core values. They meet the retention
    contract of
    [storage ownership §7.10](../storage-ownership.md#residual-retention)
    as Retain or Recompute, without storage.
- **Admission argument.** The denotation of the pullback (A) does not depend
  on the algorithm that computes it. Compiled Core and the runtime routine are
  two realizations of it, not two denotations (B). Arithmetic stays exact, and
  no derivative is sampled or approximated (C). Basepoints, objects and
  variance stay explicit (D).
- <a id="compiled-reverse-core-checking"></a>**Checking.**
  - The generated module passes the Core audit that source-derived Core
    passes.
  - The compiled module carries the certificate that it is what the
    generator returns for the source module. The certificate holds by
    construction, so it cannot detect an error of the generator; the oracle's
    theorems about the generator's templates and compiled sites rule such
    errors out.
  - No source and no wire request can name or supply the generated
    declarations, functions or residuals.
  - A failed Core audit is an internal error. The compilation rejects no
    accepted program: a reverse pass that it cannot compile stays a call of
    the runtime routine.
- **Evidence obligations.**
  - The oracle proves, without mathlib, what the generated forward and
    backward Core compute, that the two policies agree, and their meaning
    relative to the oracle chain rule.
  - The mathlib bridge proves that the generated backward Core is the
    adjoint of the Fréchet derivative, independently of the kernel chain rule.
  - The rewrite of one call is a local theorem with explicit premises.
    Agreement of whole compiled modules with their source is tested, not
    proved.
- **Negative tests.** Forged reverse Core, a residual from another point, a
  step over another object and a tampered tape must be rejected statically. A
  seed over another point must give ⊥. The
  [rejections](../reverse-core-acceptance.md#rejections) of the acceptance map
  record the test or theorem of each case.
- **Compatibility and public-name audit.** The amendment adds no public name,
  wire field or protocol version, and existing programs must keep their
  values. The compiled names `__vastitas_rd…` and `__vastitas_rf…` lie under
  the reserved prefix `__vastitas_`, so no source name can collide with them.
  The step bindings `smoothApply` and `cotangentJacobian` have no wire family.
- **Boundary.** Outside this amendment:
  - differentiation of branches, loops or recursion; a branch may still
    choose a map, which is then one opaque step;
  - compiled Core for opaque steps, for tapes that cross a function boundary,
    and for `composite`;
  - floating-point realizations and performance;
  - optimizer preservation of the (primal, selected pullback) contract of §6;
  - custom rules, forward mode, the Hessian-vector product, complex AD and
    checkpointing beyond save-all and recompute-all, as listed above.

### 11. Ordered frames of smooth affine objects (amendment, 2026-11-13)

This amendment admits the module `std::geometry::frame` under the
`std::geometry` family of §4, through the §8 procedure. It serves the finite
profile of historical Stage 4. It admits these contracts; it does not claim
that they are implemented or proved. The History section at the end of this
chapter links the tracker and the issues that this section refers to.

#### Terms

- A *frame* of a smooth affine object `X` of dimension `n` (§10) is an ordered
  basis of every tangent fiber `TₚX`. It is given by `n` column vectors in the
  coordinate frame of `X`, whose entries are polynomials with exact rational
  coefficients in the coordinates of `X`. `P(p)` is the matrix whose column `j`
  is the vector `j` at the point `p`.
- A frame is *constant* when every entry of `P` is a constant, and
  *polynomial* otherwise. The *coordinate frame* is `P = I`.
- A *frame array* is the list of coordinates of a vector or covector at a
  point in a frame, together with that point.
- A *map array* is the matrix of a linear map between two tangent fibers in a
  source frame and a target frame, together with both points.

#### Contract and jurisdiction

- **Frames.**
  - Each declaration introduces one frame. Two declarations with the same
    columns introduce different frames.
  - A frame must be invertible at every point. For a constant frame the
    executable kernel computes `P⁻¹` and checks it again. A polynomial frame
    names its inverse `Q`, and the executable kernel checks `P·Q = Q·P = I` as
    identities of polynomials. A frame that is invertible on part of `ℝⁿ` only
    is outside this amendment.
  - A frame is a global trivialization of the tangent bundle of `ℝⁿ`. Locally
    free module sheaves, of which this is the trivial case, are outside this
    amendment.
- **Arrays.**
  - The frame array of a vector `v` at `p` in the frame `b` is `P(p)⁻¹v`. The
    frame array of a covector `α` at `p` is `P(p)ᵀα`, its coordinates in the
    dual coframe. Decoding is the inverse map.
  - The map array of a smooth map `F: X → Y` at `p` in the frames `b` of `X`
    and `c` of `Y` is `P_c(F(p))⁻¹ · DF(p) · P_b(p)`, where `DF(p)` is the
    Jacobian of §10. This operation is a differentiation, so its contract
    belongs to `std::differential` (§10). The module supplies the frames it
    uses.
  - The transition from `b` to `b′`, two frames of one object, at `p` is
    `P_b′(p)⁻¹ · P_b(p)`.
  - Contraction in frames: `apply` (`M·a`), `coapply` (`Mᵀ·a`), `compose`
    (`M′·M`) and the pairing of a coframe array with a frame array in the same
    frame.
- **Identities.** Frames, objects and variance are static: a mismatch is a
  static error. Points are run-time values: arrays over different points give
  the failure value ⊥ of §10.
- **Metrics.** No frame operation reads a metric. The Gram matrix of a metric
  `g` in the frame `b` is the map array of `flat` with `g` between `b` and its
  dual coframe, `P(p)ᵀ·G·P(p)`.
- **Split between Core, `std` and backends.**
  - Core supplies a declaration-valued frame index, as it supplies domain and
    marker indices. Core gains no rule keyed by a type name.
  - `std` declares the families `Frame`, `Coords`, `CoCoords` and `FrameMap`.
  - The application declares the frame primitives with their frames, as it
    declares `flat` and `sharp` with their metric. Each primitive embeds its
    frame data, and the executable kernel checks every embedded copy against
    the declaration.
  - The executable kernel computes every matrix exactly. There is no
    selectable backend.

#### Laws

- Decoding a frame array gives back the vector or covector it encodes, and
  encoding a decoded array gives back the array.
- The transition from `b` to `b` is the identity, and the transition from `b`
  to `b″` is the transition from `b′` to `b″` after the transition from `b` to
  `b′`.
- Change of frames: the map array in `(b′, c′)` is the transition from `c` to
  `c′` at `F(p)`, after the map array in `(b, c)`, after the transition from
  `b′` to `b` at `p`.
- The pairing of a covector with a vector does not depend on the frame in
  which both are encoded.
- Chain rule in frames: the map array of `G ∘ F` in `(b, d)` is the map array
  of `G` at `F(p)` in `(c, d)` after the map array of `F` at `p` in `(b, c)`.
- Gram transport: `G_b′ = Tᵀ·G_b·T`, where `T` is the transition from `b′` to
  `b`.

#### Admission argument

- **A, intrinsic denotation.** A frame array is the coordinate vector of a
  vector in a basis, and a map array is the matrix of `DF(p)` in two bases. Both
  are unique given the bases and do not depend on the algorithm that computes
  them.
- **B, foundational target.** Coordinates in a basis, the matrix of a linear
  map and the change of basis are the basic constructions of linear algebra,
  not approximations of another object.
- **C, no hidden numerical choice.** Arithmetic is exact over the rationals.
  The profile selects no frame, orthogonalizes nothing and uses no tolerance.
  Invertibility is checked exactly, never sampled.
- **D, contract.** Frames, objects and variance are explicit and static;
  basepoints are checked at run time. The validity of a polynomial frame holds
  at every point because its inverse is checked as a polynomial identity. The
  planned acceptance map must keep three kinds of claim apart:
  - structural facts about the runtime and the checks, whose proofs belong in
    the oracle;
  - the meaning in Mathlib (bases, `LinearMap.toMatrix`, `BilinForm.toMatrix`),
    whose proofs belong in the mathlib bridge;
  - tests, which are evidence but not proofs.

#### Execution and evidence profile

- **Executable profile.** Frames of smooth affine objects of dimension at most
  16; constant frames within the entry and matrix bounds of metrics;
  polynomial frames whose products stay within the work budget of the exact
  algebra; rational points. The map array is computed from the reverse pass of
  §10, one run per row.
- **Scalars.** Exact rationals stay inside the runtime and surface as
  `Pair<Int>` observations.
- **Wire.** The profile's forms are optional records of the wire protocol.
  A request of another version is an error (`E_PROTOCOL`). The inverse of a
  constant frame never comes from the wire.
- **Independent reference.** The executable kernel must match a fixture
  generated from a reference model of frames, arrays, transitions, map arrays
  and Gram matrices in the real plane, with constant and polynomial frames.
- **Trust.** Native tests are evidence, not proofs. Native refinement of the
  runtime is not claimed.

#### Outside this admission

- Realizing exact frame arrays in floating-point storage, and the buffers of
  the numerical profile.
- Frame primitives that the standard library exports generically over frames.
- Frames that are invertible on an open part of `ℝⁿ` only, and frames of
  locally free sheaves.
- Pushforward of vectors along a map and forward mode (§6).
- Moore–Penrose inverses, kernels, images and orthogonal projections.
- Exterior powers and the Hodge star.
- Optimized choices of representation and their validated lowering.
- Physical readings of frames and arrays.

#### Negative tests

The Stage 4 profile must reject each of the following with its own diagnostic.
The Stage 4 acceptance map records the test that runs each case; a case
without a test there remains proposed.

- **Frames:** a singular frame; a wrong number or length of columns; a frame of
  an object that is not a smooth affine object; an inverse declared for a
  constant frame; a wrong inverse; a polynomial frame without an inverse
  (`E_FRAME`).
- **Identities:** an array in another frame of the same object; a frame of
  another object of the same dimension; a frame array where a fiber is
  required; a coframe array where a frame array is required; a transition
  between frames of different objects (`E_ENDPOINT`).
- **Inputs and transport:** a wire payload that carries the inverse of a
  constant frame or a transition, and tampered Core.

The profile must also show failure semantics: arrays over different points
give ⊥.

#### Compatibility and public-name audit

- **Names.** The families are `Frame<X>`, `Coords<b>`, `CoCoords<b>` and
  `FrameMap<b, c>`. The declaration form is `columns(…)`, with `coordinates`
  for the coordinate frame and `inverse = columns(…)` for a polynomial frame.
  The diagnostic code is `E_FRAME`.
- **Other meanings of frame and basis.** A frame here is a linear frame, not
  a frame of open sets in topology. It is nominally distinct from the
  numerical `Basis` of resource programs; neither converts to the other.
- **`std::linalg`.** The family of §4 stays Planned and keeps finite linear
  maps, tensor ports and contractions in general. This module is the case of
  tangent fibers of smooth affine objects.
- **Packages.** The module belongs to the geometry package. The geometry
  package still does not depend on `std::differential`: the application
  declares the map array with its frames.
- **Versions and migration.** The profile adds no wire protocol version.
  Existing programs keep their meaning.

### 12. Exact spectral pairs and simple branches of polynomial matrix fields (amendment, 2026-11-15)

This amendment admits the module `std::linalg::spectral` under the
`std::linalg` family of §4, through the §8 procedure. It serves the finite
profile of historical Stage 5. It admits these contracts; it does not claim
that they are implemented or proved. The History section at the end of this
chapter links the tracker and the issues that this section refers to.

#### Terms

- A *free module* `V` on a smooth affine object `X` (§10) is `Aⁿ`, where `A`
  is the ring of polynomials with exact rational coefficients in the
  coordinates of `X`, with a named ordered basis.
- An *endomorphism field* `H` of `V` is an `n × n` matrix of elements of `A`.
  `H(p)` is its value at the point `p`. `H` is *symmetric* when `H = Hᵀ` is
  declared and checked.
- The *spectral pair* of `H` (§3) has the characteristic polynomial
  `χ_H(t) = det(tI − H)` in `A[t]`, with a named fiber coordinate `t`, the
  characteristic algebra `A_H = A[t]/(χ_H)`, the characteristic scheme
  `Σ_H = Spec A_H`, and the module `M_H`, which is `V` with `t` acting as `H`.
- An *invariant* of `H` is a trace power `tr(Hᵏ)` or a coefficient of `χ_H`:
  an element of `A`, and so a smooth map from `X` to the line.
- A *finite chart* of `Σ_H` is given by a nonzero `g` in `A`, a witness `W` in
  `A[t]` of degree in `t` below `n`, and an exponent `e`, with
  `W·χ_H′ ≡ gᵉ` modulo `χ_H`. On the principal open `D(g)` of `X` every
  eigenvalue of `H(p)` is simple. A *branch point* is a pair `(p, t)` with
  `g(p) ≠ 0` and `χ_H(p, t) = 0`; its *eigenprojector* is
  `adj(tI − H(p))/χ_H′(p, t)`.

#### Contract and jurisdiction

- **Spectral pair.**
  - The executable kernel computes `χ_H` and `adj(tI − H)` and checks them by
    an independent route, with every identity modulo `χ_H` checked against a
    quotient that the kernel computes.
  - `Σ_H` is the characteristic scheme. It is never replaced by the reduced
    spectrum or by the locus of the annihilator of `M_H`.
  - No eigenvalue is computed, ordered or chosen, and no eigenvector is chosen
    at a repeated eigenvalue.
- **Module action.** The profile observes `f(H(p))` for `f` in `A[t]`. Equal
  characteristic polynomials do not identify the modules: a scalar matrix and
  a Jordan block with the same `χ_H` stay different.
- **Invariants.** An invariant is a smooth map of §10, and its differential is
  the differential of §10. It needs no reverse rule of its own.
- **Branches.**
  - A branch is certified by a finite chart, as the standard-étale profile
    certifies a chart; covers by several charts are outside this amendment.
  - A branch observation takes the eigenvalue as an input and gives the
    failure value ⊥ of §10 off the chart.
  - The branch differential is a primitive that the application declares
    with the smooth and cotangent families and the line of the geometry
    package (§10) and a branch. It needs no `std::differential`, and its contract
    belongs to this amendment:
    [Branch observations](../language/spectral-observations.md#branch-observations)
    states it.
- **Symmetry.** `symmetric` is explicit. It selects the pairing
  `⟨K, X⟩ = Re tr(KX)` on symmetric matrices, which the orthogonality of the
  eigenprojector and the Daleckii–Krein statements of §9 use. The profile
  inserts no conjugation, metric or adjoint. Hermitian fields over `QQ(i)`
  are outside this amendment.
- **Split between Core, `std` and backends.**
  - Core supplies declarations of free modules, endomorphism fields, spectral
    pairs and finite charts. Each primitive embeds the data it reads, and the
    executable kernel checks every embedded copy against the declaration.
    Core gains no rule keyed by a type name.
  - `std` declares the families `FreeModule`, `Endomorphism`, `Spectrum` and
    `Branch`.
  - The executable kernel computes every value exactly. There is no
    selectable backend. Numerical eigensolvers stay optional observations of
    §3 with their provenance, outside this amendment.
- **`std::linalg`.** This amendment opens the `std::linalg` package with the
  module `spectral` only. Finite linear maps, tensor ports and contractions in
  general stay Planned (§4). `FreeModule` and `Endomorphism` are to be
  reconciled with the module theory of the algebra family and the bundles of
  §11.
- **Versions and migration.** The profile adds no wire protocol version.
  Existing programs keep their meaning.

#### Laws

- `(tI − H)·adj(tI − H) = adj(tI − H)·(tI − H) = χ_H·I`, and the trace of
  the adjugate is `χ_H′`.
- Cayley–Hamilton: `χ_H(H) = 0`, so `M_H` is a module over `A_H`.
- Jacobi's formula: `∂ᵢχ_H = −tr(adj(tI − H)·∂ᵢH)` for each coordinate.
- Newton's identities relate the trace powers and the coefficients of `χ_H`.
- At a branch point, `χ_H′(p, t) ≠ 0`, and the eigenprojector `P` is an
  idempotent of trace one with `H(p)·P = P·H(p) = t·P`. For a symmetric
  field `P` is symmetric.
- The branch differential is
  `dλ = −Σᵢ (∂ᵢχ_H/∂ₜχ_H) dxᵢ = Σᵢ tr(P·∂ᵢH) dxᵢ` (Hellmann–Feynman).
- Daleckii–Krein (§9): for a symmetric field seen in the Hermitian matrices,
  the derivative of `tr f(H)` is `tr(f′(H)·dH)`. For `f(t) = tᵏ` this is the
  differential of the trace-power invariant.

#### Admission argument

- **A, intrinsic denotation.** `χ_H`, the adjugate, the trace powers, the
  module action and the finite chart are determined by `H` and the declared
  `g` and `W`. They do not depend on the algorithm that computes them.
- **B, foundational target.** The characteristic polynomial, Cayley–Hamilton
  and the simple-root locus are basic constructions of linear algebra and
  algebraic geometry, not approximations of another object.
- **C, no hidden numerical choice.** Arithmetic is exact over the rationals.
  The profile chooses no eigenvalue, orders nothing and uses no tolerance. The
  gap is certified by a polynomial identity, never sampled.
- **D, contract.** Modules, fields, spectra and charts are explicit and
  static; branch points are checked at run time. The planned acceptance map
  must keep three kinds of claim apart:
  - structural facts about the runtime and the checks, whose proofs belong in
    the oracle;
  - the meaning in Mathlib (`Matrix.charpoly`, `Matrix.trace`, the
    continuous functional calculus), whose proofs belong in the mathlib
    bridge;
  - tests, which are evidence but not proofs.

#### Execution and evidence profile

- The profile is finite: at most four basis vectors, trace powers up to the
  eighth, and the term and work limits of the exact algebra of §10.
- Values are exact rationals at run time. Floating-point realizations are
  outside this amendment.
- The acceptance map of historical Stage 5 records the evidence of each
  condition.

#### Outside this admission

- Covers by several charts, image opens and cluster splits by Bézout
  identities; charts with a localizer outside `A`.
- `Σ_H` as a presented affine object, and the branch as a smooth function on
  an open.
- Derivatives of eigenprojectors and eigenvectors; higher derivatives.
- Similarity and base change of spectral pairs, and evidence that `M_H` is
  locally free of rank one.
- Hermitian fields over `QQ(i)`, numerical eigensolvers, singular value
  decompositions and spectral measures of operators on Hilbert spaces.

#### Negative tests

- **Modules:** a scalar matrix and a Jordan block with the same `χ_H` must not
  be identified by any observation that claims to observe the module.
- **Charts:** a chart without a witness; the localizer `g = 1` where two
  eigenvalues meet; a perturbed witness; a chart of a Jordan block; a
  localizer that contains `t` (`E_SPECTRAL`).
- **Fields:** a nonsymmetric field declared symmetric; a field of another
  object; a rank above the limit.
- **Inputs and transport:** a wire payload that carries a characteristic
  polynomial, an adjugate or a quotient, and tampered Core.

#### Compatibility and public-name audit

- **Names.** The families are `FreeModule<X>`, `Endomorphism<X>`,
  `Spectrum<X>` and `Branch<X>`. The declaration forms are `basis(…)`,
  `rows(…) of V`, `eigen(H, t)` and `simple(S, localize = …, witness = …,
  exponent = …)`. The invariants are `trace_power` and `char_coefficient`,
  and the observations `annihilates`, `action_entry`, `on_branch`,
  `branch_differential` and `branch_projector`. The diagnostic code is
  `E_SPECTRAL`. The names are provisional until the module is delivered.
- **Other meanings.** A spectrum here is the characteristic scheme of a
  finite endomorphism, not a spectral measure. A free module here is
  nominally distinct from the numerical `Space` and `Basis` of resource
  programs and
  from source modules declared with `mod`; none converts to another.
- **Packages.** The module belongs to a `std::linalg` package of its own,
  which depends on the geometry package. The geometry package does not depend
  on it, and the application declares the branch differential with the
  families and the line of the geometry package.

### 13. Dephased transition averages of simple-branch spectra (amendment, 2026-11-16)

This amendment extends the module `std::linalg::spectral` of §12 through the
§8 procedure. It serves the finite profile of historical Stage 6. It admits
the contract below; it does not claim that it is implemented or proved. The
History section at the end of this chapter links the tracker.

#### Terms

- Let `H` be a symmetric endomorphism field of a free module `V` with the
  basis vectors `i` and `j`, and let `(g, W, e)` be a finite chart of §12, so
  that every eigenvalue of `H(p)` is simple on `D(g)` and `1/χ_H′ = W/gᵉ`
  holds in `A_H` localized at `g`.
- The *dephased transition average* from `i` to `j` is the element
  `Σ_k P_k[j, i]²` of `A` localized at `g`, where `P_k` runs over the
  eigenprojectors of `H`. In `A_H` it is the trace form
  `T/g^{2e}` with `T = Tr_{A_H/A}(adj(tI − H)[j, i]·adj(tI − H)[i, j]·W²)`.
- A *closed form* of the average is a pair `(N, D)` of elements of `A` with
  `N·g^{2e} = D·T` and `D` a unit on `D(g)`.

#### Contract and jurisdiction

- **Declaration.** A program states the closed form `N/D`. The executable
  kernel computes `T` from trace powers of §12 and checks the two identities
  against a quotient that it computes; nothing is divided, and no eigenvalue
  is computed.
- **Observation.** At a rational point `p` of the chart, `g(p) ≠ 0`, the
  observation gives `N(p)/D(p)` as an exact rational; `D(p) ≠ 0` follows,
  because `D` is a unit on `D(g)`. Off the chart it gives the failure value
  ⊥ of §10, whatever the closed form: a closed form whose denominator lost
  the factor `g` by cancellation, such as `1/2` for `[[0, x], [x, 0]]` on
  `D(x)`, gives no value at `x = 0`, where the certificate does not apply.
- **Meaning.** The average is a function of `H` and the two basis vectors
  only. That it is the long-time average of a transition probability under
  the unitary group of `H` is a physical reading of `nature::model`
  (ADR 0002 §4), not part of this contract.
- **Split between Core, `std` and backends.** As in §12: Core supplies the
  declaration with its embedded data, `std` declares the family
  `TransitionAverage`, and the executable kernel computes every value
  exactly.
- **Versions and migration.** The profile adds no wire protocol version.
  Existing programs keep their meaning.

#### Laws

- For a real symmetric `H(p)` with simple spectrum, the average at `p` is
  `Σ_k P_k(p)[j, i]²` (proved by the mathlib bridge for accepted averages).
- The average is between 0 and 1, and `Σ_j` of it over the basis is 1. These
  are contract laws, which follow from the orthonormality of the
  eigenvectors; no theorem and no test establishes them.
- For the two-level field `(Δ/2)σ_z + (Ω/2)σ_x`, the average from the first
  to the second basis vector is `Ω²/(2(Δ² + Ω²))` on `D(Δ² + Ω²)`.

#### Admission argument

- **A, intrinsic denotation.** The average is determined by `H`, the two
  basis vectors and the chart; the closed form is checked, not chosen.
- **B, foundational target.** Sums over eigenprojectors are basic spectral
  theory of finite symmetric matrices.
- **C, no hidden numerical choice.** Arithmetic is exact over the rationals,
  and the identities are polynomial.
- **D, contract.** The acceptance map keeps apart the structural facts
  (oracle), the Mathlib meaning `Σ_k (P_k)²` (bridge) and tests.

#### Execution and evidence profile

- The profile is the finite profile of §12; the trace form uses trace powers
  up to `2n`, within `spectralPower`.
- Values are exact rationals at run time.

#### Outside this admission

- Averages of nonsymmetric or Hermitian fields over `QQ(i)`; degenerate
  spectra; time-dependent transition probabilities and their transcendental
  functions; numerical evaluation.

#### Negative tests

- A closed form that differs from the trace form; a denominator that is not a
  unit on `D(g)`; a nonsymmetric field; a basis vector of another module; a
  chart of another spectrum (`E_SPECTRAL`).
- An observation off the chart of a closed form whose denominator does not
  vanish there gives ⊥.

#### Compatibility and public-name audit

- **Names.** The family is `TransitionAverage<X>`, the declaration form
  `transition_average(B, from = i, to = j) = ratio(N, D)`, in the style of
  `frac(…)` because the language has no `/`, and the observation
  `average_at`. The names are provisional until the module is delivered.
- **Other meanings.** The average is no expectation value of a measurement and
  no statistical mean of data; those belong to `nature::model` and
  `nature::errorbar`.

### 10. Mathematical counterpart manifest and independent reference status (2026-11-01 integration proposal)

For each admitted public mathematical symbol, record its defining owner, exact mathematical denotation and equivalence, domain/hypotheses, structural-completeness requirements (#279), executable presentation and evidence status. Assign a mathematical counterpart class: **Lean core/Std**, **pinned mathlib**, **independent VastitasMath**, or **none with reviewed ADR exception**. For `std::structure` algorithms add an explicit **accepted-Core operational body + mandatory claim/evidence-status** class, and require a mathematical counterpart whenever an invariant/extensional property is claimed (e.g. `List.mergeSort` for stable sorting). Representation dependence is **not** a blanket `none` exception. A blank or `none` entry is not a way to bypass admission. Preserve source/model revision and actual-Core binding for any accepted conformance theorem.

The machine-readable manifest schema/CI and minimal `VastitasMath` are implementation obligations under #285/#386, not completed features of this ADR. `VastitasBridge` alone may depend on pinned mathlib; an Oracle may not. Independent Python/reference programs remain useful **tests**, never an additional mathematical proof authority. Lean `native_decide` introduces native-evaluation axioms and cannot supply a proof under the current allowlist; use kernel-checked reduction/proof terms instead.

The pure `std::category` Monad foundation must name its base category and separately admit strength/commutativity/graded laws where meaningful; linear/affine ownership does not inherit cartesian strength automatically (#199/#206/#207/#350). The privileged `std::monoidal::tensor` retains one generic identity but must resolve model-owned implementations through authorized bindings and checked evidence, never foreign import-side method mutation (#201/#223/#387).

This subsection records architecture and audit obligations only, not a wholesale reclassification of historical reference PRs or a claim of implemented conformance.

## Consequences, validation and migration

- A *thick* foundational `std` can cover algebra, topology/geometry, analysis, infinite-dimensional quantum mechanics and the mathematical formulation of equations, while a potentially infinite space of approximation algorithms remains in the ecosystem.
- The compiler need not know every mathematical object by name. It **does** need stable generic authority, indexed IR and checked evidence interfaces for admitted library contracts.
- The public `std` is not committed to universal solvers, general decidable equality, exact floating-point algebra or automatically differentiable singular/infinite-dimensional operators.
- This ADR governs admission. Executable and proof acceptance for specific families remain tracked in [#160](https://github.com/MGYamada/Vastitas/issues/160).
- Implementation and executable acceptance, including exact algebra/representation, complex/symplectic geometry, functional/Hilbert/PDE reference examples, third-party AD rules, HVP, equivariant linalg, scalar profiles and optimizer regressions, are tracked in **[#160](https://github.com/MGYamada/Vastitas/issues/160)** and its child/existing issues.

**Principle:** *Standardize the mathematical world and the trusted contracts connecting it; choose algorithms for realizing that world explicitly.*

## History

§10 was adopted for the Stage 3 tracker
[#604](https://github.com/MGYamada/Vastitas/issues/604), through PR
[#609](https://github.com/MGYamada/Vastitas/pull/609). It records the decision of
[#360](https://github.com/MGYamada/Vastitas/issues/360). Its references are:

- **Ownership.** It supersedes the ownership lines for metric-free
  differentiation (§1) and `gradient` (§2) in
  [#264](https://github.com/MGYamada/Vastitas/issues/264). That issue also keeps
  position-dependent metrics, signature algebra (§3) and the rename of the
  `Metric` of resource programs.
- **Constructors and gluing.** Reconciling `CInfAffine` with `CInfScheme`, and
  the `CInfReal`-free constructor, remain in
  [#103](https://github.com/MGYamada/Vastitas/issues/103). Gluing and
  `IsSmoothManifold` evidence are tracked in
  [#606](https://github.com/MGYamada/Vastitas/issues/606).
- **Outside the admission:**
  - compiler-emitted reverse Core: [#361](https://github.com/MGYamada/Vastitas/issues/361),
    [#290](https://github.com/MGYamada/Vastitas/issues/290),
    [#164](https://github.com/MGYamada/Vastitas/issues/164);
  - the Hessian-vector product and C∞-ring modules:
    [#161](https://github.com/MGYamada/Vastitas/issues/161),
    [#381](https://github.com/MGYamada/Vastitas/issues/381);
  - custom rules: [#163](https://github.com/MGYamada/Vastitas/issues/163);
  - complex AD, closures and checkpointing:
    [#71](https://github.com/MGYamada/Vastitas/issues/71),
    [#570](https://github.com/MGYamada/Vastitas/issues/570),
    [#544](https://github.com/MGYamada/Vastitas/issues/544);
  - performance: [#222](https://github.com/MGYamada/Vastitas/issues/222).
- **Compiled reverse Core.** The amendment of 2026-11-06 was adopted for
  [#623](https://github.com/MGYamada/Vastitas/issues/623), after the primitive
  descriptors of [#622](https://github.com/MGYamada/Vastitas/issues/622). It
  admits, for this profile, the compiler-emitted reverse Core that §10
  excluded when it was adopted. [#361](https://github.com/MGYamada/Vastitas/issues/361)
  and [#290](https://github.com/MGYamada/Vastitas/issues/290) keep the general
  cases, and [#164](https://github.com/MGYamada/Vastitas/issues/164) the
  optimizer obligation.
- **Names and protocol.** `MetricSpace` belongs to
  [#382](https://github.com/MGYamada/Vastitas/issues/382), and the single-protocol policy
  to [#533](https://github.com/MGYamada/Vastitas/issues/533).

§11 was adopted for the Stage 4 tracker
[#759](https://github.com/MGYamada/Vastitas/issues/759). Its references are:

- **Basis adequacy.** The finite exact slice of
  [#518](https://github.com/MGYamada/Vastitas/issues/518); its lowering
  witnesses and LLVM validation stay there and with
  [#417](https://github.com/MGYamada/Vastitas/issues/417).
- **Linear algebra.** Change of basis for maps in
  [#66](https://github.com/MGYamada/Vastitas/issues/66) and
  [#91](https://github.com/MGYamada/Vastitas/issues/91), and contraction in
  [#69](https://github.com/MGYamada/Vastitas/issues/69). Modules, kernels and
  images belong to [#259](https://github.com/MGYamada/Vastitas/issues/259).
- **Bundles.** Locally free sheaves, Grassmannians and torsors belong to
  [#261](https://github.com/MGYamada/Vastitas/issues/261); opens and gluing
  to [#606](https://github.com/MGYamada/Vastitas/issues/606).
- **Metrics.** Gram transport serves
  [#264](https://github.com/MGYamada/Vastitas/issues/264), which keeps
  position-dependent metrics.
- **Outside the admission:** forward mode,
  [#161](https://github.com/MGYamada/Vastitas/issues/161); exterior powers and
  the Hodge star, [#246](https://github.com/MGYamada/Vastitas/issues/246) and
  [#375](https://github.com/MGYamada/Vastitas/issues/375); a monoidal model,
  [#201](https://github.com/MGYamada/Vastitas/issues/201) and
  [#387](https://github.com/MGYamada/Vastitas/issues/387); frames of open sets
  in topology, [#98](https://github.com/MGYamada/Vastitas/issues/98);
  performance, [#222](https://github.com/MGYamada/Vastitas/issues/222).

§12 was adopted for the Stage 5 tracker
[#806](https://github.com/MGYamada/Vastitas/issues/806). Its references are:

- **Spectral pair.** The finite algebraic contract of
  [#337](https://github.com/MGYamada/Vastitas/issues/337); its similarity,
  base change and cyclic evidence stay there, and band crossings with
  [#247](https://github.com/MGYamada/Vastitas/issues/247).
- **Charts.** The standard-étale profile of
  [#765](https://github.com/MGYamada/Vastitas/issues/765); its covers, image
  opens and cluster splits stay there. Opens belong to
  [#606](https://github.com/MGYamada/Vastitas/issues/606).
- **Spectral differentiation.** Steps 1 and 2 of
  [#471](https://github.com/MGYamada/Vastitas/issues/471) and the agreement of
  trace-power invariants with emitted reverse Core; the C∞ comparison
  ([#361](https://github.com/MGYamada/Vastitas/issues/361)), the general
  correspondence ([#290](https://github.com/MGYamada/Vastitas/issues/290))
  and pass preservation
  ([#164](https://github.com/MGYamada/Vastitas/issues/164)) stay open.
- **Linear algebra and modules.** `std::linalg` in general belongs to
  [#160](https://github.com/MGYamada/Vastitas/issues/160) and
  [#66](https://github.com/MGYamada/Vastitas/issues/66); modules to
  [#259](https://github.com/MGYamada/Vastitas/issues/259) and bundles to
  [#261](https://github.com/MGYamada/Vastitas/issues/261).
- **Outside the admission:** checked extraction adapters and numerical
  eigensolvers, [#324](https://github.com/MGYamada/Vastitas/issues/324);
  spectral measures, [#262](https://github.com/MGYamada/Vastitas/issues/262);
  performance, [#222](https://github.com/MGYamada/Vastitas/issues/222).

§13 was adopted for the Stage 6 tracker
[#841](https://github.com/MGYamada/Vastitas/issues/841). Its references are:

- **Spectral profile.** The spectral pair and finite charts of §12
  ([#806](https://github.com/MGYamada/Vastitas/issues/806),
  [#337](https://github.com/MGYamada/Vastitas/issues/337)).
- **Physical reading.** The model and data of `nature::model` and
  `nature::errorbar`, ADR 0002 §4 and §5
  ([#299](https://github.com/MGYamada/Vastitas/issues/299),
  [#374](https://github.com/MGYamada/Vastitas/issues/374)).
- **Outside the admission:** Hermitian fields over `QQ(i)`,
  [#816](https://github.com/MGYamada/Vastitas/issues/816); time evolution
  and transcendental functions,
  [#244](https://github.com/MGYamada/Vastitas/issues/244); numerical
  evaluation, [#318](https://github.com/MGYamada/Vastitas/issues/318).

The amendment of 2026-11-12 in §9, on the implementation correspondence in
the bridge, records a dependency that commit `449b02d` introduced on
2026-11-04 for the Stage 2 tracker
[#571](https://github.com/MGYamada/Vastitas/issues/571). The Stage 3 tracker
[#604](https://github.com/MGYamada/Vastitas/issues/604) used it for smooth
affine geometry, and
[#623](https://github.com/MGYamada/Vastitas/issues/623) for the compiled
reverse Core. The rewrite of the book
([#605](https://github.com/MGYamada/Vastitas/issues/605)) found that §9 asked
for an amendment and that none existed. The amendment was written at the
maintainer's request on 2026-11-12 and is delivered with that rewrite.
