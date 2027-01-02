# Appendix G: Glossary

This glossary defines the terms that the book uses with a specific meaning.
Each entry links to a chapter that explains the term.

## Abstract method

An abstract method is a typed `fn` contract ending in a semicolon. Its
parameter selectors or explicit domain extend the callable domain of its
family. The contract fixes the result type
that each concrete winning method must have. See
[Abstract methods](../stage1a.md#abstract-methods) and the
[guide](../guide/abstract-types.md#abstract-methods).

## Abstract type

A nominal selector declared with `abstract type`. A `subtype` declaration places
a concrete scalar type under it. An abstract type has no values and adds no
conversions.
See [Abstract types](../stage1a.md#abstract-types) and the
[guide](../guide/abstract-types.md).

## Accept

The compiler accepts a program when `vastitas check` reports no
[diagnostic](#diagnostic) for it. Acceptance says that the program
breaks no rule that the checker enforces; it is not
[native refinement](#native-refinement). See
[What acceptance means](../language/guarantees.md#what-acceptance-means).

## Active

An access to storage is active while its [storage loan](#storage-loan) is
[live](#live) and not suspended. A loan with a live [child](#child) is
suspended. See
[Regions, overlap and alias evidence](../storage-ownership.md#regions-overlap-and-alias-evidence).

## Alias

The word has four meanings:

1. A [dependency alias](#dependency-alias) is the name under which a manifest
   declares a dependency.
2. A `use` declaration with `as` binds a declaration under another name, an
   alias of the declaration. See
   [`use` declarations](../language/modules.md#use-declarations).
3. A second binding of one object, such as `Y` in `let Y = X;`, is an alias
   of the object. It denotes the same object. See
   [Object identity](../language/geometric-types.md#object-identity).
4. In storage, two views alias when they may share cells. See
   [Regions, overlap and alias evidence](../storage-ownership.md#regions-overlap-and-alias-evidence).

## Allocation

A buffer of [cells](#cell) that one storage [owner](#owner) owns. `allocate`
creates it, and `drop` frees it. See
[Storage types](../storage/resource-programs.md#storage-types).

## Applicable method

A method that **applies** at a [key](#dispatch-key): each type of the key
belongs to the matching selector of the method and has the capabilities that
the method requires. See [Selection](../stage1a.md#selection).

## Arena

An object of the storage runtime that holds buffers of a generated program.
The generated `main` creates an arena at its start, when an operation of the
checked entry needs one, and closes it at its end. See
[Components](../development/architecture.md#components) and
[All-body checking and generation](../internals/resource-checking.md#all-body-checking-and-generation).

## Arm

The word has two meanings:

1. One of the two lists of statements of a branch in a resource function. See
   [Scalar values and calls](../storage/resource-programs.md#scalar-values-and-calls).
2. A pattern of a `match` expression with the expression after its `=>`. See
   [`match` expressions](../language/expressions.md#match-expressions).

## Assembly

The ordered edit trace of the root package. Each `assemble` block in its
root module contributes the [events](#event) for a single function family:
borrow grants, apply contributions, return loans and seal the family. See
[Assemblies](../language/edit-authority.md#assemblies) and the
[guide](../guide/edit-authority.md#the-assembly).

## Assumption registry

The list of trusted components that claims rest on, in
`docs/spec/assumptions.toml`. A claim with status Assumed cites an entry, and a
Proved or Tested claim may name entries in `assumes`. See
[Assumptions](../spec/assumptions.md).

## Backward Core

The generated function of a [reverse site](#reverse-site) in
[compiled reverse Core](#compiled-reverse-core). It takes the map values of
the site's [opaque steps](#opaque-step), the points and the
[seed](#seed), and it pulls the seed back along the maps of the site, last map
first. It pulls a declared map back by its [Jacobian table](#jacobian-table)
and an opaque step by the [runtime reverse pass](#runtime-reverse-pass).
Compare [forward Core](#forward-core). See
[Compiled reverse Core](../verification.md#compiled-reverse-core).

## Bare name

A name without `::`. It resolves among the bindings in scope, the declarations
and imports of the current module, and the built-in functions. See
[Resolution](../language/names-and-paths.md#resolution).

## Base chain

The [presented affine object](#presented-affine-object) itself, its **base**,
the base of that base, and so on. The base of an object is the object that
its declaration names after `over`. A morphism over a base names an object
on the base chains of its source and of its target. See
[Presented affine objects](../affine-geometry.md#presented-affine-objects)
and the [guide](../guide/affine-geometry.md#objects-over-a-base).

## Base dimension

A generator of the [physical dimensions](#physical-dimension) of a program,
declared with `indexed base_dimension`, such as `L` of `nature::dimension`.
A program has at most 16 base dimensions. See
[Base dimensions and quantity kinds](../language/physical-dimensions.md#base-dimensions-and-quantity-kinds)
and the [guide](../guide/frames-and-dimensions.md#a-chart-with-a-length-and-a-time).

## Base isomorphism

The two maps `via(…) inverse(…)` in the declaration of a
[fiber product](#fiber-product) whose factors lie over two separately
declared bases. The compiler checks that the maps are inverse to each other.
See [Fiber products](../affine-geometry.md#fiber-products).

## Base object

The object `Base(K)` over the coefficient marker `K`. The zero point
`origin(X)` has test object `Base(K)`. A base object is distinct from its
marker and from a [basis](#basis). See
[Settings and markers](../language/geometric-types.md#settings-and-markers)
and the [guide](../guide/indexed-geometry.md#objects-points-and-morphisms).

## Baseline

A competent C implementation of the same computation, against which a
comparison measures a Vastitas program. See
[Performance evidence and acceptance](../storage-ownership.md#performance-evidence-and-acceptance).

## Basis

A basis of a linear space, introduced by a `basis` declaration in a resource
function. A basis is tied to one space. A map reads storage as coordinates in
named bases. See
[Spaces and bases](../linalg/maps-and-gemm.md#spaces-and-bases) and the
[guide](../guide/numerical.md#spaces-bases-and-maps).

## Binding

The word has two meanings:

1. A binding is a name that a `let` or `unpack` statement or a parameter list
   introduces. In a [resource function](#resource-function), owners, loans
   and the results of calls are bindings too. A binding keeps its
   value, except for a [mutable variable](#mutable-variable), and no binding
   reuses a name that is visible where it is introduced. See
   [Scopes of bindings](../language/statements.md#scopes-of-bindings) and
   [Resource statements](../storage/resource-programs.md#resource-statements).
2. The binding of a [primitive](#primitive) is the form after `=` in its
   declaration, which fixes its operands and its result. See
   [primitive binding](#primitive-binding).

## Bound index

An argument of a field of an `indexed package` declaration: `witness`,
`global(G)`, `domain(C)`, `marker(K)` or an integer literal. `witness` stands
for the object that the existential package hides. See
[Existential packages](../indexed-source.md#existential-packages).

## Boundary

The ports of a [network](#network) or of a contraction tree that no edge
contracts. They are the axes of the result. See
[Two-map networks](../linalg/networks-and-packing.md#two-map-networks) and
[Contraction trees](../linalg/networks-and-packing.md#contraction-trees).

## Branch

A finite chart D(g) of a [spectral pair](#spectral-pair) on which every
eigenvalue of the field is simple, declared with `indexed branch` and
`simple(…)` at a family with the `branch` representation. The kernel checks
its [gap witness](#gap-witness). A branch names no eigenvalue, and it is a
declaration, not a value or a smooth map. See
[Branches](../language/spectral-observations.md#branches) and the
[guide](../guide/spectral-observations.md#simple-eigenvalues-on-a-chart).

## Branch point

A pair (p, t) of a rational point p and a rational number t, with g(p) ≠ 0
for the localization g of a [branch](#branch) and χ(p, t) = 0 for the
characteristic polynomial χ of its spectrum. At any other pair the branch
observations read `false`, the [failure value](#failure-value) or `(0, 0)`. See
[Branches](../language/spectral-observations.md#branches) and
[Branch observations](../language/spectral-observations.md#branch-observations).

## Build identity

What a kernel executable was built from: a digest of its Lean sources and of
the file of limits, and the version of Lean. Every response of the kernel
carries it, and the compiler accepts a response only from a kernel with the
build identity of its own build. See
[The kernel and its build identity](../guide/cli.md#the-kernel-and-its-build-identity)
for the rules and
[The build identity](../internals/driver.md#the-build-identity) for the
digest.

## Built-in function

A function that the language defines: `int`, `pair`, `pair_first`,
`pair_second` and the geometric operations such as `origin`. Its name is
reserved, and it is not a function value. See
[Built-in functions](../language/expressions.md#built-in-functions).

## Cache

A record, at compile time, that the cells of one [tensor](#tensor) hold the
packing of the cells of another. `cache` declares one. It is valid until a
statement writes either allocation, until one of them is dropped, and until
the end of a branch. See [Caches](../linalg/networks-and-packing.md#caches).

## Calibration

A declaration of `nature::errorbar` that gives [measured values](#measured-value)
to some coordinates of a smooth affine object, with the method of evaluation
of the uncertainties, a reference and a revision. Its [fingerprint](#fingerprint)
identifies its content. See [Calibrations](../language/physical-models.md#calibrations) and the
[guide](../guide/physical-models.md#a-calibration).

## Callable domain

The keys at which callers may call a generic: the keys of its domain together
with the keys of its abstract methods. Every key of the callable domain needs a
winner. See [Abstract methods](../stage1a.md#abstract-methods).

## Capability

The word has two meanings:

1. In dispatch, a capability is a static fact about argument types that a
   method may require with `requires`. `HasEq` holds for every scalar type, and
   `HasOrder` holds for `Nat` and `Int`.
   See [Method declarations](../stage1a.md#method-declarations) and the
   [guide](../guide/dispatch.md#selectors-and-capabilities).
2. In an `indexed implementation` declaration, a capability is a tag in the
   `capabilities(...)` list, from the closed set `origin` and `dim`. The
   checker audits each primitive against the declared capabilities. See
   [Implementations](../indexed-source.md#implementations).

## Cartesian square

An `indexed cartesian` declaration: the checked statement that the common
source of two declared morphisms is a given [fiber product](#fiber-product).
It names the inverse of the morphism into the fiber product. See
[Cartesian squares](../affine-geometry.md#cartesian-squares) and the
[guide](../guide/affine-geometry.md#the-fiber-over-a-point).

## Case

One alternative of an `indexed package` declaration, `case(D, K) { … }`. It
declares the type `P<D, K>` of the [existential packages](#existential-package)
whose [witness type](#witness-type) is `Object<D, K>`, and it lists their
[fields](#field). See
[Existential packages](../indexed-source.md#existential-packages).

## Cell

One element of an [allocation](#allocation): a binary64 number for `F64<RR>`, or
two for `F64<CC>`. See
[Storage types](../storage/resource-programs.md#storage-types).

## Chart

One of the two objects from which a [glued object](#glued-object) is
built: a presented affine object or a smooth affine object, with an open
subset that the gluing identifies with an open subset of the other chart.
Other chapters use the word informally for an open subset on which a
construction is defined, such as the chart of a [branch](#branch). See
[Glued objects](../language/gluing.md#glued-objects) and the
[guide](../guide/gluing.md#two-charts).

## Chart transition

The isomorphism between the opens of the two [charts](#chart) of a
[glued object](#glued-object) that `by(…)` gives, with its inverse in
`inverse(…)`. It is distinct from the [transition](#transition) of frames.
See [Glued objects](../language/gluing.md#glued-objects) and the
[guide](../guide/gluing.md#gluing-along-a-transition).

## Checker

The part of the compiler that decides whether a program breaks a rule of the
Reference: the [kernel](#kernel). The [frontend](#frontend) reports the errors
of source text, files and manifests, and some errors of names, which the
kernel checks again. See
[What acceptance means](../language/guarantees.md#what-acceptance-means).

## Child

The word has two meanings:

1. A child module is a module that a `mod` declaration of its parent module
   declares. See [Module declarations](../language/modules.md#module-declarations).
2. A child loan is a [storage loan](#storage-loan) borrowed from another loan,
   its parent. See
   [Resource statements](../storage/resource-programs.md#resource-statements).

## CInfScheme

See [Scheme](#scheme).

## Claim

A record of what establishes one part of a [property](#property), or why
nothing does, with exactly one [claim status](#claim-status) and the evidence
that the status requires. See
[Properties and claims](../specifications.md#properties-and-claims).

## Claim status

One of Proved (oracle), Proved (bridge), Tested, Assumed, Not claimed and
Planned. The specification checks infer no status and upgrade none. See
[Claim statuses](../specifications.md#claim-statuses).

## Classification

An `indexed classification` declaration, such as `Scheme`. It lists its parent
classifications and its domain, the complete finite list of implementations
that it classifies. A child's domain lies inside each parent's domain. See
[Classifications](../indexed-source.md#classifications).

## Code

The name of the kind of error that a [diagnostic](#diagnostic) reports, such
as `E_TYPE`. The Reference specifies the code of each error that a rule
states, and not the text of its message. See [Codes](../language/diagnostics.md#codes) and
[Appendix B](diagnostics.md).

## Code generator

A function of the [kernel](#kernel) that writes the Lean source of a checked
program. It checks its input again before it returns source. See
[The checker route](../development/architecture.md#the-checker-route).

## Comparison

A declaration of `nature::errorbar` that names a [dataset](#dataset) and its
[calibration](#calibration), and records the [fingerprint](#fingerprint) of
the calibration and a [verdict](#verdict), which the kernel computes again.
See [Comparisons](../language/physical-models.md#comparisons) and the [guide](../guide/physical-models.md#the-comparison).

## Compiled reverse Core

The [Core](#core) that the kernel generates for the
[reverse sites](#reverse-site) of a checked module: the
[forward Core](#forward-core) at each site and one
[backward Core](#backward-core) function per site. The kernel checks the
generated module again with the Core audit, and it validates the module by
compiling the source module again. Code generation receives the compiled
module. See
[Compiled reverse Core](../verification.md#compiled-reverse-core).

## Component

In the plan of a contraction tree, a set of occurrences that the plan has
contracted, with the [tensor](#tensor) that holds their product. See
[Contraction trees](../linalg/networks-and-packing.md#contraction-trees).

## Contraction tree

The graph of a `contract_tree` statement together with its plan. Its nodes
are [occurrences](#occurrence) of [tensors](#tensor), its edges are
contractions, and the plan contracts it step by step. See
[Contraction trees](../linalg/networks-and-packing.md#contraction-trees).

## Contribution

A `contribution` declaration that names a generic and holds methods for it. An
assembly applies it with `apply`: a recipient's contribution through an edit
loan, and a contribution of the module that holds the generic's edit authority
without a loan. See
[Edit authority across packages](../guide/edit-authority.md#the-contribution) and
[Contributions](../language/edit-authority.md#contributions).

## Convention

A declaration of `nature::model` that records how a [model](#model) writes its
physical quantities. The one convention is `hbar_one`, which writes energies
as angular frequencies. See [Conventions](../language/physical-models.md#conventions).

## Coordinate frame

The [frame](#frame) of a smooth affine object whose frame vectors are the
unit vectors of its coordinates, declared with `coordinates`. The
components of a [tangent or cotangent fiber](#tangent-or-cotangent-fiber)
are its components in the coordinate frame. See
[Frame matrices](../language/frames.md#frame-matrices) and the
[guide](../guide/frames-and-dimensions.md#frames-of-the-plane).

## Coordinate ring

The ring of a [presented affine object](#presented-affine-object): the
polynomials in its **coordinates** with rational coefficients, modulo its
**relations**. See
[Presented affine objects](../affine-geometry.md#presented-affine-objects).

## Core

The typed intermediate representation of pure functions that the Lean kernel
builds while it checks a program. Code generation for pure functions starts
from the checked Core and checks it again. Storage operations are not part of
Core. See
[Verification boundaries](../verification.md#the-public-checker-route).

## Core syntax

The spelling of the built-in types and operations of the geometric core, such
as `Point<X, Base(QQ)>` and `origin(X)`. In a package with indexed
declarations, an [export](#export) gives the core syntax its meaning. See
[Core geometry syntax](../indexed-source.md#core-geometry-syntax).

## Cotangent family

A family with the `cotangent` representation, such as `Cotangent` of the
standard library. Its values are covectors at the rational points of a
[smooth affine object](#smooth-affine-object). See
[Fiber primitives](../language/smooth-declarations.md#fiber-primitives).

## Cotangent pullback

The pullback of a covector along a [smooth map](#smooth-map) at a point. For a
map `F` with Jacobian `J` at a point `x`, it sends a covector `η` at `F(x)` to
the covector `Jᵀη` at `x`. A covector at any other point gives the
[failure value](#failure-value). See
[Reverse-pass primitives](../language/smooth-declarations.md#reverse-pass-primitives) and the wire
[smooth forms](../protocol.md#smooth-forms).

## Cover

An `indexed cover` declaration: the checked statement that opens of an
object, with the polynomials $f_i$, cover it, certified by coefficients
$a_i$ with $\sum_i a_i f_i = 1$. See
[Covers](../language/gluing.md#covers) and the
[guide](../guide/gluing.md#a-cover-of-the-line).

## Coverage factor

The positive rational k of a [dataset](#dataset) that scales every uncertainty
when the kernel decides whether a point agrees with the prediction of the
model. See [Datasets](../language/physical-models.md#datasets) and [Comparisons](../language/physical-models.md#comparisons).

## Current module

The module in which a path occurs. The first segment of the path resolves in
it. See [Resolution](../language/names-and-paths.md#resolution).

## Dataset

A declaration of `nature::errorbar` that holds points of the object of a
[model](#model) under a [calibration](#calibration), each with a
[measured value](#measured-value) of the observable of the model, and a
[coverage factor](#coverage-factor). See [Datasets](../language/physical-models.md#datasets) and the
[guide](../guide/physical-models.md#measured-points).

## Delegation

A `delegation` declaration by the recipient of a `delegable` grant or
delegation. It names a recipient module and a region inside the parent loan's
region. In an assembly, `delegate` uses it to lend a nested edit loan, and the
parent loan stays suspended until the nested loan returns. See
[Grants and delegations](../language/edit-authority.md#grants-and-delegations).

## Delivery record

An archived chapter that maps the acceptance conditions of a delivery, such as
a [Stage](#stage), to their evidence at recorded revisions. It keeps the
wording of its delivery. See [Appendix E](history.md).

## Dependency alias

The name under which a manifest declares a dependency. As the first segment
of a path it names the root module of that package. See
[Manifests](../packages.md#manifests).

## Derivative rule

The field `reverse` of a [registry entry](#registry-entry). It says what a
call of the binding contributes when the kernel compiles a reverse pass into
[compiled reverse Core](#compiled-reverse-core). A declared smooth map is one
step pulled back by its [Jacobian table](#jacobian-table). `compose` chains
the maps of two operands. `linearize` builds a tape whose map and point a
reverse pass of the tape reads. A pullback, a differential or the reverse pass
of a tape is a reverse pass, and its call is a
[reverse site](#reverse-site). The other bindings have the rule `none`. See [Add an indexed primitive](../development/primitives.md).

## Derived basis

A basis that `derived(b, s)` declares for the basis `b` in the
[derived space](#derived-space) `s`: the dual basis in a dual space, and the
conjugate basis in a conjugate space. See
[Dual and conjugate spaces](../linalg/transforms-and-metrics.md#dual-and-conjugate-spaces).

## Derived space

The dual space or a conjugate space of a [space](#space), declared with
`dual` or `conjugate`. It is a different space from every other space. See
[Dual and conjugate spaces](../linalg/transforms-and-metrics.md#dual-and-conjugate-spaces).

## Descriptor object

An object of an implementation with the representation `affine_descriptor`,
such as an object of type `Scheme` or `CInfScheme`, which `Affine(QQ, n)` or
`Affine(CInfReal, n)` builds. It records only its dimension. See
[Implementations](../indexed-source.md#implementations) and
[Geometric types](../language/geometric-types.md).

## Destination

Storage of the caller to which an operation writes its result. See
[Destination passing, scratch and local mutation](../storage-ownership.md#destination-passing-scratch-and-local-mutation).

## Diagnostic

The report that the compiler writes for a program that it rejects, or for a
command that it cannot carry out. It has a [code](#code) and a message, and it
may have a [place](#place) and [notes](#note). See
[Diagnostics](../language/diagnostics.md) and the
[guide](../guide/diagnostics-and-cli.md#reading-a-diagnostic).

## Differential

The covector that a function gives at a point. For a
[smooth map](#smooth-map) `φ` from an object `X` to a 1-dimensional
[smooth affine object](#smooth-affine-object) and a point `x` of `X`, the
differential of `φ` at `x` is the [cotangent pullback](#cotangent-pullback)
of the coordinate covector at `φ(x)`. Its components are the partial
derivatives of `φ` at `x`. It needs no metric. See
[Reverse-pass primitives](../language/smooth-declarations.md#reverse-pass-primitives)
and the [guide](../guide/smooth-geometry.md#the-differential).

## Dispatch

The static selection of one method of a generic from the argument types. The
compiler makes and checks every choice at compile time, and no method lookup
happens at run time. Expected results never influence the choice. See
[Selection](../stage1a.md#selection) and the
[guide](../guide/dispatch.md#how-a-method-is-chosen).

## Dispatch key

A tuple of argument types from `Nat`, `Int`, `Bool` and `Unit`, one per
parameter of a generic. It is also called a **key**. The checker examines
every key for ambiguity, including keys outside the
[callable domain](#callable-domain). See
[Generic declarations](../stage1a.md#generic-declarations) and
[Selection](../stage1a.md#selection).

## Domain

The word has two meanings:

1. The domain of a generic consists of the [keys](#dispatch-key) in its
   explicit `domain` header, or the keys its concrete methods accept when
   the header is omitted. Its [callable domain](#callable-domain) includes
   the keys of its abstract methods. See
   [Generic declarations](../stage1a.md#generic-declarations) and the
   [guide](../guide/dispatch.md#generics-and-methods).
2. The domain of an `indexed classification` is the complete finite list of
   implementations that it classifies. The domain of an implementation is
   that implementation alone. See
   [Classifications](../indexed-source.md#classifications) and the
   [guide](../guide/indexed-profile.md#a-classification).

## Driver

The part of the [frontend](#frontend) that reads the command line and the
input files, starts the kernel, shows the diagnostics, runs the native build
and writes the output file. See [The driver](../internals/driver.md).

## Edit authority

The right to add methods to a generic. The module that defines the generic
holds it first, and a [transfer](#transfer) moves it to another module.
Imports, `pub`, qualified names and child modules do not grant it. A
[grant](#grant) lets an assembly borrow it for a region as an edit loan, which
the recipient's contribution uses.
A transfer does not move authority over abstract-type membership or
abstract-method contracts. See
[Edit authority](../guide/modules-and-authority.md#edit-authority) and
[Transfers](../language/edit-authority.md#transfers).

## Edit loan

Temporary, exclusive edit authority over a region of a generic. An assembly
takes it from a grant with `borrow` and gives it back at the closing brace. A loan from
a `delegable` grant or delegation can be lent on as a nested loan through a
[delegation](#delegation). An edit loan grants no access to storage; compare
[storage loan](#storage-loan).
See [Assemblies](../language/edit-authority.md#assemblies).

## Eigenprojector

The matrix adj(tI − H(p))/χ′(p, t) of a [branch point](#branch-point) (p, t)
of an [endomorphism field](#endomorphism-field) H with the characteristic
polynomial χ. It is an idempotent of trace one with
H(p)·P = P·H(p) = t·P, and
`branch_projector` reads its entries. See
[Branch observations](../language/spectral-observations.md#branch-observations) and the
[guide](../guide/spectral-observations.md#eigenvalues-as-inputs).

## Endomorphism field

An n × n matrix H of polynomials with rational coefficients in the
coordinates of a smooth affine object, declared with `indexed endomorphism`
as `rows(…) of V`, which acts on the [free module](#free-module) V of rank n.
A field declared `symmetric` has a checked H = Hᵀ. See
[Endomorphism fields](../language/spectral-observations.md#endomorphism-fields) and the
[guide](../guide/spectral-observations.md#a-matrix-field-on-the-plane).

## Entry point

The function `main` of a program, with the signature `fn main() -> Int`, or a
`resource fn main() -> Int` in manifest mode. `vastitas build` requires one,
and the executable exits with the [exit status](#exit-status) of the integer
that it returns. See
[The entry point](../language/programs.md#the-entry-point).

## Erased evaluator

The evaluator of a [registry entry](#registry-entry) that computes a
[primitive](#primitive) call on the runtime structures that generated
programs link. It applies operations of `IndexedRuntime`, `AlgebraRuntime`
or `SmoothRuntime`. Compare [logical evaluator](#logical-evaluator) and
[erasure](#erasure). See
[Add an indexed primitive](../development/primitives.md#terms).

## Erasure

The word has two qualified uses:

1. The **erasure of a primitive value** maps a value of the Core semantics to
   the runtime structure that generated programs link, such as a smooth
   program or a fiber. The oracle proves for every
   [registry entry](#registry-entry) that a successful logical evaluation
   erases to the entry's [erased evaluator](#erased-evaluator) on the erased
   operands. See
   [Add an indexed primitive](../development/primitives.md#terms).
2. Elsewhere, erasure removes what only the checker needs before native
   execution, such as nominal tags and the function values that
   [specialization](#specialization) erases. See
   [Compiler protocols](../protocol.md).

## Error type

One of the types `ErrorKind`, `UTF8Error` and `IOError`. A value of type
`ErrorKind` is a kind of an IO error, with a constant `ErrorKind::Name` for
each kind and the comparisons `==` and `!=`. A value of type `UTF8Error` is
the error of bytes that are no UTF-8 text. A value of type `IOError` is an
[IO error](#io-error). See
[Error types](../language/types.md#error-types).

## Event

One step of an [assembly](#assembly): `borrow`, `reborrow`, `apply`,
`return`, `transfer` or `seal`. The compiler replays the events in order. See
[Assemblies](../language/edit-authority.md#assemblies).

## Existential package

A value that hides a witness object together with fields whose types depend on
it, such as a point on the hidden object. `pack` creates one. Each `unpack`
opens it with a fresh scoped identity, even when the same package is opened
twice. An `indexed package` declaration declares a package type such as
`Pointed`. An existential package is unrelated to a [package](#package) of
source code. See
[Existential packages](../language/geometric-types.md#existential-packages),
the [guide](../guide/indexed-geometry.md#existential-packages) and
[Existential packages](../indexed-source.md#existential-packages) of indexed
declarations.

## Exit status

The status with which an executable exits: the `Int` result of its entry
point modulo 256, from 0 to 255, as in C. A program returns 0 on success. See
[The entry point](../language/programs.md#the-entry-point).

## Expected type

The type that the position of an expression requires, such as the annotation
of a `let` statement or the type of a parameter for an argument. An integer
literal has type `Nat` where its expected type is `Nat`, and `Int` otherwise.
See [Literal expressions](../language/expressions.md#literal-expressions).

## Export

The `[geometry_compat]` table of a manifest. It maps the
[core syntax](#core-syntax), such as `Point<X, Base(QQ)>` and `origin(X)`, to
indexed declarations for a program in manifest mode. See
[Geometry compatibility exports](../packages.md#geometry-compatibility-exports)
and [Core geometry syntax](../indexed-source.md#core-geometry-syntax).

## Expression

A construct that computes a value, such as a literal, a call, a block or an
`if`. Evaluating an expression has no effects. See
[Expressions](../language/expressions.md).

## Extent

A size in a `runtime_` statement or type: a literal, or a `Nat` or `Int`
binding that the program computes. See
[Runtime extents](../storage/resource-programs.md#runtime-extents).

## Failure value

The value of a [tangent or cotangent fiber](#tangent-or-cotangent-fiber) family
that stands for no vector or covector. A cotangent pullback returns it for a
covector that is not at the image point, and every pullback of the failure
value is the failure value. It is at no point, and it equals no value, itself
included. Its components and its pairings read `(0, 0)`, which no rational
number reads. A [frame array](#frame-array) and a [map array](#map-array) have
a failure value too, which a contraction in frames returns for operands at
different points. `branch_differential` returns it off the
[branch points](#branch-point) of its branch. See [Fiber primitives](../language/smooth-declarations.md#fiber-primitives),
[Contraction in frames](../language/frames.md#contraction-in-frames) and the wire
[smooth forms](../protocol.md#smooth-forms).

## Family

A type former declared with `indexed family`. Its parameters are objects,
markers, domains or natural numbers. `Point` and `Morphism` are families. See
[Families](../indexed-source.md#families) and the
[guide](../guide/indexed-profile.md#families-of-types).

## Fast like C

The performance goal of Vastitas, which has the highest priority among its
design goals. It names a C/C++-class target: a mathematical abstraction must
admit native code with the storage access, the allocation and the numerical
kernel calls of a competent C implementation of the same computation. See
[Fast like C](../storage-ownership.md#fast-like-c) and the
[Introduction](../index.md#design-goals).

## Fiber coordinate

The variable t that `eigen(H, t)` names for a [spectral pair](#spectral-pair).
It follows the coordinates of the object, so the characteristic polynomial,
the adjugate, an element of a module observation and a
[gap witness](#gap-witness) are polynomials in the coordinates and t. It is
no coordinate of the object and no basis name of the module of the field. See [Spectral pairs](../language/spectral-observations.md#spectral-pairs) and
the [guide](../guide/spectral-observations.md#the-characteristic-polynomial).

## Fiber product

The presented affine object `fiber(X, Y)` of two presented affine objects over
a common base. It is unrelated to a
[tangent or cotangent fiber](#tangent-or-cotangent-fiber). See
[Fiber products](../affine-geometry.md#fiber-products).

## Field

A value that an [existential package](#existential-package) of indexed
declarations holds beside its witness. A [case](#case) of an `indexed package`
declaration lists the fields, each as a family with its
[bound indices](#bound-index). The word is unrelated to an exact field of
coefficients. See
[Existential packages](../indexed-source.md#existential-packages).

## Fingerprint

The text `fnv1a64:` and 16 lowercase hexadecimal digits that the kernel
computes from the canonical content of a [calibration](#calibration): its
calibrated coordinates with their values and uncertainties, its method, its
reference and its revision. A [comparison](#comparison) records it. See
[Calibrations](../language/physical-models.md#calibrations).

## Finite carrier

A set of named members declared by `indexed finite`. Its package, module
and declaration name identify it. See
[Finite carriers and tables](../indexed-source.md#finite-carriers-and-tables).

## Finite functor

A pair of [finite tables](#finite-table) that maps the objects and arrows
of one named category into another. The maps preserve both endpoints of
each arrow, identities and composition. See
[Finite carriers and tables](../indexed-source.md#finite-carriers-and-tables).

## Finite table

A function declared by `indexed table` from a tuple of
[finite carriers](#finite-carrier) to one finite carrier. Its rows give
one output member for every possible input tuple. See
[Finite carriers and tables](../indexed-source.md#finite-carriers-and-tables).

## Flat mode

The compiler mode that takes one entry file and any number of `--lib`
libraries, without a manifest. Flat mode has no modules, imports, `pub` or
other package-only declarations. Compare [manifest mode](#manifest-mode). See
[Flat mode](../language/programs.md#flat-mode).

## Floating-point literal

A token such as `1.5`, `125e-3` or `0x1.8p1`. It writes a
[represented scalar](#represented-scalar) in a function of a package, or a
number of a [payload](#payload). See
[Other literals](../language/lexical-structure.md#other-literals).

## Forward Core

The `let`s of [compiled reverse Core](#compiled-reverse-core) that bind the
input point of a [reverse site](#reverse-site) and its image along each map of
the site, in application order, as ordinary Core values. The images are
evaluated points; the input point is the point operand as the source gives
it. They stand at a saved site, and inside the
[backward Core](#backward-core) of a recomputing site, which binds only the
images that its steps read. The last image is the primal value, and the other
points are the [residuals](#residual). Compare [backward Core](#backward-core). See
[Compiled reverse Core](../verification.md#compiled-reverse-core).

## Forward pass

The first part of a [cotangent pullback](#cotangent-pullback) along a
composite of [smooth maps](#smooth-map): the evaluation of the image of the
point along each map, first map first. The [reverse pass](#reverse-pass)
reads these points. See
[Reverse-pass primitives](../language/smooth-declarations.md#reverse-pass-primitives)
and the [guide](../guide/smooth-geometry.md#the-forward-pass-and-the-reverse-pass).

## Frame

An ordered list of vector fields on a
[smooth affine object](#smooth-affine-object) whose values form a basis of
the tangent fiber at every point, declared with `indexed frame` at a family
with the `frame` representation. Its columns give the frame vectors in the
coordinates of the object, as polynomials with rational coefficients. A
frame is a declaration, not a value. See
[Frame declarations](../language/frames.md#frame-declarations) and the
[guide](../guide/frames-and-dimensions.md#frames-of-the-plane).

## Frame array

A value of a family with the `frame_vector` or `frame_covector`
representation, such as `Coords<b>`: a point and the components of a vector
in the [frame](#frame) `b` at that point, or of a covector in the coframe
dual to `b`. The frame is part of its type. It may also be the
[failure value](#failure-value). See
[The frame profile](../language/frames.md#the-frame-profile) and the
[guide](../guide/frames-and-dimensions.md#arrays-in-a-frame).

## Free module

The module Aⁿ on a smooth affine object, where A is the ring of polynomials
with rational coefficients in its coordinates, with a named ordered basis of
n vectors, declared with `indexed free_module` and `basis(…)`. Its rank is at
most four. An [endomorphism field](#endomorphism-field) acts on it. See
[Free modules](../language/spectral-observations.md#free-modules) and the
[guide](../guide/spectral-observations.md#a-matrix-field-on-the-plane).

## Frontend

The command `vastitas`. It parses the command line and the source files of both
[flat mode](#flat-mode) and [manifest mode](#manifest-mode), and sends a
wire request to the independent kernel, which checks every name and annotation. See
[Compiler architecture](../development/architecture.md).

## Function

One or more named `fn` declarations belonging to a single defining module.
A singleton has one body. A [generic](#generic) selects a body by its
arguments. A function's result depends only on its arguments. Compare
[lambda](#lambda) and
[resource function](#resource-function). See
[Functions](../language/functions.md).

## Function with macros or IO

A function that the checker of the macro and IO language reads: it has IO
or an effect contract, it has a macro call and no form that the indexed
language alone has, or it names another such function. It has no `while`
and no `loop`. See
[Calls of ordinary functions](../language/macros-and-io.md#calls-of-ordinary-functions).

## Function value

A value of a type `Fn<A, R>`: a named function or a [lambda](#lambda).
Function values are independent: they capture nothing from their
surroundings. Every call of a function value resolves to one static target,
and [specialization](#specialization) erases function values. See
[Function values](../stage1b.md) and the
[guide](../guide/function-values.md).

## Gap witness

The polynomial W of a [branch](#branch) of a spectrum with the
characteristic polynomial χ, of degree in the
[fiber coordinate](#fiber-coordinate) below the rank, with W·χ′ − gᵉ a
multiple of χ for the localization g and the exponent e. It certifies that
every eigenvalue is simple where g is not zero. It is not the
[witness](#witness) of an existential package. See
[Branches](../language/spectral-observations.md#branches) and the
[guide](../guide/spectral-observations.md#simple-eigenvalues-on-a-chart).

## Generic

A named `fn` family whose methods dispatch on a finite tuple of scalar
argument types. An explicit header can specify its arity and domain.
Binding the family preserves its owner. A call through the binding or a
parameter of a specific `Fn` type selects a method by argument types. See
[Generic declarations](../stage1a.md#generic-declarations) and the
[guide](../guide/dispatch.md#generics-and-methods).

## Global object

The one object that an `indexed global` declaration declares. Types name it by
its path, and a primitive with the binding `global(G)` gives it as a value.
Two global objects are different objects. See
[Global objects](../indexed-source.md#global-objects).

## Glued object

An `indexed glued` declaration: two [charts](#chart) glued along a
[chart transition](#chart-transition) between an open of each, in the
[site](#site) of its implementation. It has no value. See
[Glued objects](../language/gluing.md#glued-objects) and the
[guide](../guide/gluing.md#gluing-along-a-transition).

## Gradient

The vector that `sharp` gives for the [differential](#differential) of a
function at a point, under a named [smooth metric](#smooth-metric) with
[nondegenerate evidence](#nondegenerate-evidence). It depends on the metric.
No primitive computes a gradient: a program writes it as an ordinary
function. See [Flat and sharp](../language/smooth-declarations.md#flat-and-sharp)
and the [guide](../guide/smooth-geometry.md#metrics-and-gradients).

## Gram matrix

The matrix `G` of a [smooth metric](#smooth-metric) `g` in the coordinates of
its object, so that `g(v, w) = vᵀGw`. `gram(…)` gives its rows, and
`euclidean` is the identity matrix. It is constant and symmetric, and its
entries are rational numbers. See
[Metrics](../language/smooth-declarations.md#metrics). The
[metric](#metric) of a numerical space has a Gram matrix too, which is
diagonal. See [Metrics](../linalg/transforms-and-metrics.md#metrics).

## Grant

A `grant` declaration offers a [region](#region) of edit authority over a
generic to one recipient module. It becomes usable once its module has received
that authority. The grant names the recipient by its package's manifest
`[package] name` and its module path. A grant is a permission, not a loan: an
assembly borrows it to obtain an edit loan. See
[Grants and delegations](../language/edit-authority.md#grants-and-delegations).

## Grouping

The part `axes(…), s` of a [tensor](#tensor) declaration. It says which axes
index the rows and which the columns of the matrix that stores the cells. See
[Tensors](../linalg/networks-and-packing.md#tensors).

## Guarantee

A property that every program that the compiler [accepts](#accept) has, or
that every run of the compiler has. A guarantee reaches as far as its
evidence. See [Guarantees](../language/guarantees.md).

## Higher-order function

A function with a function parameter or a function result. See
[Specialization](../stage1b.md#specialization).

## Identity

What makes an object, a space, a basis or an allocation the one that it is,
apart from every other. The checker tracks identities, and an identity never
comes from structure. See [nominal identity](#nominal-identity) and
[Geometric types](../language/geometric-types.md).

## Identity Gram data

The Gram data of a [metric](#metric) that is `orthonormal`, a
`scaled_identity` with the entry 1 or a `diagonal` whose entries are all 1.
`adjoint` and `hermitian` need it. Over a space of dimension 0 every metric
has it. See [Metrics](../linalg/transforms-and-metrics.md#metrics).

## Implementation

An `indexed implementation` declaration, such as `Grid`. It records a
coefficient marker, a [representation](#representation) and its
[capabilities](#capability). See
[Implementations](../indexed-source.md#implementations).

## Indexed declaration

A declaration that begins with `indexed`. Its kinds are `marker`,
`implementation`, `classification`, `global`, `family`, `package`,
`primitive`, `affine`, `morphism`, `metric`, `evidence`, `iso` and
`cartesian`. Indexed declarations let any package declare an indexed
[profile](#profile), and the standard geometry library uses them. See
[Indexed declarations](../indexed-source.md),
[Smooth affine declarations](../language/smooth-declarations.md) and the
[guide](../guide/indexed-profile.md).

## Indexed type

A type that applies a family of an `indexed` declaration to its arguments, such
as `geo::Point<X, geo::Base>`, or the type `Object<D, M>` of an object. See
[Indexed types](../language/types.md#indexed-types).

## Integer type of a fixed width

One of the types `I64`, `I32`, `U8`, `USize` and `U64`. A value of such a
type is an integer of the range of the type. The types have literals,
comparisons and the conversion `int`, and no arithmetic. See
[Integer types of a fixed width](../language/types.md#integer-types-of-a-fixed-width).

## Involution

The scalar involution of a linear implementation: the identity for real
coefficients and complex conjugation for complex ones. `involution` declares
a binding of it. See
[Dual and conjugate spaces](../linalg/transforms-and-metrics.md#dual-and-conjugate-spaces).

## IO action

A value of type `StdIO<T>` that describes a computation the host can run
once. It produces a `T` and can perform the [declared stream
effects](../language/macros-and-io.md#functions-and-effects).

## IO error

A value of type `IOError`: the error of an operation of IO. It has one of
eight constructors, such as `IOError::UnexpectedEOF` and `IOError::Os(code)`,
and five of them hold one value. A `match` expression reads it. See
[IO errors](../language/types.md#io-errors).

## Isomorphism

An `indexed iso` declaration: the checked statement that two declared
[morphisms over a base](#morphism-over-a-base) are inverse to each other. See
[Isomorphisms](../affine-geometry.md#isomorphisms).

## Issuer

The module that declares a grant or a delegation. See
[Grants and delegations](../language/edit-authority.md#grants-and-delegations).

## Item

The word has two meanings:

1. A declaration at the top level of a source file or of a module, such as a
   function, a generic or a module. Statements and expressions occur only
   inside items. See [Items](../language/items.md).
2. One of the integers of a value of type `Vec<Int>`, at a position that
   counts from 0. See [Vector types](../language/types.md#vector-types).

## Jacobian step

The step of [backward Core](#backward-core) along a declared
[smooth map](#smooth-map). It applies the transpose of the map's
[Jacobian table](#jacobian-table), evaluated at the saved input point, to the
seed. It gives the [failure value](#failure-value) unless the seed lies over
the saved output point. Compare [opaque step](#opaque-step). See
[Compiled reverse Core](../verification.md#compiled-reverse-core).

## Jacobian table

The matrix of partial derivatives of a declared [smooth map](#smooth-map), as
polynomials with rational coefficients. The kernel computes it from the map
when it lowers the program, and each step in the program holds its table as data.
A step of [backward Core](#backward-core) along the map evaluates the table at
the saved input point and applies its transpose to the seed. That step is a
[Jacobian step](#jacobian-step). See
[Compiled reverse Core](../verification.md#compiled-reverse-core).

## Kernel

The Lean program in `lean-kernel/` that checks every program independently of
the frontend. It resolves names, allocates identities, checks every body and
generates code from the checked result. It depends on the Lean
distribution only. See [Compiler architecture](../development/architecture.md).

## Kernel root

The directory of the Lake package of the [kernel](#kernel). It holds the
sources, the built executable and the ABI headers for the [storage runtime](#storage-runtime)
and [numerical runtime](#numerical-runtime). `VASTITAS_KERNEL_ROOT` names it.
The driver finds the kernel executable there and generates the runtime
from definitions in the compiler. See
[The kernel and its build identity](../guide/cli.md#the-kernel-and-its-build-identity)
and [Starting the kernel](../internals/driver.md#starting-the-kernel).

## Key

See [dispatch key](#dispatch-key).

## Label

The text that [`show!`](../language/programs.md#showing-values-with-show)
writes before ` = value`: the source text of its expression, with each run
of whitespace replaced by one space. A label is presentation only.

## Lambda

A function expression such as `fn(x: Int) -> Int { x + 1 }`. A lambda states
every parameter type and its result type, and it captures nothing from its
surroundings. See
[Lambda expressions](../language/expressions.md#lambda-expressions) and the
[guide](../guide/function-values.md#no-captures).

## Layout

The descriptor `layout(offset, rows, columns, leading, transposed)` of a
[view](#view). It describes a column-major rectangle in an allocation: a byte
offset, the numbers of stored rows and columns, the leading dimension in
cells and a transposition flag. See
[Storage types](../storage/resource-programs.md#storage-types) and the
[guide](../guide/storage.md#layouts).

## Length

The number of the [items](#item) of a value of type `Vec<Int>`. See
[Vector expressions](../language/expressions.md#vector-expressions).

## Limit

A fixed bound of the compiler on the size of a program or on the work of
checking it. A program beyond a limit is an error. See
[Limits](../language/limits.md) and [Appendix D](limits.md).

## Line separator

A character that ends a line in another convention than LF or CR LF, such as
a form feed or U+2028. A source file contains none. See
[Source text](../language/lexical-structure.md#source-text).

## Linear implementation

An `indexed implementation` with a `linear_descriptor` representation. It
says over which base object and with which coefficients, real or complex, its
[spaces](#space) are. See
[Linear implementations](../linalg/maps-and-gemm.md#linear-implementations).

## Live

An [owner](#owner) of storage or a [storage loan](#storage-loan) is live from
the parameter or the statement that binds it to the statement that ends it:
a `move`, a `drop` or a call that takes an owner, and the `release` of a
loan. See
[Resource functions](../storage/resource-programs.md#resource-functions).

## Loan

The word has two meanings:

1. An [edit loan](#edit-loan) is edit authority over a region of a generic
   that an assembly borrows. See
   [Assemblies](../language/edit-authority.md#assemblies).
2. A [storage loan](#storage-loan) is access to one view of an allocation for
   a limited time. See
   [Storage types](../storage/resource-programs.md#storage-types).

## Logical evaluator

The evaluator of a [registry entry](#registry-entry) that computes the value
of a [primitive](#primitive) call on the values of the Core semantics. Compare
[erased evaluator](#erased-evaluator). See
[Add an indexed primitive](../development/primitives.md#terms).

## Logical path

The names of the modules from the root module of a package down to a module,
such as `math::exact`. The file of a file module depends only on its logical
path. See [Module declarations](../language/modules.md#module-declarations).

## Lowering

The text or the smaller form that a compiler pass produces for a checked
construct. The lowering of a [primitive](#primitive) call is the operation of the
[native runtime](#native-runtime) that a program calls for it, with the maps, matrices
and coordinates of its binding as data. Other passes lower checked source to [Core](#core), and their checked
records keep the lowering equation. See
[Add an indexed primitive](../development/primitives.md#terms).

## Macro

A declaration that matches token trees and produces syntax for an
expression. See [Macro declarations](../language/macros-and-io.md#macro-declarations).

## Manifest

The file `Vastitas.toml` at the root of a package. It names the package and its
dependencies. See [Manifests](../packages.md#manifests) and the
[guide](../guide/creating-a-package.md#a-package-of-one-file).

## Manifest diagnostic

A [diagnostic](#diagnostic) for an error in the text of a manifest. It names
the manifest and has the code `E_MANIFEST`. See
[Diagnostic lines](../language/diagnostics.md#diagnostic-lines).

## Manifest mode

The compiler mode that takes one manifest with `--manifest-path`. Modules,
imports, resource functions, indexed declarations and edit-authority
declarations appear only in this mode. Compare [flat mode](#flat-mode). See
[Manifest mode](../language/programs.md#manifest-mode).

## Manifold claim

An `indexed manifold` declaration: the checked statement that the real
points of a [glued object](#glued-object) of the smooth site form a smooth
manifold of the stated dimension, with a
[separation witness](#separation-claim). See
[Manifold claims](../language/gluing.md#manifold-claims) and the
[guide](../guide/gluing.md#the-real-projective-line).

## Map array

A value of a family with the `frame_map` representation, such as
`FrameMap<b, c>`: a source point, a target point and the matrix of a linear
map between the tangent fibers at those points, in the [frames](#frame) `b`
and `c`. `frame_matrix` gives the map array of the derivative of a smooth
map at a point, and a [transition](#transition) is a map array. It may also
be the [failure value](#failure-value). See
[The frame profile](../language/frames.md#the-frame-profile) and
[Map arrays and transitions](../language/frames.md#map-arrays-and-transitions).

## Marker

A package declares a **coefficient marker** with `indexed marker`.
An implementation records its marker. In a coefficient position, a module
path such as `QQ` selects its public marker `QQ::Coeff`. The marker and
the [base object](#base-object) `Base(QQ)` differ. See
[Markers](../indexed-source.md#markers) and the
[guide](../guide/indexed-profile.md#a-marker-and-an-implementation).

## Mathematical bridge

The proof package in `lean-bridge/`. It proves with mathlib what the kernel's
definitions mean; the kernel, the oracle and the compiler do not depend on it.
A claim with status Proved (bridge) cites its theorems. See
[Independent mathematical bridge](../verification.md#independent-mathematical-bridge).

## Matrix bound

A number that bounds the size of the [Gram matrix](#gram-matrix) of a
[smooth metric](#smooth-metric) as a whole: the product of the Euclidean norms of
its rows, each cleared of its denominators, and of the largest least common
denominator of a row. It limits the size of the certificates of
[nondegenerate evidence](#nondegenerate-evidence) and
[Riemannian evidence](#riemannian-evidence), which the bound on one entry
does not. See [Metrics](../language/smooth-declarations.md#metrics) and
[Smooth metrics](limits.md#smooth-metrics).

## Measured value

`measured(v, u = w)`: an exact rational value v with the standard uncertainty
w, a positive rational. See [Calibrations](../language/physical-models.md#calibrations).

## Method

One body of a generic. A method gives each parameter a selector, declares a
result type and may require capabilities. See
[Method declarations](../stage1a.md#method-declarations) and the
[guide](../guide/dispatch.md#generics-and-methods).

## Metric

The word has two meanings:

1. A numerical metric is a Hermitian form on a numerical [space](#space),
   declared with `metric` by its diagonal Gram matrix in a basis. A program
   names a metric wherever an adjoint or a Hermitian pairing needs one. See
   [Metrics](../linalg/transforms-and-metrics.md#metrics).
2. A [smooth metric](#smooth-metric) is a metric of a
   [smooth affine object](#smooth-affine-object), declared with
   `indexed metric` at a [metric form](#metric-form) by a constant symmetric
   Gram matrix. See [Metrics](../language/smooth-declarations.md#metrics).

## Metric form

A family with the `metric_form` representation, such as `MetricForm<X>`, over
a [smooth affine object](#smooth-affine-object) `X`. An `indexed metric`
declaration names a metric form and gives a constant symmetric Gram matrix in
the coordinates of `X`. No value has a metric form type. `flat` and `sharp`
name their metric explicitly, and no metric is ever selected by default. A
metric form is distinct from the diagonal Hermitian `Metric` of
[transforms and metrics](../linalg/transforms-and-metrics.md). See
[Metrics](../language/smooth-declarations.md#metrics) and the wire
[metric forms](../protocol.md#metric-forms).

## Model

A declaration of `nature::model` that gives a symmetric
[endomorphism field](#endomorphism-field) its physical meaning: a
[reading](#reading) of its object, a [convention](#convention), the prepared
and the observed basis vector, the [transition average](#transition-average)
that it predicts and a regime, which it records as an assumption. See
[Models](../language/physical-models.md#models) and the [guide](../guide/physical-models.md#what-the-model-means).

## Module

A namespace inside a package. The root source file is the **root module** of
the package. A child module is an **inline module**, a `mod name { ... }`
block, or a **file module**, a file that `mod name;` loads. Each module has a
[logical path](#logical-path) from the root module. See
[Modules](../language/modules.md).

## More specific

Method `a` is more specific than method `b` when its selectors are no
broader, its requirements are no weaker, and one of these comparisons is
strict. See [Selection](../stage1a.md#selection).

## Morphism

A value of a type `Morphism<X, Y>`: a map from the object `X`, its
[source](#source), to the object `Y`, its [target](#target). In an indexed
profile it is a value of a family with the representation `morphism`. An
`indexed morphism` declaration declares a [smooth map](#smooth-map) or a
[morphism over a base](#morphism-over-a-base). See
[Geometric types](../language/geometric-types.md) and
[Families](../indexed-source.md#families).

## Morphism over a base

A value of a [relative family](#relative-family), such as `Over<X, Y, S>`: a
morphism from the [presented affine object](#presented-affine-object) `X` to
`Y` that commutes with their [structure maps](#structure-map) to `S`. A
declared morphism gives each coordinate of the target as a polynomial in the
coordinates of the source. See
[Morphisms over a base](../affine-geometry.md#morphisms-over-a-base) and the
[guide](../guide/affine-geometry.md#morphisms-are-written-as-pullbacks).

## Mutable variable

A binding of `let mut`, whose value an assignment can change. It has the type
`Bool`, `Nat`, `Int`, `Pair<Nat>` or `Pair<Int>`. See
[Assignments](../language/statements.md#assignments).

## Native refinement

The statement that the executable of a program computes the value of the
program that the checker accepted. It is not proved: it rests on the Lean
compiler and the C compiler, and tests exercise it. See
[What acceptance means](../language/guarantees.md#what-acceptance-means).

## Native runtime

A library that a generated program links: the runtime modules of the kernel
package, the storage runtime or the numerical runtime. See
[Compiler architecture](../development/architecture.md#components).

## Network

A graph of [occurrences](#occurrence) of numerical maps whose
[ports](#port) an edge contracts. A `contract` block declares a network of
two maps. See [Two-map networks](../linalg/networks-and-packing.md#two-map-networks).

## Nominal identity

Identity that comes from a declaration or a construction, never from structure.
Every `Affine(...)` construction and every `space` declaration has a fresh
identity. Equal settings, base objects, dimensions or descriptors never
identify two objects. Abstract types and indexed declarations also have nominal
identity. See [Object identity](../language/geometric-types.md#object-identity) and the
[guide](../guide/indexed-geometry.md#identity-is-nominal).

## Nominal object

An object with [nominal identity](#nominal-identity), such as the result of
`Affine(QQ, 2)`. A point's type names the object that the point lies on. See
[Object identity](../language/geometric-types.md#object-identity) and the
[guide](../guide/indexed-geometry.md#identity-is-nominal).

## Nondegenerate evidence

An `indexed evidence` declaration `nondegenerate(g)` for a metric `g` with Gram
matrix `G`. The kernel computes an inverse `B` of `G`, and it checks again that
`G B` and `B G` are the identity. A singular Gram matrix has no nondegenerate
evidence. `sharp` requires nondegenerate evidence for its metric. See
[Metric evidence](../language/smooth-declarations.md#metric-evidence) and the wire
[metric forms](../protocol.md#metric-forms).

## Normal form

The canonical representative of a polynomial in the
[coordinate ring](#coordinate-ring) of a presented affine object: its
remainder on division by the reduced Gröbner basis of the relations. Two
polynomials are equal in the coordinate ring exactly when their normal forms
are equal. See
[Presented affine objects](../affine-geometry.md#presented-affine-objects).

## Note

A line of a [diagnostic](#diagnostic) that points to a related
[place](#place), such as the construction that introduced an identity. A
note whose message begins with `help:` proposes a correction. See
[Diagnostic lines](../language/diagnostics.md#diagnostic-lines).

## Numerical build

A `vastitas build` of a program whose entry point reaches a
[product statement](#product-statement). It links the
[numerical runtime](#numerical-runtime) and the OpenBLAS library, and it
needs `--openblas-prefix`. See
[Numerical builds](../guide/cli.md#numerical-builds).

## Numerical map

A [view](#view) of storage presented as the matrix of a linear map between
two [spaces](#space), in a named [basis](#basis) of each. A `map` statement
declares one, and `gemm` multiplies two. Also called a **map**. See
[Maps](../linalg/maps-and-gemm.md#maps).

## Numerical runtime

The component of the [generated runtime](../internals/driver.md#the-generated-runtime)
that checks physical operands, computes scalar products and calls OpenBLAS.
An executable whose entry point reaches a [product statement](#product-statement)
links this component and the OpenBLAS library. See
[What `check` and `build` start](../guide/cli.md#what-check-and-build-start).

## Object

A value on which points lie and between which morphisms run. In the geometric
core an object is an affine space of a fixed dimension over a coefficient
marker, a value of the type `Scheme` or `CInfScheme`. In an indexed profile
an object is a value of an [object type](#object-type). Every object has
[nominal identity](#nominal-identity). Compare
[descriptor object](#descriptor-object), [global object](#global-object),
[presented affine object](#presented-affine-object) and
[smooth affine object](#smooth-affine-object). See
[Geometric types](../language/geometric-types.md) and
[Object types](../indexed-source.md#object-types).

## Object type

A type `Object<D, K>`, where `D` names a classification or an implementation
and `K` a marker. Its implementations are the implementations in the
[domain](#domain) of `D` whose marker is `K`. One object type **lies within**
another when both name the same marker and every implementation of the first
is an implementation of the second. See
[Object types](../indexed-source.md#object-types).

## Occurrence

A node of a [network](#network) or of a contraction tree. It stands for one
use of a map or of a [tensor](#tensor). See
[Two-map networks](../linalg/networks-and-packing.md#two-map-networks) and
[Contraction trees](../linalg/networks-and-packing.md#contraction-trees).

## Opaque step

A map of a [reverse site](#reverse-site) whose structure the compilation does
not open. Function parameters, values of branches and calls and
`composite(…)` are opaque steps, and so are maps that the `reverseLeaves`
[bound](limits.md#bounds-that-reject-nothing) does not reach: a `let`-bound map beyond
the remaining budget, or a whole map operand whose `compose` calls exceed it.
[Backward Core](#backward-core) pulls the seed back along an opaque step with
the [runtime reverse pass](#runtime-reverse-pass) in the site's residual
policy. Compare [Jacobian table](#jacobian-table). See
[Compiled reverse Core](../verification.md#compiled-reverse-core).

## Oracle

The Lean proof package in `lean/`. It proves theorems about the kernel's
definitions. Compilation and generated programs never run it. See
[Verification boundaries](../verification.md).

## Ordinary function

A function that the checker of the indexed language reads, in an ordinary
module or in a file with macros or IO. A function with macros or IO can
call it. With a `while`, a `loop`, a finite binder or an `Fn` type it can
hold [macro calls](../language/macros-and-io.md#macro-calls-in-ordinary-functions).
See
[Calls of ordinary functions](../language/macros-and-io.md#calls-of-ordinary-functions).

## Ordinary module

A module without macros and IO, which the compiler reads with the grammar
of the indexed language. Each of its functions is an ordinary function. See
[Calls of ordinary functions](../language/macros-and-io.md#calls-of-ordinary-functions).

## Owned map

A storage [owner](#owner) whose allocation holds the initialized matrix of a
map between two bases. `owned` makes one, and `OwnedMap<bs, bt>` is its type
as a parameter or result. See
[Owned maps](../linalg/maps-and-gemm.md#owned-maps).

## Owned result

An owner that a resource function hands to its caller. The function declares
it after `returns`. See
[Resource functions](../storage/resource-programs.md#resource-functions).

## Owned-map package

An owner that `pack` makes from an [owned map](#owned-map) and that hides
the target space and its basis. `OwnedMapTo<bs, n>` is its type. It is not
usable as an owned map until `unpack` opens it with a fresh space and basis. It is not a [package](#package) of source files. See
[Owned-map packages](../linalg/maps-and-gemm.md#owned-map-packages).

## Owner

The word has three meanings. Qualify it where the context does not decide.

1. The **owner** of a function or other declaration is its defining package,
   [logical path](#logical-path) and name. Aliases, reexports, file names and read order
   never change it. See [Owners](../language/edit-authority.md#owners).
2. The **current owner** of a generic is the module that holds its edit
   authority: its defining module, until a [transfer](#transfer) changes it.
   See [Owners](../language/edit-authority.md#owners) and
   [Transfers](../language/edit-authority.md#transfers).
3. A **storage owner** is a binding that owns an
   [allocation](#allocation). `allocate` creates one, `move` and calls hand
   it on, and `drop` frees it. See
   [Storage types](../storage/resource-programs.md#storage-types) and the
   [guide](../guide/storage.md#owners-and-loans).

## Package

A directory with a `Vastitas.toml` manifest, a root source file and modules.
Compare [existential package](#existential-package). See
[Packages](../packages.md) and the [guide](../guide/creating-a-package.md).

## Package graph

The packages that a root manifest reaches through its dependencies. The
compiler checks every package of the graph. See
[The package graph](../packages.md#the-package-graph).

## Package label

The name of a file of a [package](#package) in a request of manifest mode:
the package's name and version, then the file's path in the package
directory, as in `demo@0.1.0/Vastitas.toml`. A label names no location, so a
package moved to another directory gives the same request. Not the label of
`show!`. See [Package namespaces](../protocol.md#package-namespaces).

## Packing

The copy of the cells of a view into another layout or into another grouping
of the axes of a [tensor](#tensor). A packing step is explicit, as `pack3` is,
and its target is storage that the program names. See
[Views, transpose, conjugation and packing](../storage-ownership.md#views-transpose-conjugation-and-packing)
and
[Packing and contraction](../linalg/networks-and-packing.md#packing-and-contraction).

## Path

A sequence of names separated by `::` that names a declaration, such as
`std::arithmetic::generic::add`. Its first segment may be `package`, `self`,
`super` or a dependency alias. See [Names and paths](../language/names-and-paths.md).

## Payload

The word has two meanings:

1. The value of one cell of storage in a resource statement, written
   `f64(…)`, `complex(…)`, `f64_bits(…)` or `complex_bits(…)`. A payload is
   one exact binary64 value, or two for a complex cell; the compiler never
   rounds one. See [Payloads](../storage/resource-programs.md#payloads).
2. The value that an option holds. Its type is the payload type `T` of
   `Option<T>`. See [Option types](../language/types.md#option-types).

## Physical dimension

A product of integer powers of [base dimensions](#base-dimension), such as
L · T⁻¹, or the dimensionless dimension 1. Each
[quantity kind](#quantity-kind) has one. It is unrelated to the dimension
of an object, the number of its coordinates, which `dim` gives. See
[Physical dimensions](../language/physical-dimensions.md).

## Physical interpretation

A declaration `indexed physical` that writes the Gram matrix of a
[smooth metric](#smooth-metric) with [scales](#scale) under a
[reading](#reading) of its object. The kernel checks that the entries give
the Gram matrix and that the terms of the metric have one
[physical dimension](#physical-dimension). It changes no other declaration
and no value. See
[Physical interpretations](../language/physical-dimensions.md#physical-interpretations) and the
[guide](../guide/frames-and-dimensions.md#scales-and-a-scaled-metric).

## Place

The position that a [diagnostic](#diagnostic) or a [note](#note) names: a
file, a line and a column. See [Places](../language/diagnostics.md#places).

## Point

The word has two meanings:

1. In the geometric core and in an indexed profile, a point is a value of a
   type `Point<X, S>`, or of a family with the representation `point`. It
   lies on the object `X`, its [target](#target), and has values in the
   [test object](#test-object) `S`. `point` is also the name of the second
   field of `pack` and `unpack` in the [core syntax](#core-syntax). See
   [Geometric types](../language/geometric-types.md).
2. A point of a [smooth affine object](#smooth-affine-object), a
   [rational point](#rational-point), has one
   rational coordinate for each coordinate of the object. Tangent and
   cotangent fibers lie over such a point. See
   [Smooth affine declarations](../language/smooth-declarations.md).

## Polynomial expression

An expression that denotes a polynomial with rational coefficients in the
coordinates of an object. It is built from integer literals, fractions
`frac(n, d)`, coordinate names, `+`, `-`, `*` and `^` with a literal
exponent. The images of a [smooth map](#smooth-map) and of a
[morphism over a base](#morphism-over-a-base), the relations of a
[presented affine object](#presented-affine-object) and the entries of a
[Gram matrix](#gram-matrix) are polynomial expressions. See
[Polynomial expressions](../language/smooth-declarations.md#polynomial-expressions).

## Port

An end of an [occurrence](#occurrence) that an edge may contract: the input
or the output of a map in a network, or one axis of a tensor in a contraction
tree. See [Two-map networks](../linalg/networks-and-packing.md#two-map-networks) and
[Contraction trees](../linalg/networks-and-packing.md#contraction-trees).

## Preflight

The checks that an operation makes before its first write: shapes, endpoints,
layouts, aliasing, initialization, the narrowing of sizes and the support of
the backend, together with the allocation of its scratch. A failure in
preflight preserves the output. See
[Initialization, branches and failure](../storage-ownership.md#initialization-branches-and-failure).

## Presented affine object

An object declared by `indexed affine` under an implementation with the
`presented_affine` representation: `spec[…]` with coordinates and polynomial
relations, a [fiber product](#fiber-product) or a
[principal open](#principal-open). It stands for the affine scheme of its
[coordinate ring](#coordinate-ring). Each declaration is one object. A
presented affine object is distinct from a descriptor object and from a
[smooth affine object](#smooth-affine-object). See
[Presented affine objects](../affine-geometry.md#presented-affine-objects)
and the [guide](../guide/affine-geometry.md#objects-given-by-equations).

## Primitive

An `indexed primitive` declaration. It binds a name, such as `origin` or
`compose`, to one of a closed set of primitive bindings. The checker audits
each primitive's representation, domain, arity, capabilities and family shapes.
See [Primitives](../indexed-source.md#primitives).

## Primitive association

The condition that a [primitive shape](#primitive-shape) places on the
operand list and the result of one call: the operands match the shape, every
relation of the shape holds and the result is the shape's result template,
instantiated at the operands. The checker decides it for every call. See
[Add an indexed primitive](../development/primitives.md#terms).

## Primitive binding

In source, the binding of an `indexed primitive` declaration is the part after
`=`, such as `compose(Morphism)`. It fixes the operands and the result of the
primitive. See [Primitives](../indexed-source.md#primitives). In the kernel, a
primitive binding is a constructor of `PrimitiveBinding` with its data: family,
base and object IDs and the embedded maps, matrices or coordinates. It is the
Core-level identity of a [primitive](#primitive) call and has one
[registry entry](#registry-entry). Displayed names and certificate strings
are not part of it. See
[Add an indexed primitive](../development/primitives.md#terms).

## Primitive family

The entry of one wire `op` in the family table of
`IndexedPrimitiveFamilies.lean`: the operation's fields with their kinds in
wire order, whether it is one of the Stage 2 and later forms, and how the resolved fields
build a [primitive](#primitive) binding. The wire decoder, the resolver and
the frontend's generated table read it. A primitive family is not a
[family](#family) declaration. See
[Add an indexed primitive](../development/primitives.md#3-the-primitive-family).

## Primitive registry

The closed, finite set of [primitive](#primitive) bindings that the checker
accepts. Each binding has one [registry entry](#registry-entry). The checker
derives a binding's validity contract, operand association, result type and
operand count from its registry entry. No source spelling or native symbol adds a binding. See
[Closed primitive binding inventory](../internals/indexed-checker.md#closed-primitive-binding-inventory).

## Primitive shape

The part of a [primitive](#primitive) binding's registry entry that lists
its operands, the relations between them and its result. A call of the
binding allocates when the result is a fresh object. The argument hints and the
[role table](#role-table) of the binding come from its shape. See
[Closed primitive binding inventory](../internals/indexed-checker.md#closed-primitive-binding-inventory).

## Principal open

The presented affine object `localize(X, f) inverse u`: the open subset of
`X` on which the polynomial `f` has the inverse `u`. See
[Principal opens](../affine-geometry.md#principal-opens) and the
[guide](../guide/affine-geometry.md#open-subsets).

## Private

Declared without `pub`: visible in the declaring module and in its
descendants only. See [Visibility](../language/names-and-paths.md#visibility).

## Product statement

A numerical statement that multiplies when the program runs: `gemm`,
`runtime_gemm`, `evaluate`, a pairing or a contraction. `vastitas build` needs the
OpenBLAS library for a program whose entry point reaches one. See
[Building a numerical program](../linalg/maps-and-gemm.md#building-a-numerical-program).

## Profile

The word has three qualified uses:

1. A **finite profile** is an explicitly bounded part of a broader feature
   that the compiler supports. For example, the
   [two-map network profile](../linalg/networks-and-packing.md#two-map-networks)
   admits two rank-two map occurrences joined by one evaluation edge.
2. An **indexed profile** is a set of indexed declarations that defines a
   geometric setting, such as the ordinary affine profile of
   `examples/packages/geometry/indexed/geo.vast`. See
   [Defining an indexed profile](../guide/indexed-profile.md).
3. A **coefficient profile** declares what the coefficients of numerical maps
   mean mathematically. See
   [Coefficient profiles](../guide/numerical.md#coefficient-profiles).

## Program

The set of source files that the compiler checks together: an entry file and
its `--lib` libraries in [flat mode](#flat-mode), or the packages that a
manifest reaches in [manifest mode](#manifest-mode). See
[Programs](../language/programs.md).

## Projective claim

An `indexed projective` declaration: the checked statement that a
[glued object](#glued-object) of the Zariski site is isomorphic to the
projective line $\operatorname{Proj} \mathbb{Q}[s, t]$. Its
**homogeneous coordinates** are `s` and `t`, and each of its entries
identifies a [chart](#chart) with a **standard chart** $D_+(s)$ or
$D_+(t)$, on which that coordinate is a unit. See
[Projective claims](../language/gluing.md#projective-claims) and the
[guide](../guide/gluing.md#the-projective-line).

## Property

One mathematical fact about a language construct or a standard-library module,
recorded in a [specification](#specification) with an example and one or more
[claims](#claim). See [Specifications](../specifications.md).

## Public

Declared with `pub`: nameable from every module that can reach the declaring
module. See [Visibility](../language/names-and-paths.md#visibility).

## Public checker route

One of the entry points that the kernel executable calls for a request of the
[wire protocol](#wire-protocol): `ResourceSource.Wire.check` and
`LLVM.Emission.check`. `LLVM.Emission.check` runs that check and then prints
the LLVM module of the program. A theorem about a route holds for the
requests that the kernel accepts through it. See
[The public checker route](../verification.md#the-public-checker-route).

## Pullback

The word has two meanings:

1. `pullback(…)` defines a [smooth map](#smooth-map) or a
   [morphism over a base](#morphism-over-a-base) by the image of each
   coordinate of its target, a polynomial in the coordinates of its source.
   See [Morphisms over a base](../affine-geometry.md#morphisms-over-a-base).
2. The pullback of a covector along a smooth map is the
   [cotangent pullback](#cotangent-pullback).

## Pullback mode

The word `saved` or `recomputed` of a `cotangent_pullback` binding. It says
where the [reverse pass](#reverse-pass) takes the points of the
[forward pass](#forward-pass) from. A `saved` pullback keeps them from one
forward pass, and a `recomputed` pullback evaluates them again. Both modes
give the same value. See
[Reverse-pass primitives](../language/smooth-declarations.md#reverse-pass-primitives)
and the [guide](../guide/smooth-geometry.md#the-forward-pass-and-the-reverse-pass).

## Quantity kind

A declaration `indexed quantity` of a [physical dimension](#physical-dimension),
such as `Length` or `Speed`. Quantity kinds are nominal: `Length` and
`Wavelength` have one dimension and are two kinds. A
[reading](#reading) gives each coordinate a quantity kind. See
[Base dimensions and quantity kinds](../language/physical-dimensions.md#base-dimensions-and-quantity-kinds).

## Rational point

A point of a [smooth affine object](#smooth-affine-object) `X` whose
coordinates are rational numbers: a [smooth map](#smooth-map) to `X` from a
0-dimensional smooth affine object. A primitive with the binding
`smooth_int_point` builds one from integers. See
[Smooth map primitives](../language/smooth-declarations.md#smooth-map-primitives)
and the [guide](../guide/smooth-geometry.md#objects-maps-and-points). For the points
of a presented affine object, see
[Morphism primitives](../affine-geometry.md#morphism-primitives).

## Reading

A declaration `indexed reading` that gives each coordinate of a
[smooth affine object](#smooth-affine-object) a
[quantity kind](#quantity-kind), such as a length for `x` and a time for
`t`. See [Readings](../language/physical-dimensions.md#readings) and the
[guide](../guide/frames-and-dimensions.md#a-chart-with-a-length-and-a-time).

## Recipient

The module that a grant, delegation or transfer names after `to`: the manifest
name of its package followed by its logical path. See
[Grants and delegations](../language/edit-authority.md#grants-and-delegations).

## Recorded text

A string literal at one of the four places that take one: the regime of a
[model](#model), the reference and the revision of a
[calibration](#calibration) and the fingerprint of a
[comparison](#comparison). It holds at most 256 bytes of printable ASCII
other than `\` and `"`, and no check reads its meaning. See
[Recorded texts](../language/physical-models.md#recorded-texts).

## Reexport

A `pub use` declaration, which makes a public declaration of another module
nameable through the current module. The declaration keeps its [owner](#owner), and
the reexport grants no edit authority. See [`use` declarations](../language/modules.md#use-declarations).

## Reference model

An independent Python program under `scripts/` with its own tests. It models
a construct or a certificate format that an issue proposes, or a component
that the compiler has; a kernel regression uses some models of the second
kind as an oracle. It is not a part of the compiler, and its results are not
compiler acceptance. See [Appendix C](reference-models.md).

## Region

The word has two meanings:

1. The region of a [grant](#grant) or [delegation](#delegation) is a list of
   [keys](#dispatch-key). An edit loan covers that region. See
   [Grants and delegations](../language/edit-authority.md#grants-and-delegations).
2. A storage region is a set of byte intervals in one allocation. Storage loans
   and layouts cover regions. See
   [Regions, overlap and alias evidence](../storage-ownership.md#regions-overlap-and-alias-evidence).

## Registry entry

The `PrimitiveDescriptor` value of one [primitive binding](#primitive-binding)
in the [primitive registry](#primitive-registry). It holds the binding's
[primitive shape](#primitive-shape), its validity contract as a `Prop` and as
a `Bool` with the proof that they agree, its
[logical](#logical-evaluator) and [erased evaluators](#erased-evaluator),
and its
[derivative rule](#derivative-rule). See
[Add an indexed primitive](../development/primitives.md).

## Relative family

A [family](#family) with the `relative` representation, such as `Over`. Its
application `Over<X, Y, S>` is the type of the
[morphisms over a base](#morphism-over-a-base) from `X` to `Y` over `S`. See
[The presented profile](../affine-geometry.md#the-presented-profile).

## Representation

The word after the marker in an `indexed implementation` declaration, such as
`affine_descriptor`: it says what an object of the implementation holds. The
word after `=` in an `indexed family` declaration, such as `point`, is the
representation of the family: it says which values the types of the family
have. See [Implementations](../indexed-source.md#implementations) and
[Families](../indexed-source.md#families).

## Represented scalar

One binary32 or binary64 floating-point number for `RR` or two of the
same width for `CC`. Its operators belong to a `float` block. A
[cell](#cell) holds a number of the same format in storage. See
[Represented scalar types](../language/types.md#represented-scalar-types) and the
[guide](../guide/values-and-functions.md#floating-point-numbers).

## Reserved name

An identifier that no declaration or binding may use, such as a built-in type
name, a built-in function name or a name that begins with `__vastitas_`. An
`indexed` declaration may use the names of the geometric core, such as `Point`.
Compare [strict keyword](#strict-keyword). See
[Reserved names](../language/lexical-structure.md#reserved-names).

## Residual

Saved data that a later pullback reads. In
[compiled reverse Core](#compiled-reverse-core), the residuals of a
[reverse site](#reverse-site) are its input point and its images before the
last map. The [forward Core](#forward-core) binds them as immutable Core
values. A saved site passes them, and the primal value, to its
[backward Core](#backward-core). A recomputing site passes the input point,
and the backward Core evaluates again the points that it reads. See
[Reverse residual retention and mutation](../storage-ownership.md#residual-retention).

## Resource diagnostic

A diagnostic for a rule on resource functions or on numerical statements. It
points to the statement that breaks the rule, and its notes name the calls
that lead to the statement and the bindings of its operands. See
[Diagnostics of resource programs](../storage/resource-programs.md#diagnostics).

## Resource function

A function declared with `resource fn`. Its body is a sequence of resource
statements followed by a pure `value { ... }` block. See
[Resource functions](../storage/resource-programs.md#resource-functions) and
the [guide](../guide/storage.md#resource-functions).

## Resource program

A program that declares a [resource function](#resource-function). See
[Resource programs](../storage/resource-programs.md).

## Result

The word has two meanings:

1. The expression at the end of a block, without a semicolon. The value of
   the block is the value of its result. See
   [Block expressions](../language/expressions.md#block-expressions).
2. A value of type `Result<T, E>`: one value of type `T`, or one error of
   type `E`. `Ok` and `Err` build one, and a `match` expression reads it.
   See [Result types](../language/types.md#result-types).

## Retained composition

An older checker entry of the kernel, or an internal adapter, that no command
reaches. Kernel regressions and oracle modules still call it. A theorem about
a retained composition says nothing about a program that the compiler accepts
today. See
[How to read this chapter](../verification.md#how-to-read-this-chapter).

## Reverse pass

The second part of a [cotangent pullback](#cotangent-pullback) along a
composite of [smooth maps](#smooth-map). It pulls the [seed](#seed) back
along each map, last map first, at the points of the
[forward pass](#forward-pass). The reverse pass over a [tape](#tape) reads
the points that the tape holds. Compare
[runtime reverse pass](#runtime-reverse-pass). See
[Reverse-pass primitives](../language/smooth-declarations.md#reverse-pass-primitives)
and the [guide](../guide/smooth-geometry.md#the-forward-pass-and-the-reverse-pass).

## Reverse pullback

A [cotangent pullback](#cotangent-pullback), named for its direction. It
carries a covector from the target of a smooth map back to its source, and
along a composite it visits the maps last map first, in a
[reverse pass](#reverse-pass). See the
[guide](../guide/smooth-geometry.md#pulling-a-covector-back).

## Reverse site

A call whose [derivative rule](#derivative-rule) is a reverse pass: a
[cotangent pullback](#cotangent-pullback) in either mode, a differential, or
the reverse pass of a [tape](#tape) that `linearize` builds. The kernel
replaces each reverse site whose maps it can read by
[compiled reverse Core](#compiled-reverse-core). Any other site stays a call
of the [runtime reverse pass](#runtime-reverse-pass). See
[Compiled reverse Core](../verification.md#compiled-reverse-core).

## Riemannian evidence

An `indexed evidence` declaration `riemannian(g)` for a metric `g` with Gram
matrix `G`. The kernel computes a factorization `G = L D Lᵀ`, where `L` is unit
lower triangular and every entry of the diagonal `D` is positive. It also
computes an inverse of `L`, and it checks every identity again. Only a
positive-definite Gram matrix has Riemannian evidence. It is the wrong kind of
evidence for `sharp`, which requires
[nondegenerate evidence](#nondegenerate-evidence). See
[Metric evidence](../language/smooth-declarations.md#metric-evidence) and the wire
[metric forms](../protocol.md#metric-forms).

## Role table

The requirements that a [primitive shape](#primitive-shape) places on the
operand types of one call, in a fixed order: the operands' families, then their
fixed indices, then the shape's relations. The table lists the families as soon
as each operand is of the expected kind, and the other requirements once the
operands have the shape's index pattern. Every requirement is part of the binding's contract. When a call of a
valid binding fails a listed requirement, the diagnostic names the first one;
otherwise it lists the operand types. See
[Closed primitive binding inventory](../internals/indexed-checker.md#closed-primitive-binding-inventory).

## Root manifest

The manifest that a command names with `--manifest-path`. See
[The package graph](../packages.md#the-package-graph).

## Root package

The package of the [root manifest](#root-manifest). Its root module holds the
entry point and the assembly of the program. See
[Manifest mode](../language/programs.md#manifest-mode).

## Run-time check

A check that an executable makes on values that the compiler does not know,
and whose failure stops the executable. Examples are an `expect` statement
and a condition on [extents](#extent). See
[Run-time checks](../language/guarantees.md#run-time-checks).

## Run-time diagnostic

The line that an executable writes to standard error when a
[run-time check](#run-time-check) fails. See
[Run-time diagnostics](../language/diagnostics.md#run-time-diagnostics).

## Runtime input

A module, header, object or archive used to build a native program.
The driver records the digests of the selected files in the executable. See
[The native build](../internals/driver.md#the-native-build).

## Runtime owner

The storage [owner](#owner) of an allocation that `runtime_allocate` creates,
whose size the program computes. Its loans are **runtime** loans. Every
other owner and loan is **static**. See
[Runtime extents](../storage/resource-programs.md#runtime-extents).

## Runtime reverse pass

The verified routine of the smooth runtime that runs a reverse pass over a
program value: `SmoothRuntime.pullback`, `backward`, `differential` and
`linearize`. [Backward Core](#backward-core) calls it for an
[opaque step](#opaque-step), and a [reverse site](#reverse-site) that the
compilation cannot read stays a call of it. See
[reverse-pass primitives](../language/smooth-declarations.md#reverse-pass-primitives).

## Scalar base

An `indexed implementation` with a `scalar_base` representation: the base of
a geometric setting with real or complex coefficients. A
[linear implementation](#linear-implementation) names a global of one. See
[Linear implementations](../linalg/maps-and-gemm.md#linear-implementations).

## Scalar type

One of the types `Nat`, `Int`, `Bool` and `Unit`. Dispatch uses only scalar
types. See [Scalar types](../language/types.md#scalar-types).

## Scale

A declaration `indexed scale` of a positive rational magnitude of a
[quantity kind](#quantity-kind), such as the length 3. The entries of a
[physical interpretation](#physical-interpretation) are products of powers
of scales. See [Scales](../language/physical-dimensions.md#scales) and the
[guide](../guide/frames-and-dimensions.md#scales-and-a-scaled-metric).

## Schema epoch

The one version of the [wire protocol](#wire-protocol) that the frontend
writes and the kernel accepts: protocol 10. A request of another version is
an error (`E_PROTOCOL`). The epoch names a schema, not a feature level: an
optional record of the request never selects a version. See
[Other versions](../protocol.md#other-versions).

## Scheme

`Scheme` classifies ordinary affine descriptor objects, and `CInfScheme`
classifies smooth descriptor objects. A descriptor object records only its
dimension. No implicit bridge connects the two settings. A `CInfScheme` object
is not a [smooth affine object](#smooth-affine-object). See
[Geometric types](../language/geometric-types.md) and the
[guide](../guide/indexed-geometry.md#objects-points-and-morphisms).

## Scratch

Storage that an operation uses for intermediate values, and that holds no
value of the program after the operation. See
[Destination passing, scratch and local mutation](../storage-ownership.md#destination-passing-scratch-and-local-mutation).

## Seal

The `seal` [event](#event) at the closing brace of `assemble`. Sealing a generic checks its final
set of methods: no ambiguity, a winner at every key of the callable domain,
and wins of contributed methods only inside the region of each grant. See
[Sealing](../language/edit-authority.md#sealing) and the
[guide](../guide/edit-authority.md#regions-and-the-seal).

## Seed

The covector that a [cotangent pullback](#cotangent-pullback) or a reverse pass
starts from. A seed must lie over the image of the point; any other seed gives
the [failure value](#failure-value). See
[reverse-pass primitives](../language/smooth-declarations.md#reverse-pass-primitives).

## Selector

The type that a method gives a parameter for dispatch: a concrete scalar type,
`Number`, `Any` or an abstract type. See
[Method declarations](../stage1a.md#method-declarations) and the
[guide](../guide/dispatch.md#selectors-and-capabilities).

## Separation claim

An `indexed separated` declaration: the checked statement that a
[glued object](#glued-object) of the Zariski site is separated. Its
**separation witness** `u -> w` gives the inverse coordinate `u` of the
first open as a polynomial `w` in the coordinates of both
[charts](#chart). A [manifold claim](#manifold-claim) has a witness of the
same form. See
[Separation claims](../language/gluing.md#separation-claims) and the
[guide](../guide/gluing.md#is-the-gluing-separated).

## Setting

The kind of a geometric object: the ordinary setting or the smooth setting.
The geometric core spells the two settings `Scheme` and `CInfScheme`, and
each has one coefficient [marker](#marker). A
[scalar base](#scalar-base) implementation spells them `scheme` and `smooth`.
See [Scheme](#scheme),
[Settings and markers](../language/geometric-types.md#settings-and-markers)
and
[Linear implementations](../linalg/maps-and-gemm.md#linear-implementations).

## Signature probe

A typed placeholder result that an abstract function parameter supplies during
the signature-probe pass. That pass checks every definition, including unused
higher-order functions and lambdas. A separate pass specializes executable
calls, and signature probes never enter it or the generated code. See
[Function specialization](../internals/checking-pipeline.md#function-specialization).

## Site

The kind of open subset along which a [glued object](#glued-object) is
glued and by which a [cover](#cover) covers. The implementation of a
declaration chooses it. In the **Zariski site** the objects are presented
affine objects and the opens their [principal opens](#principal-open). In
the **smooth site** the objects are smooth affine objects and the opens
their [smooth opens](#smooth-open). No declaration converts between them.
See [Sites](../language/gluing.md#sites).

## Smooth affine object

An object declared as `Affine(n)[c₁, …, cₙ]` under an implementation with the
`smooth_affine` representation. It stands for the smooth real affine space
ℝⁿ with the named coordinates. Each declaration is an object of its own: two
declarations with the same dimension and coordinates are two objects. A
smooth affine object is distinct from a descriptor object, such as a
`CInfScheme` object, and from a presented affine object. See
[Smooth affine objects](../language/smooth-declarations.md#smooth-affine-objects) and the wire
[smooth forms](../protocol.md#smooth-forms).

## Smooth map

A value of a family with the `smooth` representation, such as
`Smooth<X, Y>`, between two [smooth affine objects](#smooth-affine-object). It
is a polynomial map with exact rational coefficients. A declared smooth map
gives each target coordinate as a polynomial in the source coordinates.
`compose` builds a program from smooth maps and does not expand it. See
[Smooth maps](../language/smooth-declarations.md#smooth-maps) and the wire
[smooth forms](../protocol.md#smooth-forms).

## Smooth metric

A constant symmetric bilinear form on a
[smooth affine object](#smooth-affine-object), which an `indexed metric`
declaration declares at a [metric form](#metric-form) with its
[Gram matrix](#gram-matrix). The chapters on smooth geometry call it a
metric. `flat` and `sharp` name their metric, and no operation selects one by
default. It is distinct from the [metric](#metric) of a numerical space. See
[Metrics](../language/smooth-declarations.md#metrics) and the
[guide](../guide/smooth-geometry.md#metrics-and-gradients).

## Smooth open

The declaration `localize(X, f) inverse u` under a `smooth_affine`
implementation: the open subset of the smooth affine object `X` on which the
polynomial `f` is not zero, with `u = 1/f`. It is an open of a gluing or a
cover, and nothing else. See
[Smooth opens](../language/gluing.md#smooth-opens) and the
[guide](../guide/gluing.md#the-real-projective-line).

## Source

The object `X` of a morphism type `Morphism<X, Y>`. Compare
[target](#target). See [Geometric types](../language/geometric-types.md).

## Source limit

A [limit](#limit) on the text and the files of a program, such as the nesting
of expressions. The other limits bound the program that the checker builds.
See [Source limits and limits of the checked program](../language/limits.md#source-limits-and-limits-of-the-checked-program).

## Space

A linear space declared with `space` in a resource function. Each `space`
declaration makes a fresh nominal space, so two spaces of dimension 2 are
different spaces. See
[Spaces and bases](../linalg/maps-and-gemm.md#spaces-and-bases) and the
[guide](../guide/numerical.md#spaces-bases-and-maps).

## Span

The position of one node of a wire request: a start and an end as byte
offsets, a line and a column. A span holds no path. The driver finds the
file of a span by its start offset. See
[Reading inputs](../internals/driver.md#reading-inputs).

## Specialization

The compilation step that erases function values. The compiler checks each
lambda and each [higher-order function](#higher-order-function) on its own
and for the function values that the program passes to it. Each check is a
[specialized instance](#specialized-instance), and their number has a limit
that [Appendix D](limits.md) gives. See
[Specialization](../stage1b.md#specialization), the
[guide](../guide/function-values.md#specialization) and
[Function specialization](../internals/checking-pipeline.md#function-specialization).

## Specialized instance

One check of a lambda or of a
[higher-order function](#higher-order-function): one on its own, and one for
each combination of function values that the program passes to it. See
[Specialization](../stage1b.md#specialization).

## Specification

A TOML file under `docs/spec/`, other than the
[assumption registry](#assumption-registry), that records the properties of one
module or construct, apart from its code. Each file generates a chapter of the
book. See [Specifications](../specifications.md).

## Specification environment

The Lean environment in which a [statement pin](#statement-pin) resolves: the
oracle environment, for theorems under `VastitasOracle` and kernel definitions
under `VastitasKernel`, or the bridge environment, for theorems under
`VastitasBridge`. Proved (oracle) and Proved (bridge) name it. It is distinct
from the kernel's checked declaration environment. See
[Claim statuses](../specifications.md#claim-statuses).

## Specification resolver

The check `scripts/spec_resolve.lean`. It imports the modules that a statement
pins file lists and checks each pinned name's module, kind, axioms and
statement hash. See [What the checks verify](../specifications.md#what-the-checks-verify).

## Spectral invariant

A smooth map from a smooth affine object to a line that a morphism
declaration defines with `trace_power(H, k)`, the trace of the k-th power of
an [endomorphism field](#endomorphism-field), or with
`char_coefficient(S, i)`, a coefficient of the characteristic polynomial of
a [spectral pair](#spectral-pair). Its differential and its reverse pass are
those of every [smooth map](#smooth-map). See
[Spectral invariants](../language/spectral-observations.md#spectral-invariants).

## Spectral pair

The characteristic scheme of an [endomorphism field](#endomorphism-field) H,
the spectrum of A[t]/(χ) for χ = det(tI − H), together with the
[free module](#free-module) of H on which t acts as H, declared with
`indexed spectrum` and `eigen(H, t)`. The kernel computes χ and the adjugate
of tI − H and checks them. It is never replaced by the reduced spectrum. See
[Spectral pairs](../language/spectral-observations.md#spectral-pairs).

## Stage

A numbered milestone of the development roadmap. Stage 1 is the finite
compiler, and Stage 2 is finite affine geometry over QQ. See
[Historical Stages 2–7](../guide/historical-roadmap.md).

## Staging file

A file beside the final place of the output of `vastitas build`. The driver
copies the executable to it and then renames it onto that place. See
[Output files](../internals/driver.md#output-files).

## Stale

Said of a [comparison](#comparison) whose recorded
[fingerprint](#fingerprint) is not the current fingerprint of its
calibration: the calibration changed after the comparison was recorded. A
stale comparison is an error (`E_STALE`) that names the current
fingerprint. See [Comparisons](../language/physical-models.md#comparisons) and the
[guide](../guide/physical-models.md#when-the-calibration-changes).

## Standard library

The package in the directory `stdlib` of the repository. It is written in
Vastitas, and the compiler checks it like every other package. A program
names it as a dependency, by convention under the alias `std`, or names its
arithmetic files with `--lib`. See the [guide](../guide/stdlib.md) and its
[README](https://github.com/MGYamada/Vastitas/blob/main/stdlib/README.md).

## Statement

The word has two meanings:

1. A statement of a block is a `let` or an `unpack` statement. It binds
   names for the rest of the block. See
   [Statements](../language/statements.md).
2. A resource statement is a statement of the body of a
   [resource function](#resource-function), such as `allocate`, `borrow` or
   `call`. The numerical statements, such as `gemm`, are resource statements
   too. See
   [Resource statements](../storage/resource-programs.md#resource-statements).

## Statement pin

The recorded defining module and kind of a theorem or kernel definition that a
[claim](#claim) cites and, for a theorem, the hash of its statement. A changed
statement fails the [specification resolver](#specification-resolver) until
someone reviews the change and regenerates the pin. See
[Statement pins](../specifications.md#statement-pins).

## Static owner

A storage [owner](#owner) whose allocation has a size that the source fixes:
every owner that is no [runtime owner](#runtime-owner). Its loans are static
loans. See
[Runtime extents](../storage/resource-programs.md#runtime-extents).

## Static target

The one function definition that a call of a function value resolves to after
the compiler substitutes the function arguments. See
[Static targets](../stage1b.md#static-targets).

## Status words

Implemented, Tested, Proved and Planned: the four kinds of statement that the
book keeps apart. The [Introduction](../index.md#what-exists-today) defines
them. A [claim](#claim) has one of the six
[claim statuses](../specifications.md#claim-statuses) instead.

## Storage loan

Temporary access to one [view](#view) of the allocation of a storage
[owner](#owner). `borrow` creates a `read`, `write` or `read_write` loan, and
`release` ends it. Loans whose views may overlap must all be read loans,
apart from a loan and its [children](#child). A
storage loan grants no edit authority; compare [edit loan](#edit-loan). See
[Storage types](../storage/resource-programs.md#storage-types) and
[Ownership and explicit transitions](../storage-ownership.md#ownership-and-explicit-transitions).

## Storage runtime

The component of the [generated runtime](../internals/driver.md#the-generated-runtime)
that manages arenas, views and transfers. The driver links it for a resource
entry with operations on allocations or run-time extents. Its checks report the
[run-time diagnostics](#run-time-diagnostic) with the prefix `E_NATIVE_`. See
[What `check` and `build` start](../guide/cli.md#what-check-and-build-start).

## Strict keyword

A word with a fixed meaning that is never an identifier, such as `fn`, `let`
or `if`. Other words, such as `pub`, act as keywords only where a construct
spells them. See [Keywords](../language/lexical-structure.md#keywords).

## String

A value of type `String`: a finite sequence of Unicode scalar values, which
a program holds as the bytes of its UTF-8 encoding. A
[string literal](#string-literal) gives one, `==` and `!=` compare two, and
three methods give the number of its bytes, the number of its scalars and
whether a byte offset begins a scalar or ends the string. See
[The string type](../language/types.md#the-string-type).

## String literal

Text between double quotes. It is a token. As an expression it is a
[string](#string), an output macro takes one as its format, and a
[recorded text](#recorded-text) is one. See
[Other literals](../language/lexical-structure.md#other-literals) and
[String expressions](../language/expressions.md#string-expressions).

## Structure map

The morphism from a [presented affine object](#presented-affine-object) to
its base. `by(…)` in the declaration gives the image of each coordinate of
the base. See
[Presented affine objects](../affine-geometry.md#presented-affine-objects)
and the [guide](../guide/affine-geometry.md#objects-over-a-base).

## Subject

The expression after `match` whose value the arms read. See
[`match` expressions](../language/expressions.md#match-expressions).

## Tangent family

A family with the `tangent` representation, such as `Tangent` of the
standard library. Its values are vectors at the rational points of a
[smooth affine object](#smooth-affine-object). See
[Fiber primitives](../language/smooth-declarations.md#fiber-primitives).

## Tangent or cotangent fiber

A value of a family with the `tangent` or `cotangent` representation, such as
`Tangent<X>` or `Cotangent<X>`. It is a vector or covector at a rational point
of the [smooth affine object](#smooth-affine-object) `X`. Its components are
given in the coordinate frame or coframe. It may also be the
[failure value](#failure-value). It is unrelated to a
[fiber product](#fiber-product). See
[Fiber primitives](../language/smooth-declarations.md#fiber-primitives) and the wire
[smooth forms](../protocol.md#smooth-forms).

## Tape

A value of a family with the `tape` representation, such as `Tape<X, Y>`: the
forward values that one evaluation of a [smooth map](#smooth-map) saves at a
point. Only `linearize` builds a tape; a tape has no source or wire form.
`cotangent_backward` runs the reverse pass over a tape. It returns the
[failure value](#failure-value) for a covector that does not lie over the
image that the tape holds. See [Reverse-pass primitives](../language/smooth-declarations.md#reverse-pass-primitives) and the wire
[smooth forms](../protocol.md#smooth-forms).

## Target

The object `X` of a point type `Point<X, S>`, which the point lies on, or the
object `Y` of a morphism type `Morphism<X, Y>`, whose source is `X`. Compare
[test object](#test-object). See [Geometric types](../language/geometric-types.md).

## Tensor

A [view](#view) of storage presented as an array with one to three ordered
axes, each indexed by a [basis](#basis). `tensor` declares one. See
[Tensors](../linalg/networks-and-packing.md#tensors).

## Test object

The second index `S` of a point type `Point<X, S>`: the point is a point of
its target `X` with values in `S`. The test object of `origin(X)` is the
[base object](#base-object). See
[Geometric types](../language/geometric-types.md).

## Totality lemma

The oracle lemma of one [primitive binding](#primitive-binding) that proves
that an accepted call on typed operand values evaluates to a value of the
checked result type. The binding's soundness instance builds on it. See
[Add an indexed primitive](../development/primitives.md#5-the-local-proofs).

## Transfer

A `transfer` declaration names an operation that permanently moves edit
authority over a generic to a recipient module. An assembly performs the
transfer. The generic keeps its [owner](#owner); only its current owner
changes. See
[Transfers](../language/edit-authority.md#transfers).

## Transformed map

The dual, the conjugate or the adjoint of a
[numerical map](#numerical-map), declared with `map`. It reads the cells of
that map transposed or conjugated and copies nothing. See
[Transformed maps](../linalg/transforms-and-metrics.md#transformed-maps).

## Transition

The [map array](#map-array) that changes from one [frame](#frame) of an
object to another at a point. It sends the array of a vector in the first
frame to its array in the second. `frame_transition` gives it. The map
between the opens of a glued object is a
[chart transition](#chart-transition). See
[Map arrays and transitions](../language/frames.md#map-arrays-and-transitions) and the
[guide](../guide/frames-and-dimensions.md#changing-frames).

## Transition average

The sum Σₖ Pₖ[j, i]² over the [eigenprojectors](#eigenprojector) of a
symmetric field on the chart of a [branch](#branch), from one basis vector
to another, declared with a closed form `ratio(N, D)` that the kernel checks
against the trace form of the branch. See
[Transition averages](../language/spectral-observations.md#transition-averages)
and the [guide](../guide/physical-models.md#the-field-and-its-average).

## Type

What every expression, parameter and binding has, and what decides where a
value may stand. The checker infers the types of expressions, and parameters
and results declare theirs. See [Types](../language/types.md),
[Geometric types](../language/geometric-types.md) and
[Storage types](../storage/resource-programs.md#storage-types).

## Unit certificate

The identity D·Q = gᵐ that the kernel checks for the denominator D of a
[transition average](#transition-average), with the localization g of its
branch: it makes D nonzero on the chart D(g). See
[Transition averages](../language/spectral-observations.md#transition-averages).

## Vector

The word has two meanings:

1. A [view](#view) of storage presented as the column of coordinates of a
   vector of a [space](#space) in a [basis](#basis). `vector` declares one.
   See [Vectors](../linalg/transforms-and-metrics.md#vectors).
2. A value of type `Vec<Int>`: a finite sequence of integers, its
   [items](#item). It is a pure value, and it names no storage. See
   [Vector types](../language/types.md#vector-types).

## Verdict

`consistent` or `inconsistent`: whether every point of a [dataset](#dataset)
agrees with the prediction of its model within its uncertainties and the
[coverage factor](#coverage-factor). A [comparison](#comparison) records it,
and the kernel computes it again. See [Comparisons](../language/physical-models.md#comparisons).

## View

A rectangle of [cells](#cell) of an allocation, which a [layout](#layout)
describes. A [storage loan](#storage-loan) gives access to one view, such as
`output` in `borrow output = write(data, layout(...));`. See
[Storage types](../storage/resource-programs.md#storage-types) and the
[guide](../guide/storage.md#resource-functions). A view of a
[morphism over a base](#morphism-over-a-base) is a different thing: the same
morphism over an object further along the base chain. See
[Morphism primitives](../affine-geometry.md#morphism-primitives).

## Whitespace

A character with the Unicode `White_Space` property that is not a
[line separator](#line-separator). Whitespace separates tokens and has no
other meaning. See [Source text](../language/lexical-structure.md#source-text).

## Winner

The method that dispatch selects at a key: the one applicable method that no
other applicable method is more specific than. See
[Selection](../stage1a.md#selection).

## Wire form

The JSON record that stands for one declaration or form in a request of the
[wire protocol](#wire-protocol). The wire form of a [primitive](#primitive)
is an `op` and the named fields of its [primitive family](#primitive-family),
in wire order. See
[Add an indexed primitive](../development/primitives.md#one-family-derived-wire-form).

## Wire protocol

The versioned JSON request that the frontend sends to the kernel, and the
kernel's response. Each request carries the protocol version, the one
[schema epoch](#schema-epoch) that the frontend and the kernel of one build
share. See [The wire protocol](../protocol.md).

## Witness

The object that an [existential package](#existential-package) hides. See
[Existential packages](../indexed-source.md#existential-packages).

## Witness type

The object type `Object<D, K>` of a [case](#case) `case(D, K)` of an
`indexed package` declaration. The witness of an existential package of that
case has an object type that lies within it, and the witness that `unpack`
binds has the witness type. See
[Existential packages](../indexed-source.md#existential-packages).

## Work budget

A [limit](#limit) on the units of work of one check. It counts units that the
checker defines, not time. See
[Kinds of limits](../language/limits.md#kinds-of-limits).
