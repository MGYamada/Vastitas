# The indexed checker

This chapter describes how the compiler checks
[indexed declarations](../indexed-source.md) and the programs that use them.
It covers the declaration environment and the stages that elaborate types,
function bodies, finite dispatch and edit authority over one input. It covers
the existential package and primitive contracts, the audited Core and its code
generation, the geometry compatibility export and the compatibility profile of
the legacy geometry. It records the proofs and the regressions of each part. The
rules of the language are in the Reference chapter
[Indexed declarations](../indexed-source.md).
[Checking pipeline](checking-pipeline.md) describes the checks of generics and
function values that this checker composes, and
[Verification boundaries](../verification.md) states what is proved.

## The public path

The wire protocol carries indexed declarations and typed existential payloads
in the modules of a package request. The frontend serializes unresolved references; the kernel composes declaration validation,
actual edit-authority assembly, finite dispatch, independent Fn specialization
and both Core audits on that same input. See [the foundation](#indexed-declaration-foundation)
for the internal contracts and [protocol](../protocol.md) for the wire format.

The [geometry stdlib](https://github.com/MGYamada/Vastitas/blob/main/stdlib/src/geometry/README.md) exposes `std::geometry::scheme`
and `std::geometry::smooth` through `stdlib`, declaring the finite ordinary/smooth
affine profile through this path. An explicit checked `geometry_compat` library
export maps legacy syntax to those same declarations. The
[migration acceptance map](#finite-geometry-migration-acceptance) separates
finite compatibility from broader source/native proof limits. A flat program,
with or without explicit `--lib`, keeps its geometry syntax: its request
carries `legacy_geometry`, and the kernel checks it with this same common
checker and a separately validated closed compatibility declaration package
([The compatibility profile](#the-compatibility-profile)).
[Resource functions](../storage/resource-programs.md#resource-functions) and
[numerical declaration profiles](../linalg/maps-and-gemm.md#linear-implementations) compose with this same
checker. Public numerical maps are available inside resource functions
([numerical values](../linalg/maps-and-gemm.md#maps)); general public
numerical arrays and Fast like C performance acceptance remain pending.

## Legacy geometry syntax in packages

The geometry library manifest exports unresolved role paths under `geometry_compat`
(see [wire schema](../protocol.md#indexed-declarations-and-rich-package-bodies)).
Lean resolves them in the provider’s root scope, checks the complete declaration
environment and validates each role. This is an explicit syntax facade, including
intentional access to the provider’s own declarations; it grants no edit authority.
The two settings require distinct markers, actual global base objects, compatible
finite affine implementations, exact origin/identity/dimension contracts, shared
Point/Morphism families with exactly the same-base constraint, and the matching
single-point existential cases. Names and equal dimensions grant no compatibility.

Exactly one export enables the original `Scheme`/`CInfScheme`, Point/Morphism/
Pointed annotations, old pack and unqualified geometry calls in the entire
closure. The old `unpack` with `scheme` and `point` needs no export. Explicit indexed syntax and old syntax then use the same canonical IDs.
The checker resolves a coefficient path to a marker, following a module's
public `Coeff` export where applicable. It matches the canonical declaration
against the profile and translates `Base(K)` to the corresponding exported
base object; a bare coefficient marker is rejected as an object index. Local Fn bindings
and declared names are resolved first; only an unresolved unqualified builtin
spelling falls back, never a private-name rejection. Both forms emit the same
checked primitives. Legacy annotation references still participate in capture
checks, and both syntax forms retain independent unused-body and Core audits.

All exports are audited. With zero or multiple exports, qualified indexed syntax
continues to work and legacy syntax fails with the exact-one-export diagnostic.
This supports independent copies without collapsing nominal package identities.
Profile resolution has no generated runtime operation. The returned Core has
typed total evaluation and finite primitive result compatibility; full source
operational correspondence, native equivalence and C performance measurements
are separate unproved or unmeasured claims. A request with `legacy_geometry`
uses the profile of [The compatibility profile](#the-compatibility-profile).

## Composition and limits

The ordinary import/visibility/shadowing rules apply. A declaration does not grant
edit authority over another module's methods, memberships or contracts. The
checker uses the full assembly checks, including omitted empty root assemblies,
unapplied contribution body checking, nested loans and permanent transfer.

Indexed values can occur in ordinary data signatures and method bodies. Finite
dispatch still uses only the existing scalar/abstract selectors and capabilities;
all applicable bodies, including nonwinners and out-of-domain keys, are checked.
Fn signatures can contain scalars, finite Hom fibers and nested Fn types. Independent lambdas
cannot capture values or object names appearing in indexed annotations.
Separate signature probes audit unused bodies and cannot enter executable targets.

No indexed array allocation, storage loan, linear-algebra operation, affine
map construction or general recursive function is introduced here. Presented
affine objects and their maps arrive later, through the separate Stage 2
profile in [affine geometry](../affine-geometry.md). Source and
type depth bounds, 4096 specialization/key limits, arbitrary-precision integers
and nominal identity checks remain in force.

## Acceptance and proof scope

`ResourceSource.Wire.CheckedInput` retains the exact decoded JSON and the
result of `Indexed.AuthoritySource.checkProgram` on its pure program.
`IndexedAuthority.both_passes` gives both typed Core passes, dependency order
and main validity of that result, and `IndexedAuthority.authority_trace` and
`final_footprints` its returned loans and final winning footprints. Native
code generation receives the actual executable Core certificate and
independently rechecks that Core at its boundary.

`IndexedProgramSafety` proves typed total evaluation, including dependent
calls and unpack bodies, for an actual checked Core module.
`ResourceSource.pure_entry_functions_total` and `pure_entry_main_total` expose
that theorem for the executable module of an accepted request, and prove
finite Int-valued main evaluation. This does not
prove whole-source rewriting correspondence, equality with the retained legacy
evaluator or native code-generation correctness. None of these proofs establishes the [Fast like C](../storage-ownership.md)
performance goal.

## Indexed declaration foundation

`VastitasKernel.Indexed` supplies the finite declaration environment and
independent indexed audits used by the public route, which checks decoded
source, never an already accepted legacy Core. The wire protocol exposes
unresolved declarations and rich source bodies through the full authority
composition; see [source syntax](../indexed-source.md). The [geometry stdlib package](https://github.com/MGYamada/Vastitas/blob/main/stdlib/src/geometry/README.md)
supplies the finite affine declarations and an explicit checked compatibility
export for legacy syntax. Typed total evaluation covers the exact
returned Core. [Migration acceptance](#finite-geometry-migration-acceptance) maps the migration issues to
implementation, proofs and regressions, including finite primitive compatibility
and the limits of the source/native guarantees.
The compatibility profile is described below.

### Identity and declarations

`Identity.lean` contains the existing package, logical-module and declaration
owner records. Both the existing namespace checker and indexed declarations use
these exact types. Import aliases, file basenames and displayed type names do
not replace this identity.

An environment contains uniquely identified coefficient markers, finite
implementations, classifications, canonical object declarations and families.
An implementation records its marker and finite backend representation. A
classification explicitly lists its complete finite domain and its parents.
Every member must be an implementation; a child's domain must be contained in
each parent's domain. Topological ranks are reconstructed with a bounded,
memoized pass, then independently checked for strict descent on every parent
edge. No rank, inferred membership or checked flag comes from a frontend.

The current foundation permits 4,096 declarations, 64 implementations in a
classification and 16 parameters in a family. Classifications have nonempty
explicit domains. A classification may contain implementations over different
markers: an `ObjectType` selects both a domain and a marker, and its admitted
implementations are the nonempty intersection. Classification and coefficient
base are therefore separate, even in the initial single-base geometry profile.

The environment also holds the declarations of the geometric profiles:
presented and smooth affine objects, metrics and their evidence, frames, and
the base dimensions, quantities, readings, scales and physical metrics of
`nature::dimension`. `Indexed.lean` holds the data model of the environment
and its views, the functions through which every check reads it, such as
`frameData?`, `frameObject?`, `quantityDimension?`, `readingData?` and
`familyRepresentation`. It holds no validity rule.
`IndexedValidity.lean` holds the validity of one entry and of the whole
environment: `Entry.Valid` and its executable check `validEntry`,
`Environment.Valid` and `validEnvironment`, the metric checks, and the checked
records `CheckedEnvironment` and `CheckedApplication`. For a frame,
`Entry.Valid` calls `FrameDeclarations.checkFrame`; for each declaration of
`nature::dimension` it calls the check of `NatureDimension` for that kind.
Those checks read the environment through the views of `Indexed`, so
`IndexedValidity` imports them and they import `Indexed`. The compiled audit
checks equal evidence declarations once; the kernel theorem
`validEnvironment_eq_once`, with the attribute `csimp`, proves that it
computes `validEnvironment`. Both audits and `Indexed.Core.validDeclarations`
check that declaration IDs are distinct with `Namespace.distinctIds` from
`OrderedDistinct.lean`. It sorts the IDs field by field with a merge sort
whose recursion is structural or bounded by fuel, and requires each ID to be
below the next, so it makes O(n log n) comparisons, and the Lean kernel
evaluates it. The hash-set check `Finite.distinct` is linear, but the kernel
cannot evaluate hashes. Comparing every pair made the check of 4,096
declarations the largest cost of `vastitas check`.

Implementation capability records contain the closed `origin` and
`dimension` tags for the finite affine descriptor representation; the source
spells the second `dim`. They are
explicit per implementation; classification or inheritance does not fill them
in. These records alone are not mathematical evidence or operation acceptance.
The closed primitive binding checker is described below. Executable source/
term use of these records is checked by the Core below. The declaration namespace
resolver uses actual package visibility and ownership. Public source acceptance
composes it with scalar membership/edit audits and complete term elaboration.

### Unresolved declaration input and namespace audit

`IndexedSource` and `IndexedSourceChecker` accept an internal unresolved
declaration program. Each declaration has a name, body, visibility and span; its
canonical owner is reconstructed from the enclosing package ID and logical
module. References contain paths, never frontend-selected owners or checked
flags. Package modules retain the existing function/generic/edit declarations,
imports and package graph in a shared namespace.

The backend builds its indexes once for resolution, then uses the existing
bounded `Namespace.resolve` and `Namespace.validate`. Dependency aliases and
public re-exports retain original declaration IDs. Private declarations and
private re-exports remain inaccessible, children obtain no parent identity, and
cross-category duplicate names or import/dependency collisions are rejected.
Compatibility spellings such as `Scheme`, `Point` or `origin` are permitted only
for real indexed declarations and their aliases; the spelling does not select
their role or representation. Scalar types, `Fn`, `Pair` and language keywords
remain reserved.

All declarations, including unused dependency declarations, resolve to the
actual `Indexed.Core.Declarations` tables. Complete finite domain, index sort,
arity, package and closed primitive contracts then undergo the existing Core
declaration audit. The checked record retains the exact lowering equation,
original owner sequence, namespace validation and an independently re-resolved
reference ledger. `VastitasOracle.IndexedSource` proves that every output ID
comes from an actual enclosing input declaration, every recorded reference
resolves to its exact canonical target, and the same output environment has
valid package and primitive contracts.

When the Core audit rejects a declaration, the checker reports the first
declaration that fails its own check, at that declaration. `implementationRule`
and the functions of `IndexedDeclarationRules` name the rule that it breaks,
following the conjuncts of `Entry.Valid`, `NamedPackage.Valid` and the
registry entry of a binding. They are presentation only: they run after the
audit has rejected and never decide acceptance. A rule that they do not find
keeps a general message. The size limits of a classification, a family and a
package declaration are `E_LIMIT`, every other rule `E_TYPE`.

Some declarations carry data that the kernel computes once their objects are
known. `resolveBody` resolves every path of a declaration and leaves that
data as a placeholder. `lower` then runs the stage passes in this order:
`elaborateAffine`, `elaborateSmooth`, `elaborateMetrics`, `elaborateFrames`,
`elaborateNature` and `elaborateRelative`. Each pass reports its rejections
at the declaration, and the declaration audit checks every stored
declaration again afterwards.

- `elaborateFrames` (`IndexedFrameSource.lean`) expands the columns of each
  frame in the coordinates of its object, within one `algebraWork` budget per
  frame. For a constant frame it checks the entry and matrix bounds of a Gram
  matrix and computes the inverse with `SmoothDeclarations.invert?`; a
  constant frame that declares an inverse is rejected. For a frame polynomial
  in the point it checks the declared inverse as an identity of canonical
  polynomials. It ends with `FrameDeclarations.checkMatrices`, the check that
  the audit repeats. It then gives every frame binding the frames it names,
  their objects, matrices and inverses, and the variance of an encoding or a
  decoding from its fiber family (`elaborateFrameBindings`). A transition
  between frames of two objects is `E_ENDPOINT`; the other rejections are
  `E_FRAME`, the bounds `E_LIMIT`, and an unknown coordinate or a zero
  denominator `E_AFFINE_COORDINATE`.
- `elaborateNature` (`IndexedNatureSource.lean`) elaborates base dimensions,
  quantities, readings and scales first, and then the physical metrics, which
  read them. It puts the quantities of a reading and the scales of a
  normalized metric in coordinate order, evaluates every magnitude and
  coefficient, and checks each physical metric as the audit does. Its
  rejections are `E_DIMENSION`, and its bounds `E_LIMIT`. A program without
  declarations of `nature::dimension` passes through it unchanged.

`IndexedSourceRegression` adds 42 cases, including non-geometric token/package
contracts, coefficient-versus-object errors, whole-domain capability loss,
order/alias invariance, private access, forged reference ledgers, the
messages of rejected declarations and both sides of the four size limits. A sixth
standalone native fixture takes the resolved declaration environment through
actual Core checking/code generation and returns `7`.

This certificate accepts declarations only. It does not check function bodies,
finite dispatch or edit assemblies, and it is not a public entry point.
Parsing, the wire decoder and the full scalar/function/authority composition
are connected by `ResourceSource.Wire.check`; the separate internal data-body
adapter is described below. The internal regression
constructs Core terms directly; it is not a `.vast` source migration test.

#### Dependent type annotations

`IndexedSourceTypes` elaborates internal data-type annotations against that
same declaration certificate. Inputs distinguish pure types, an explicit
object domain/coefficient pair, and a named family/package application. The
declared parameter contract determines whether each argument is an object,
domain, marker or natural literal. A local object name uses the exact reference
in its supplied Core binding; a qualified name uses the real namespace resolver
and must designate an appropriate declaration. Coefficient markers cannot be
used as global test objects. Package applications retain their explicit domain
and marker case, and natural indices cannot be runtime variables.

The type certificate retains the exact input, scope, context and lowering
equation. The checker validates supplied binding annotations, bans shadowing,
duplicate names/symbols and invented module scopes, re-resolves all declaration
references, and independently audits the resulting Core type and its scope.
The oracle proves deterministic output for the same inputs, exact local-index
selection from the binding, and that every local index in the result occurs in
an actual input binding. This includes empty-runtime token families. These
statements do not establish execution or freshness of arbitrary supplied
contexts; a complete term checker must derive those contexts from actual code.

Thirty-five regression cases cover wrong sorts/arity/endpoints, alias identity,
nominally different openings, malformed contexts and dependent Core calls. The
seventh native fixture uses an elaborated dependent parameter/result type in a
checked function and call and returns `13`. It still assembles Core terms
directly. Those individual annotation tests do not replace the public
composition of scalar dispatch, Fn and authority checks described in
[the public path](#the-public-path).

#### Data-function bodies

The body elaborator of the Fn compiler (`IndexedFunctionState.lean`,
`IndexedFunctionBodies.lean`, with the elaboration state and primitive
emission of `IndexedSourceBodies.lean`) elaborates unresolved data-function
ASTs, including dependent parameters/calls, scalar and Pair operations,
branches, declared primitives, explicit package construction, and unpacking of
all ordered fields. Parameter, let and unpack contexts are derived from the
actual bodies. Imports and primitive calls resolve through the real namespace
index; primitive spelling and expected result types never select
implementations. Fresh object identities, scoped openings and exact call
substitutions pass through the common Core typing and freshness audit. Both
branches and every function in every package are checked, including unused
bodies. Integer literal hints remain symmetric, Pair operands infer
independently, and Nat-to-Int conversion remains explicit.

`IndexedSourceBodyRegression` runs internal data-function ASTs through
`FunctionSource.Compiler.checkProgram`. Its cases include private/re-exported
functions, unused dependency bodies, constant branches with distinct
identities, non-geometric token indices, object-return generativity, aliases,
repeated unpacking, multiple heterogeneous fields, repacking, the explained
endpoint rejections of primitive calls and duplicated Core functions. The standalone
native fixtures `function_bodies`, `function_scalars` and `function_fields`
start with these unresolved source AST bodies and return `2`, a large
arbitrary-precision integer, and `3`; executables import only IndexedRuntime.
These are internal AST tests, not Rust-parsed `.vast` fixtures.

The adapter explicitly rejects old function bodies, generic/method/abstract
metadata and edit/authority envelopes whose checks it cannot yet compose.
It has no Fn expressions or specialization; the separate adapter below extends
the internal syntax. The later adapters below compose finite dispatch and
authority and are used by the public route. The later program theorem establishes Core evaluation; native refinement remains unproved.

#### Internal independent functions and static specialization

`IndexedFunctionSource` adds an internal source AST for named function values,
independent lambdas, invocation and recursive `Fn` signatures. Data annotations
reuse the same indexed declarations, exact namespace resolver and dependent Core.
Higher-order signatures contain only Nat/Int/Bool/Unit and recursive Fn types;
Pair and indexed types remain available in direct data calls and local bodies.
An overloaded family name denotes a static reference to its owner in the
current assembly. A local binding keeps that reference across calls at
different admitted keys. A parameter, return or annotation of type `Fn`
chooses one method from the parameter types and then checks the return
type. An unselected family is never a value in the runtime Core.

The backend reconstructs source IDs and lifted lambda IDs from the enclosing
package/module and traversal, independently audits their provenance, and rejects
frontend-supplied lifted references. The lambda scope audit traverses indexed
annotations and every ordered package field as well as expressions. Capturing
outer data or Fn bindings and shadowing enclosing bindings remain invalid.
Signature preparation preserves every original and lifted definition identity.

`IndexedFunctionCompiler` uses separate states for signature-probe and executable
specialization. The audit pass checks every definition, including unused
higher-order functions and lambdas; coverage is independently rechecked. Probes
are scalar/Fn signature placeholders and never executable targets. Concrete
specializations preserve exact Fn signatures; differing function targets across
branches are rejected without constant folding. There are at most 4,096 higher-
order/lambda instances in each pass. Ordinary dependency traversal uses a bounded
worklist separate from body fuel and rejects recursion after specialization.

Each executable instance records its original definition, static target tuple,
canonical owner and complete data signature. Calls preserve argument evaluation
order and evaluate every argument once, including erased Fn arguments. Private
functions may be intentionally returned by public functions, but direct access
still requires namespace visibility. Entry validity is checked before erasing Fn
parameters, so a malformed source `main` cannot become a valid scalar entrypoint.
Both passes undergo independent common-Core typing, freshness and dependency
audits; only the executable pass reaches native generation.

`VastitasOracle.IndexedFunctions` connects the exact source/declaration/lifting/
preparation/pass equations to both returned typed Core modules. It proves every
original source function and lifted definition has a typed audit instance,
executable static targets are concrete, their signatures match the original
definitions, emitted call IDs identify their exact specialization keys, and
recorded source calls resolve through the actual namespace. These are structural
acceptance guarantees. Typed termination follows from the later program theorem;
source evaluation preservation is a separate unproved claim.

Fifty-five cases cover capture, shadowing, unused bodies, malformed signatures,
private targets, probe separation, branch targets, nominal scope escape, forged
metadata, the 4,096/4,097 boundary and a 4,200-function dependency chain. Four more
standalone native fixtures exercise higher-order/lambda execution, indexed local
operations, a returned private function and ordered package fields. All fourteen
fixtures link only the minimal runtime. The subsequent adapters below add finite
dispatch/all-applicable-body and edit-authority composition. The public route
exposes that composition and the geometry stdlib below uses it. Whole-term
Core evaluation is covered by the later program theorem.
This plain Fn entry rejects old dispatch/edit envelopes explicitly.

#### Internal finite dispatch over indexed method bodies

`IndexedDispatchSource` retains the same generic/abstract selector declarations
and rich method bodies. A method has the existing scalar selectors, capabilities
and scalar/Pair result contract; indexed values remain local data, never keys.
The adapter projects declaration headers into the actual namespace and finite
dispatch engines. Placeholder bodies are never accepted as method implementations.
Source positions and complete resolved headers are independently compared, with
the actual rich body retained at its original position. Ordinary method ownership,
scalar membership ownership, visibility and abstract contract authority still
use the exact defining module.

`IndexedDispatchPreparation` runs the real `DispatchChecker.prepareFamilies`,
retaining its accepted `Dispatch.checkWith` equation and fulfilled contracts.
The nominal/capability product order, complete key-space ambiguity checks,
contract-domain union and exact selected result contract are unchanged. Every
`applicablePairs` entry becomes a source specialization, including nonwinners
and concrete keys outside the callable domain. An independent equality check
rejects omitted or invented method/key entries. Each body can create indexed
objects, call ordinary data/higher-order functions and use independent lambdas.
Each lexical method lambda is lifted once and shared across concrete keys;
different source lambdas retain different identities even with identical spans
and bodies. Key expansion therefore does not multiply the lambda budget.

Both the complete audit pass and executable pass use the Fn compiler above.
Generic arguments infer independently, once and in source order; their scalar
tuple selects the actual checked winner without consulting an expected result.
A separate ledger re-resolves the generic path and checks its admitted key,
selected method and emitted source definition. Core typing independently checks
the resulting call signatures, nominal indices, scopes and dependency order.
All ordinary source functions and lifted lambdas retain the same coverage audit.

An inferred header uses `domain: null` on the wire. The kernel checks the
assembled selectors and capabilities and unions their applicable keys with
the declared contracts. An explicit array keeps its previous meaning,
including an empty array. A static family binding uses this same dispatcher;
the frontend sends neither the inferred keys nor the winner.

`VastitasOracle.IndexedDispatch.applicable_body_checked` connects every actual
applicable pair to a typed body in the returned audit Core. `source_body_checked`
and `lifted_definition_checked` cover original functions and lambdas.
`dispatch_call_selected` establishes the existing independent `Dispatch.Selection`
relation for every recorded generic call, together with namespace resolution and
exact source-target lookup. Reconstruction equations tie these results to the
same headers, rich bodies, declaration environment, expansion and final passes.

Thirty-seven regressions cover nonwinning/out-of-domain bodies, abstract
contracts, nominal selectors with equal inhabitants, capability order, exact
ownership, capture/shadowing, recursion and forged expansion/target records.
Four additional native fixtures execute indexed/higher-order method bodies,
contract-domain calls, nominal selectors and Pair results (eighteen in total).
The adapter rejects edit/authority envelopes and old unconnected method bodies.
The authority composition below adds the entry used by the public route.
The later stdlib and checked-Core evaluation increments below compose this
foundation; the plain dispatch adapter itself is not the public entry.

#### Internal edit authority over indexed contribution bodies

`IndexedAuthoritySource`, `IndexedAuthorityPreparation` and
`IndexedAuthorityCheck` connect the rich source AST to the actual
`Authority.assemble` result. Grants, nested loans, transfer histories,
returned-loan and seal checks, final finite families and winning footprints
come from that existing assembler. The complete final headers also pass the
existing declaration validator; placeholder bodies never replace rich body
checking. Transferred edit authority still grants neither scalar membership
nor abstract contract ownership.

Contribution declarations retain enclosing lexical scopes and rich methods.
Canonical contribution IDs and original method positions connect each applied
body to the checked trace; the complete resolved headers must match the final
assembled method list. Every applicable pair becomes a specialization,
including nonwinners and keys outside the callable domain. Unapplied methods
expand against the same final hierarchy and capabilities, with the existing
4,096 audit-specialization bound. Their complete reconstructed audit headers
must equal the actual assembler's discarded audit. They never enter the
dispatch candidate table.

Each prepared definition has both its canonical generic/function owner and
its lexical body scope. A contributed method keeps the defining generic ID
after a permanent transfer, while its private helper paths and indexed type
annotations resolve in the contributor's module. Lifted lambdas retain that
same source scope and original definition. Scope and identity are independently
audited before and after signature preparation.

The separate audit pass checks all ordinary functions, applied/unapplied
specializations and lifted lambdas. The executable pass excludes unapplied
definitions and any lambda originating in them. Independent instance, origin
and static-target checks reject a forged candidate mapping, exclusion set or
unapplied executable target. Both passes then undergo actual common-Core
typing/freshness/dependency audits. Only the executable result reaches native
generation.

`VastitasOracle.IndexedAuthority` retains the exact assembler, source-method,
expansion, lifting, preparation and lowering equations. Its theorems expose
the actual authorized trace and final footprints, nominal owner/lexical scope,
complete typed body coverage and executable exclusion of unapplied origins.
These are structural acceptance guarantees; the later program theorem supplies
typed termination. Whole-source evaluation preservation and native implementation
refinement remain unproved.

Thirty-nine regressions cover nested loan suspension/return, explicit delegation,
contained regions, transfer and revoked old authority, returned Open obligations
and repair, exact private scope, all-body checking, final out-of-domain footprints,
contribution order, empty-root assembly, scope escape and forged metadata.
Four additional native fixtures execute nested contribution helpers, transfer,
obligation repair and the empty-assembly path (twenty-two at that increment).
The bare opened-object fixture brings the current standalone native suite to
twenty-three, retaining its opening identity through a block and local aliases.
The public route decodes the indexed package requests and runs this combined
checker on their pure bodies, for these requests and those of the geometry
stdlib below. The explicit library export also supports legacy syntax in the
same closure.

### Indexed applications and scopes

Family parameters distinguish classification domains, coefficient markers,
objects and natural indices. An object parameter admits the entire finite
implementation domain carried by the supplied object, not just one observed
implementation. Constraints express exact object equality, equal coefficient
bases and an object's stated coefficient marker. Point and morphism backend
representations are sealed, have two object arguments and require an explicit
same-base contract. The public declaration spelling does not choose one.

Canonical objects refer to global declaration IDs. Locals carry an object type
and a nominal brand. Equal markers, descriptors or dimensions do not equate
references. In particular, a coefficient marker cannot substitute for a global
object, and two global declarations of the same implementation remain distinct.

All object indices contribute to the generic scope traversal, including indices
of tokens with empty runtime representations. Substitution fixes globals,
requires unique local sources and preserves the source's exact object type.
The internal Core has a separate checked call substitution relation that permits
whole-domain refinement, rechecks every dependent argument after substitution
and fixes globals. `IndexedArgumentSafety`/`IndexedCallTransport` connect those
calls to typed evaluation. Native refinement remains outside the proof boundary.

### Independent checks and proof boundary

`Entry.Valid`, `Family.Valid`, `Parameter.Accepts`, `Constraint.Holds`,
`Environment.Valid` and `Application.Valid` specify logical conditions separately
from the executable environment/application checks. `Entry.Valid` and
`Environment.Valid` are in `IndexedValidity.lean`, the others in
`Indexed.lean`. `CheckedEnvironment` retains
the exact environment and its successful audit; `CheckedApplication` is indexed
by that same checked environment. The public protocol does not deserialize either
checked record.

`VastitasOracle.Indexed` proves checker/proposition equivalence, validity of
those checked records, exact input correspondence, acyclicity of all nonempty
inheritance chains, preservation of globals and family IDs under substitution,
and the local-brand scope consequence. These proofs import the actual kernel
records and algorithms. They do not prove indexed program evaluation, frontend
resolution, source-to-Core correspondence, mathematical scheme axioms or native
code equivalence.

`IndexedRegression` exercises declaration-order changes, coherent renaming,
non-geometric `VectorShape` and `Position` families, missing/duplicate IDs,
wrong kinds/arity, base mismatch, cyclic/incompatible inheritance, complete
finite domains, distinct global/local identities, hidden token escapes and
invalid substitutions. It runs in the common no-mathlib regression script.

The public integration updates the frontend and the kernel together and retains
unresolved namespace provenance. The public route uses the common checker and
native generator. Their exact returned Core is covered by `IndexedProgramSafety`;
the migration acceptance map separates this from full source/native equivalence.

### Single-witness existential contracts

`IndexedPackages.lean` gives package contracts one explicit object witness and
an ordered list of bound family applications. A bound index is the witness,
a declared global object, a coefficient/domain marker or a natural index; it
cannot contain an unbound local object. The complete finite witness domain is
retained after hiding and opening. A symbolic representative validates the
contract before any payload is inspected.

A payload must fit the declared witness domain, preserve its marker, and have
exactly the fields obtained by instantiating the same templates at that witness.
Every field application is independently checked. This rejects a point from a
different object, a changed base, dropped/extra fields and hidden free brands.
A narrower concrete implementation may be packaged under a broader admitted
domain, but that does not add capabilities to the domain visible after opening.

Opening synthesizes a local witness and fields, then independently audits them.
The brand serial must differ from every local serial in the supplied allocation
context, including locals with different claimed type metadata. The field
annotations must use that exact fresh witness and remain scoped with it. Opening
the same package twice therefore produces distinct brands while the first is
retained in the context. The internal Core supplies its complete variable context
and additionally audits unique allocation serials over all function parameters
and allocation nodes. Runtime value correspondence is established by
`IndexedPackageSemantics` and composed by `IndexedProgramSafety`.

`VastitasOracle.IndexedPackages` proves the executable audits equivalent to their
independent propositions, field/witness association, absence of any other free
local field index, scoped opening fields, brand freshness and distinct reopening.
These package-layer theorems concern the exact checked **type annotations**.
The Core layer below additionally checks actual field terms; the later
`IndexedPackageSemantics` lemmas connect them to runtime payloads.

### Closed primitive binding inventory

`IndexedPrimitiveBinding.lean` declares the explicit bindings of a closed finite
registry. `IndexedPrimitiveShapes.lean` defines the shape that describes a
binding's operands, their agreements and its result.
`IndexedPrimitiveValues.lean` defines the logical values of the Core semantics
(`Value`), the erased runtime values of generated programs
(`PrimitiveRuntimeValue`) and the erasure between them.
`IndexedPrimitiveDescriptors.lean` defines what a binding's
[registry entry](../appendix/glossary.md#registry-entry)
(`PrimitiveDescriptor`) holds: its shape, its validity contract, its two
evaluators, its lowering, the literals a generated module declares once for
it and its [derivative rule](../appendix/glossary.md#derivative-rule). The evaluators are `eval` on logical values and `evalRuntime` on erased
values. `IndexedPrimitiveRegistry.lean` holds one registry entry per
binding, and `IndexedPrimitives.lean` derives every
binding's validity contract, operand association, result inference and operand
count from it; the argument hints of `IndexedCore.lean` and the role table of
`IndexedSourceDiagnostics.lean` come from the same shape. The two evaluators of
`IndexedSemantics.lean`, `evalPrimitive` and `evalRuntimePrimitive`, apply the
entry's evaluators. `PrimitiveBinding.erasedCall?` of `IndexedPrimitiveCalls.lean`
names the runtime operation of a call. Whether a call allocates comes from the
shape:
`Shape.allocates` holds when the result template is a fresh object, and
`PrimitiveBinding.allocates` reads it off the entry. The fresh-slot premise
`PrimitiveFresh` of `IndexedSemantics.lean`, the brand that
`IndexedSourceBodies.lean` draws for a call and the allocation serials of
`IndexedTypeAudit.lean` test that flag. The `descriptor` binding is the one
allocating binding.

The wire form of a primitive comes from one table. `IndexedPrimitiveFamilies.lean`
lists one [primitive family](../appendix/glossary.md#primitive-family) per wire
`op`: its fields with their kinds, in wire order, and how the resolved fields
build the binding. The decoder of
`IndexedDeclarationProtocol.lean` admits only those fields. The resolver
`resolvePrimitive` of `IndexedSourceChecker.lean` resolves them and builds the
binding through the family. The frontend reads `primitives` of
`cli/Frontend/Indexed.lean`, which `scripts/check_primitive_table.py` compares
with the families. A binding that the checker derives from a morphism, isomorphism or
Cartesian-square declaration has no family. Neither has a step binding of
[compiled reverse Core](../appendix/glossary.md#compiled-reverse-core),
`smoothApply` or `cotangentJacobian`. Only the kernel declares these
bindings, after acceptance, so no source or wire request names them.

The thirteen frame bindings take their registry entries from
`IndexedFrameRegistry.lean` and their validity contracts from
`IndexedFrameContracts.lean`. A frame binding embeds each frame it applies as
a `FrameRef`: the frame declaration, its smooth object, its matrix `P` and its
inverse `Q`. Its contract requires every embedded copy to equal the
declaration, so the declaration audit rejects a forged object, matrix or
inverse. The shapes keep frames static: an array names its frame and a frame
matrix its two frames as indices, so an operand in another frame is a
mismatch of the call, not a run-time failure. The logical evaluator keeps
frame arrays and frame matrices apart from fibers (`IndexedValue.frameArray`,
`IndexedValue.frameMatrix`). The erased evaluator and the lowering apply the
operations of `FrameRuntime` and `SmoothRuntime` on the embedded matrices, and
a generated module declares each such matrix once (`SharedLiteral.frame`).
The [specification of `std::geometry::frame`](../spec/std-geometry-frame.md)
states their laws, and [Verification boundaries](../verification.md#frames-and-physical-dimensions)
their theorems.
[Add an indexed primitive](../development/primitives.md) lists what one more
binding touches. `IndexedDescriptorExample` defines a `PrimitiveDescriptor`
value and a `PrimitiveFamily` value outside the registry.
`IndexedDescriptorRegression` runs on the first the shape derivations that
each derived table reads, the evaluators and the lowering, and on the second
the decoder and resolver steps that take a family.

No source spelling, arbitrary native symbol, certificate string or `trusted` flag
chooses an implementation. The binding IDs, operand annotations and result
annotation are independently audited against the same checked environment.

The table lists the bindings of this profile. [Presented affine
geometry](../affine-geometry.md) describes the relative bindings, and [Smooth
affine declarations](../language/smooth-declarations.md) describes the smooth,
fiber, tape and metric bindings, [Frames](../language/frames.md) the
frame bindings, and [Spectral observations](../language/spectral-observations.md)
the spectral bindings, whose implementation is described above.

| Registry entry | Operand and result contract | Additional obligation |
| --- | --- | --- |
| Descriptor construction | `Nat` to a local object of the named implementation | Implementation exists; supplied brand serial is fresh |
| Global object | No operand; exact canonical global reference | Global declaration resolves to a valid implementation |
| Origin | Object X to the bound point family at X and the explicitly bound global base | Every implementation in the binding domain supports origin; object/base markers agree |
| Identity | Object X to the bound morphism family at X,X | Family is a sealed morphism representation; complete input domain is admitted |
| Dimension | Object to `Nat` | Every implementation in the binding domain supports finite dimension |
| Composition | Bound-family Y→Z and X→Y to X→Z | Exact family IDs, exact middle object, valid input and output family constraints |
| Application | Bound-family X→Y and point at X over S to point at Y over S | Exact family IDs and source object; preserve S exactly |

Input object annotations must refine the binding's whole finite domain. Keeping
an original narrow brand cannot bypass a broader current annotation that admits
an implementation without the required capability. Conversely, the independently
checked reference/annotation relation rejects an unsupported narrowing.

Result synthesis is followed by `checkPrimitive`; directly supplied
or mutated candidates pass the same independent `PrimitiveTyped` audit. Oracle
proofs connect the checked result to that judgment, including application test
objects, composition endpoints, fresh descriptor construction and whole-domain
origin/dimension support. None of these contracts proves mathematical scheme
axioms or native equivalence. The common source checker uses these exact bindings;
`IndexedSemantics` and `IndexedProgramSafety` supply typed evaluation, and
`GeometryResults` supplies finite legacy result compatibility.

`IndexedPackageRegression` and `IndexedPrimitiveRegression` add 45 direct cases,
including repeated openings/repacking, false field associations, abstract-domain
capability loss, changed family IDs, false result endpoints and reused brands.
Wire versions 2–6 retain their source contracts; their final lowering passes
through the common declaration-driven Core.

### Audited Core and native generation

`IndexedCore`, `IndexedTyping` and `IndexedTypeAudit` compose the declaration,
package and primitive contracts over actual terms. Every node carries an audited
result, and every function body is checked, including unreachable functions and
both branches. Calls use signatures extracted from the same module and actual
call IDs feed the existing dependency-order audit. There is no separate trusted
dependency graph. The entrypoint must have no arguments and return `Int`.

Object ascription preserves the original reference but restricts operations by
the current static domain. Variable lookup checks the entire annotation, so a
forged variable type cannot recover a discarded capability. Dependent calls
preserve exact indexed endpoints; object-valued calls introduce a fresh caller
identity. Different branch results require a fresh merged identity even for a
constant condition. Numeric allocation serials are unique across all allocation
sites and object parameters, independently of claimed type metadata.

Lexical scopes and existential openings reject result types containing fresh local
indices. A bare object may leave an opening because its domain/marker type does
not index its own identity. The block result and its local aliases retain that
opening's brand; another opening, construction, or object-returning call does
not acquire it. Dependent fields still require repackaging. This is intentional
in both `HasType` and the source `checkEscape` rule; the actual module freshness
audit and typed evaluation cover the retained result reference. It does not add
a full source/native refinement theorem. References already present inside an
outer indexed value remain in scope even when that object's original binding
was anonymous. Packages use an
explicit finite case table indexed by domain and coefficient marker, at most
64 cases per declaration. Two cases cannot share a witness type, that is the
same domain and coefficient marker. Lookup uses that exact pair, so cases whose
domains are nominally related stay distinct and unambiguous. Runtime objects and dimensions
are never case or dispatch keys. Fields use the single-witness templates above.

`VastitasOracle.IndexedCore.checkModule_acceptance` identifies the exact input
module and combines its complete structural typing, declaration/freshness,
actual dependency order and entrypoint checks. Additional consequences cover
scopes, ascription, dependent substitution, primitive contracts and payload
association. Constructive checker/proposition equivalence lemmas shared with
the oracle live in `IndexedAudit` and `IndexedContractAudit`, allowing executable
decisions without classical choice or mathlib. Existing oracle names are exported.

The lowering to MidIR takes a request with the certificate of the complete audit.
The link starts at the entry, or at the calls of a resource schedule. A
library starts at the root functions and the families the root edits or seals.
The closure follows calls and static references and includes all emitted
siblings. The linker relocates a compiled reverse site and its caller
together. The ledger gives every original symbol its local address or
records its exclusion. The list of omissions distinguishes unreachable
families from declarations without instances and resource functions.
`VastitasOracle.EmittedProgram.core_checked` proves that the Core
checker accepts the module that it lowers. Representations come from validated family
contracts. A package value of the runtime holds the witness and every ordered
field. Symbols are numeric identifiers, so no source name reaches the LLVM text.
The program calls `PrimitiveRuntime`, whose finite operations for these objects are
descriptors, origins, identities and their composition/application. Type identity,
classification and coefficient markers may be erased after checking; equal runtime
descriptors confer no static compatibility. This runtime is not an arbitrary
scheme implementation.

An [option](../language/types.md#option-types) is a pure value of Core:
the type `PureType.option` with the values `absent` and `present`. Core has
no term for `match`. The body checker (`Arms.plan` in
`IndexedFunctionBodies.lean`) binds the subject once and turns the arms into
a chain of branches. The test of an arm uses the unary step `isPresent` and
Boolean negation, and the arm reads each payload that it names with the step
`payload`. The last arm has no test, because the patterns leave no other
value. The step `payload` is total: on an option without a value it gives
the default value of the payload type. The checker places that step behind
the test for a value, or in the last arm. MidIR has one opcode with the
payload type for each of the four steps. The LLVM text has one runtime call
for each, and its line ends in the mark `; step.<step>:<kind>` with the kind
of the payload, from which the reader takes that kind.
`OptionRegression` compares the Core value, both MidIR phases, the LLVM model
and the text read again, and `tests/options.lean` has the public commands.

A [vector](../language/types.md#vector-types) is a pure value of Core too:
the type `PureType.vec` with the item type `VecElem.int` and the value
`Value.vector` with a list of integers. Core has four steps. The unary step
`emptyVec` gives the vector without an item, and the binary step `push`
gives a vector with one more item at its end. The unary step `length` gives
a `Nat`, and the binary step `item` gives an option of the item at an
index, without a value where the index is negative or not below the length.
The source has no form for `push`. The body checker turns `[a, b]` into
`emptyVec` and one `push` for each item, and it turns an index of type `Nat`
into an `Int` first. MidIR has one opcode with the item type for each step
(`vec_new.v1`, `vec_push.v1`, `vec_len.v1` and `vec_get.v1`). The LLVM text
has one runtime call for each, and its line ends in the mark
`; step.vec_<step>` with the slots of its operands. A vector is one object
of the exact runtime, so a vector and an option pass between the code of
the two checkers as that object. `VectorRegression` compares the Core value,
both MidIR phases, the LLVM model and the text read again, and
`tests/vectors.lean` has the public commands.

> **Implementation note.** `push` copies the items of its operand, so a
> vector expression with `n` items takes time proportional to `n²`, and each
> read of an item allocates its option. Both are recorded gaps of the
> [performance contract](../storage-ownership.md#fast-like-c), and
> [History](#history) names their issue.

An [integer of a fixed width](../language/types.md#integer-types-of-a-fixed-width)
is a pure value of Core as well: the type `PureType.fixed` with a kind
`FixedInt`. It has no value constructor of its own. A value of a type with a
sign is `Value.integer`, a value of a type without one is `Value.natural`,
and the typing of a value keeps it in the range of the kind. Core has two
unary steps. `literal kind n` on the unit operand gives the value `n`, and
its typing requires `n` in the range of the kind. `widen kind` gives the
value as an `Int`. The comparisons of Core take two operands of one kind.
The body checker gives an integer literal the step `literal` where the
expected type has a kind, and it turns `int` of a value of a kind into
`widen`. `int` gives its argument the type `Nat` for a literal. An argument
with a variable of a kind as a result (`fixedResult`) has its type without
that context, and so has an argument whose results are variables and calls
alone (`ownType`): no literal of it takes a type from the context. A minus sign in front of a literal gives a literal of a kind
with a sign alone (`fixedNegation`), as in the checker of macros and IO.

The five names are not reserved, so a module can declare one of them. The
elaboration of an annotation (`Source.Bodies.type`) refuses an integer type
of a fixed width whose name a declaration, an import or a dependency alias
of the module has (`Source.Bodies.taken`, `E_TYPE`). Every type of a
signature and of a body passes there, so one source has one reading: with
an abstract type `U8` in the module, the request that lists `f(x: U8)` as a
direct function fails, and the request that lists it as a method of the
selector `U8` is the one that the kernel accepts. The straight fragment of
the validator (`StraightLine.simple`) leaves out the step `widen`, which
`walk` does not match.

MidIR has no opcode for these types. The type lowering gives `int` for a
kind with a sign and `nat` for a kind without one. A literal is the
constant of that type after the instructions of its operand, `widen` of a
kind with a sign appends no instruction, and `widen` of a kind without a
sign is `nat_to_int.v1`. A comparison is the exact comparison at `int` or
`nat`. A value is the object of the exact runtime that the macro and IO
language has for it, so it passes between the code of the two checkers as
that object. The rank check of a loop reads `widen` as the number of its
operand. `FixedRegression` compares the Core value, both MidIR phases, the
LLVM model and the text, and `tests/fixed.lean` has the public commands.

> **Implementation note.** A value of these types is an object of the exact
> runtime and no machine integer, so each comparison is a call of the
> runtime. This is a recorded gap of the
> [performance contract](../storage-ownership.md#fast-like-c), and
> [History](#history) names its issue.

A [result](../language/types.md#result-types) is a pure value of Core: the
type `PureType.result` with the types of its value and of its error, and
the values `success` and `failure`. The two types are objects of the exact
runtime (`PureType.boxed`), and a result is none, so a result is no part of
a result and no payload of an option. Core has five unary steps. `success`
with the type of the error and `failure` with the type of the value build a
result, `isSuccess` tests for a value, and `successValue` and `failureValue`
with both types read a part. A read is total: on a result with the other
part it gives the default value of the type that it reads, and the default
value of a result type is `success` of the default of its value type. The
body checker takes both types of `Ok(e)` and `Err(e)` from the expected
type. `Arms.plan` turns the patterns `Ok(p)` and `Err(p)` into the test
`isSuccess` or its negation and a read behind that test, as it does for an
option. `displayable` of `IndexedObservation.lean` excludes a result, so no
stream shows one.

MidIR has the type `Ty.result` and one opcode for the five steps
(`Opcode.resultOp` with both types and a `ResultOp`): `result_ok.v1`,
`result_err.v1`, `result_is_ok.v1`, `result_get_ok.v1` and
`result_get_err.v1`. The LLVM model has the kind `outcome`, and the text has
one runtime call for each step. Its line ends in the mark
`; step.<step>:<kind>:<kind>` with the kinds of the value and of the error,
from which the reader takes both: the two colons keep the mark apart from
the mark of a step on an option. A read passes the default of its part as
the read of a payload does. The runtime object has one field, with the tag
0 for a value and the tag 1 for an error, which is the object of the macro
and IO language, so a result passes between the code of the two checkers as
that object. `ResultRegression` compares the Core value, both MidIR phases,
the LLVM model and the text read again, and `tests/results.lean` has the
public commands.

> **Implementation note.** `Ok` and `Err` allocate an object, and the test
> and each read are calls of the runtime. This is a recorded gap of the
> [performance contract](../storage-ownership.md#fast-like-c), and
> [History](#history) names its issue.

The [error types](../language/types.md#error-types) `ErrorKind` and
`UTF8Error` are pure types of Core too: `PureType.code` with a kind
`ErrorCode`, which is `errorKind` or `utf8Error`. A value of such a type is the `Value.natural` of its number:
the tag of a kind of an IO error, below 39, or the byte offset of a
`UTF8Error`. The typing of a value sets no bound on the number. Core has
two unary steps, and both leave the value as it is.
`encode kind` gives a `Nat` the type of the kind, and `decode kind` gives
the number of a value of the kind as a `Nat`. No operator of Core takes an
operand of these types. The body checker reads `ErrorKind::Name` as
`encode` of the tag of the name (`kindConstant?` of
`IndexedFunctionBodies.lean`, with the names of `ErrorCode.kindNames` in
the order of their tags), and it turns `==` and `!=` of two kinds into the
comparison of their `decode` steps. No form of the source gives another
`encode`, so a value of type `ErrorKind` that the ordinary checker makes has
a tag below 39. `kindConstant?` leaves the path to the resolution of names
where a binding in scope has the name `ErrorKind`, where a declaration, an
import or a dependency alias of the module has it
(`Source.Bodies.taken`) and where the path or its first segment names a
declaration. The elaboration of an annotation refuses an error type whose
name the module has, as it does for an integer type of a fixed width
(`namedIn` of `IndexedSourceBodies.lean`, `E_TYPE`). `taken` reads the
index of the ordinary checker: in a file with macros or IO, a macro, a
function that the token replay reads and an import of one are not in it, and
the token replay reads both names by their text. `displayable` excludes
both types. The straight fragment of the validator leaves out both steps.

The runtime gives an error of the system without a name of the list a tag
from 39 on (`osKinds` of `cli/Runtime/IOError.lean`). Such a value has the
type `ErrorKind` and equals no constant.

MidIR has no opcode and no type for an error type. The type lowering gives
`nat`, and `encode` and `decode` append no instruction, so the constant of a
kind is the constant `nat.const.v1` of its tag and the equality of two kinds
is the exact comparison at `nat`. The runtime object is the `Nat` that the
macro and IO language has for a kind and for a `UTF8Error`, so a value
passes between the code of the two checkers as that object.
`ErrorCodeRegression` compares the Core value, both MidIR phases, the LLVM
model and the text, and `tests/error_types.lean` has the public commands.

> **Implementation note.** A kind is an object of the exact runtime and no
> machine integer, so each constant and each equality is a call of the
> runtime. This is a recorded gap of the
> [performance contract](../storage-ownership.md#fast-like-c), and
> [History](#history) names its issue.

The type of an [IO error](../language/types.md#io-errors) is the pure type
`PureType.ioError`. `IOFault` of `IOFault.lean` has the eight constructors
in the order of their tags, and `IOPart` has the five that hold a part, with
the type of the part: `UTF8Error`, `Nat`, `Nat`, `I32` and `ErrorKind`. The
module imports nothing of the kernel, so the values and the types both read
it. A value is `Value.fault tag part`, and the part of a constructor without
one is the unit value. Core has three unary steps. `fault tag` makes the
error of the constructor from its part, or from the unit value.
`faultTag` gives the tag as a `Nat`. `faultPart part` gives the part of an
error of that constructor, and the default value of the type of the part for
an error of another constructor. No operator of Core takes an operand of the
type.

The body checker reads a path from `IOError` under the condition of
`ErrorKind::Name` (`faultName?` and `faultOwner` of
`IndexedFunctionBodies.lean`): no binding in scope has the name `IOError`,
no declaration, import or dependency alias of the module has it, and the
path names no declaration. `IOError::Name` and `IOError::Name(e)` are the
step `fault` of the constructor with that name, `IOError::from_raw_os_error`
is the constructor `Os`, and `IOError::from(e)` is the value of `e` for an IO
error and the constructor `Kind` for a kind. A pattern `IOError::Name` tests
that `faultTag` of the value equals the tag (`holdsFault`), and a pattern in
parentheses reads `faultPart` under that test. So the checker reads a part
only where the tag is that of its constructor. The checker of macros and IO
reads a name alone with a capital letter as a constructor of the type of its
place. `Arms.plan` refuses such a name as a binding where it is a
constructor of an IO error at an IO error, or the name of a kind at a kind
(`E_MATCH`), so no pattern has one meaning for each checker. The arms cover
an IO error
where one of them reads every value or where they have each of the eight
constructors with a pattern that covers its part (`Arms.covers`).
`displayable` excludes the type. The straight fragment of the validator
leaves out the three steps (`StraightLine.total`).

MidIR has the type `Ty.ioError` and three families of exact operations:
`fault tag`, `faultTag` and `faultPart part`, which are 14 entries of the
registry, `fault_<key>.v1` for the eight constructors, `fault_tag.v1` and
`fault_get_<key>.v1` for the five parts. Each
is one function of the exact runtime (`faults` of `cli/Runtime/Exact.lean`).
The runtime object is the one that the macro and IO language has for an IO
error: the scalar of the tag for a constructor without a part, and an object
with the tag and the part as its one field for the others. So an error
passes between the code of the two checkers as that object. In the LLVM
model an IO error has the kind `fault`, which is the payload of an option
and a part of a result as the other boxed kinds are. `IOErrorRegression`
compares the Core value, both MidIR phases, the LLVM model and the text, and
`tests/io_errors.lean` has the public commands.

> **Implementation note.** An IO error with a part is an object of the exact
> runtime, and the test of a constructor and the read of a part are calls of
> the runtime. This is a recorded gap of the
> [performance contract](../storage-ownership.md#fast-like-c), and
> [History](#history) names its issue.

The type of a [string](../language/types.md#the-string-type) is the pure
type `PureType.string`, and a value is `Value.text value` with a string of
Lean. Core has three unary steps and one binary step. `text value` makes the
string of a literal from the unit value. `byteLength` gives the number of
the bytes of the UTF-8 encoding as a `Nat`, and `scalarLength` the number of
the scalars. `boundary` takes a string and an `Int` and gives whether the
offset begins a scalar or ends the string. `==` and `!=` compare two
strings, and no other operator takes an operand of the type.

The request has a literal as its spelling with the two quotes. The body
checker decodes it (`textLiteral` of `IndexedFunctionBodies.lean`, with
`SourceText.stringValue`), and the checker of macros and IO decodes a
literal with the same function, so one literal is one string for both. The
reader of the source text reads the spelling again from the first quote
through the last (`MethodBodyText.lean`) and refuses a request with another
one. `textLength` and `textBoundary` refuse a receiver that is no string,
and `textBoundary` converts an offset of type `Nat` to an `Int`. `type` of
`IndexedSourceBodies.lean` refuses the type `String` in a module whose
declaration, import or dependency alias has the name (`namedIn`, `taken`),
as it refuses an error type there. The body checker refuses the path
`String::new` in every module (`refuseTextPath`): the checker of macros and
IO reads that path as the empty string whatever the module declares, and the
driver gives it every function with the path, so a request that gives such a
function to the body checker has another reading of the source.
`displayable` excludes the type. The
straight fragment of the validator leaves out the steps
(`StraightLine.total`).

MidIR has the type `Ty.string`, the constant `text value` with the one
entry `text.const.v1` of the registry for every literal, and the family
`textOp` with the entries `text_bytes.v1`, `text_scalars.v1` and
`text_boundary.v1`. The equality of two strings is the exact comparison at
`string`. In the LLVM model a string has the kind `text`, which is boxed, so
it is the payload of an option and a part of a result. The text of a module
has the bytes of each literal as a private constant without a final NUL,
one call of `vastitas_text_v1` with the constant, the number of its bytes
and the number of its scalars, and one call for each step (`textGlobal` and
`textLines` of `ExactFlowPrint.lean`). The tag of the literal after the call holds each
byte as a backslash and two digits, as the constant does, so no byte of a
literal is a character of a line, and
the reader of the text compares the constant, the two numbers and the tag.
A byte of a literal therefore takes six bytes of the text, and the
[limit of the LLVM text](../language/limits.md#limits-of-llvm-builds) bounds
the literals of a module.
The functions of the runtime are in `cli/Runtime/Exact.lean`. The runtime
object is the string object that the macro and IO language has for an owned
string, so a string passes between the code of the two checkers as that
object. A borrowed string of that language is a view and no such object,
and it does not pass. `StringRegression` compares the Core value, both MidIR
phases, the LLVM model and the text, and `tests/strings.lean` has the public
commands.

> **Implementation note.** Each evaluation of a literal allocates an object
> and copies the bytes, and each step on a string is a call of the runtime.
> This is a recorded gap of the
> [performance contract](../storage-ownership.md#fast-like-c), and
> [History](#history) names its issue.

`IndexedCoreRegression` has 34 cases, including actual package/function/primitive
composition and forged annotation, substitution, scope, freshness, declaration
and dependency failures. `bash scripts/check_indexed_native.sh` compiles and runs
the LLVM modules of the fixtures of this and the other indexed regressions, and
compares each whole integer result. Both OS no-mathlib CI jobs run it.

The public route parses and independently resolves declarations. The structural
theorem alone does not establish evaluation; `IndexedProgramSafety` supplies
typed evaluation and activation/world correspondence. Full source operational
correspondence and native refinement remain outside the migration's claims.

### Geometry standard-library declarations

`stdlib/src/geometry` is an explicit path package using the public source
checker; since its `scheme::affine` module declares
[presented affine geometry](../affine-geometry.md), its closure has no
`legacy_geometry`. It declares separate `QQ`/`CInfReal` markers and `Scheme`/`CInfScheme`
finite classifications in sibling `scheme`/`smooth` modules, actual global base
objects, shared indexed Point/Morphism families with same-base constraints, and
the two finite Pointed package cases. `stdlib` re-exports these canonical
modules as `std::geometry::scheme` and `std::geometry::smooth`, alongside the
original arithmetic declarations. No definitions are copied into the facade.
All existing affine descriptor/origin/identity/dimension/composition/application
operations use ordinary declared primitive contracts. Each module's `pointed`
is an ordinary `.vast` function that constructs and packages data.

Twenty-four integration tests exercise both settings, alias identity, coherent renaming,
separately generated/opened/copied nominal objects, coefficient versus test-object
distinction, missing capabilities, dependent morphism calls with retained test
objects/repacking, composition with arithmetic in the same package closure,
private support visibility, external method authority, legacy client compatibility
and rejection of mutated actual wire contracts by both checking and emission.
The combined example shows 42 and the pointed example shows the dimension 3;
the smooth example preserves its explicit abstract annotation and shows the
dimension 2 after unpacking. All three exit with status 0. The implementation
still uses the finite descriptor representation; no general polynomial map, chart, tensor or numerical buffer is
added. Primitive/package proofs retain their original stated scope. Historical
Stage 2 later adds presented objects and polynomial maps as a separate,
separately checked profile ([affine geometry](../affine-geometry.md)). It does not
change this migration's descriptor objects or two-index families.

The original `stdlib` entrypoint supplies both libraries; the temporary
`stdlib/indexed` facade is removed. The geometry manifest explicitly exports
`geometry_compat` paths. Lean resolves them in the provider root, checks all
exports, and validates exact base/family/package/primitive contracts before
legacy syntax can use the same IDs and primitive emitter as qualified syntax. Exactly
one export is required only for legacy syntax; qualified calls to multiple
independent libraries remain supported. Existing declared/local names take
precedence, and visibility errors cannot fall back to builtin spelling.
Unchanged `examples/book/geometry/pointed.vast` and `examples/book/geometry/smooth.vast` run through the
same checker. Mixed syntax retains dependent endpoints and package
witnesses; capture, scope escape and unused-body checks are unchanged.

`GeometryCompatibilityRegression` checks twelve positive/negative profile cases.
`VastitasOracle.GeometryCompatibility` proves that actual public acceptance uses
the independently validated profile in the function compiler, with distinct
markers and matching origin/package roles. The program theorem supplies whole-term
Core evaluation; `GeometryResults` connects declared primitive results to the
retained finite runtime. A request with `legacy_geometry` uses the profile
below. See the
[acceptance map](#finite-geometry-migration-acceptance) for the full migration boundary.

### The compatibility profile

A request with the field `legacy_geometry` (every flat program, and the
package programs without the records of the indexed envelope) asks the
kernel for its compatibility profile
([Compatibility profile](../protocol.md#compatibility-profile)). The kernel
checks such a request with `Indexed.AuthoritySource.checkProgram`, the same
declaration, function, finite-dispatch and edit-authority checker as every
request. It does not use the old geometry elaborator's acceptance or
translate an old checked Core on the public path. Both `check` and `build`
require the common audit; code emission uses the returned executable Core
with its reverse passes compiled into Core, and audits that module again.

A flat program's functions, methods, abstract declarations and contracts keep
their bodies and spans in the one module of a package whose identity is
independent of display filenames (`flatPackage` of `cli/Frontend.lean`). Package requests
keep their package IDs, module owners, imports, visibility, grants,
contributions, delegations, transfers and assemblies.

The profile is `CompatibilityProfile.profilePackage`: a closed package of
unresolved ordinary/smooth affine declarations and an explicit compatibility
export, which `ResourceSource.Program.pureProgram` appends as the last package
of the checked program. The common declaration/profile checker validates its
two coefficient markers, finite implementations, canonical base objects,
point and morphism families, existential cases and primitive contracts. The
kernel first validates the request's namespace and rejects a request package
that claims a reserved identity. Adding the profile cannot repair an unknown
source dependency or grant imports, edits, memberships or contracts. A
program without the field uses explicit library exports and canonical stdlib
declaration IDs. `CompatibilityProfileRegression` checks that the kernel
accepts and generates a flat and a package program with the field, rejects
them without it, and rejects a field with another value, beside a
`geometry_compat` export, and a request that claims the profile's identity.

The common source compiler retains object introduction sites for parameters,
constructors, object-returning calls, branch merges and unpacking. These names and
locations affect diagnostics only. Nominal references, scope, independent Core
typing and actual dependency ordering continue to determine acceptance. Aliases
retain the original introduction; equal descriptors never identify objects.

The theorems on `ResourceSource.Wire.CheckedInput` hold for a request with the
field, with the profile as one more package of the checked program:
`GeometryCompatibility.wire_profile` and `compiler_uses_checked_profile`
connect the validated geometry profile to the one used by the function
compiler. Full source operational correspondence and native refinement remain
separate unproved claims.

`LegacyIndexed` remains an internal compatibility API for the
retained old Core and its regression/proof boundary. Their structural translation
theorem and nine direct regressions remain useful, but they no longer describe
public source acceptance. The old evaluation theorems still concern that old Core
and runtime. Ordinary compilation needs neither mathlib nor OpenBLAS.

### Indexed runtime semantics: first proved fragment

`IndexedPrimitiveValues` defines the values; `IndexedSemantics` defines their
typing against worlds and a bounded observation of the Core terms, with
strict argument evaluation, separate function activations, explicit
package witnesses/fields and the closed primitive registry. The evaluator is
internal semantic test infrastructure, has no public CLI, and does not impose
its observation fuel on generated programs. It ignores result
annotations; independent acceptance must justify those annotations.

Logical objects retain their declaration's implementation ID alongside the
actual runtime descriptor. Object typing checks that ID against the complete
declared finite domain. An activation-local world maps numeric brand serials to
objects; changing a reference's claimed type does not change its slot. Worlds
need not be injective, so two different brands may denote equal descriptors
without making those brands interchangeable in the checker. Indexed tokens
retain every object-index obligation even though their runtime representation
is empty. A package's semantic type relates its actual ordered fields to its
actual witness under a private representative world.

`VastitasOracle.IndexedSemantics` proves whole-domain object upcasts, unique
denotation of a given reference, preservation of values/results under world
extension, and fresh local binding. For every accepted closed primitive, typed
runtime operands and (for construction) a fresh world slot produce a typed
result while preserving prior bindings. `VastitasOracle.IndexedPrimitiveSoundness`
states that obligation, and the erasure below, once for any descriptor as the
structure `Sound`. Each registry entry proves its own instance in the module
of its totality lemma; `registry_sound` dispatches to the instances by
constructor, and `primitive_total_and_typed` is its corollary. `checked_primitive_semantics` uses the
actual `CheckedPrimitive`; `core_primitive_semantics` obtains the contract from
the actual Core node's typing derivation, declaration lookup and exact operand/
result conversions. Composition's middle runtime endpoints agree through their
shared nominal reference.

`primitive_runtime_erasure`, the other corollary of `registry_sound`, proves
that a successful logical evaluation of a registry entry erases to the entry's
erased evaluator on the erased operands. The erased evaluator applies the
`IndexedRuntime`, `AlgebraRuntime` or `SmoothRuntime` operation that generated
programs link, including the explicit canonical base for origin.
This operation-level theorem does not prove the generated source or Lean/C
toolchain correct. Native representation does not retain implementation IDs and
cannot supply typing or authority evidence.

Twenty semantic regressions evaluate the same three fixtures as the native
checks, repeated function/package activations, finite observation exhaustion,
nominal-world behavior, scalar and Pair boundaries, wrong arities/shapes, and
the distinction between operational evaluation and independent rejection of
forged/unused-branch annotations. They run without mathlib.

The later checked-program theorem derives typed total evaluation and allocation
freshness from the actual module audits, including dependent calls; see
[the precise premises and remaining obligations](../verification.md#indexed-term-function-and-checked-program-evaluation).
Full source operational correspondence and native refinement remain unproved.
These primitive lemmas alone do not establish the [migration acceptance](#finite-geometry-migration-acceptance)
or assert storage safety, arbitrary geometry or floating-point properties.

### Existential payload preservation

`IndexedPackageSemantics` relates actual runtime fields to the bound witness
through packing and opening. The transport follows each `BoundIndex` in the
declared template. In particular, if the witness is a global object also named
explicitly by another index, opening replaces only the witness occurrence;
the explicit global remains global. This also applies to token families whose
runtime representation is empty and to multiple heterogeneous ordered fields.

`IndexedSubstitution.valid_opening_of_shape` proves that a valid shape remains
valid at a fresh witness serial. `openPackage_success` connects that fact and the
checked allocation context's freshness to the actual generated-opening audit.
`opening_fields_semantics` then preserves the actual witness and runtime fields
at the exact reference returned by that audit. `core_pack_semantics` and
`core_opening_semantics` obtain the exact shape and payload association from
actual typed Core nodes and their declaration environment. Fresh dynamic slots
preserve previous world bindings. `IndexedEvaluationSafety` derives that
freshness throughout the unpack body; `IndexedProgramSafety` discharges its
callee contracts from the actual checked dependency order.

Eleven additional no-mathlib regressions cover a global witness equal to its
explicit global base, two fresh openings, repacking, heterogeneous field order,
forged global annotations, cross-opening field misuse, scope escape and a
non-geometric indexed token. Two standalone native fixtures exercise the
global-witness round trip and both fields after opening and repacking, bringing
the native fixture suite to five. The package operation lemmas alone do not prove
unpack-body preservation; the later term/function/program theorems supply that
composition and dependent-call transport. Legacy correspondence and
native-toolchain refinement remain pending.

## History

- The declaration base was merged in PR #188 (`09f9e9d`), and package/primitive
  annotation contracts in PR #189 (`b3f8ff7`), and Core/native generation in PR #194
  (`c29e1cd`).
- The text of this chapter was part of the chapter "Declaration-driven indexed
  source". The rewrite of the book
  ([#605](https://github.com/MGYamada/Vastitas/issues/605)) moved it here and
  put the rules of the language into the Reference chapter
  [Indexed declarations](../indexed-source.md).
- The sorted check of declaration IDs replaced a comparison of every pair in
  [#1037](https://github.com/MGYamada/Vastitas/issues/1037).
- Options and vectors of integers are pure values of Core from step 3a of
  [#1323](https://github.com/MGYamada/Vastitas/issues/1323).
  [#1336](https://github.com/MGYamada/Vastitas/issues/1336) owns the cost of
  a vector against C, and
  [#1337](https://github.com/MGYamada/Vastitas/issues/1337) the forms of a
  vector that the source does not have.
- The integer types of a fixed width are pure types of Core from the same
  step. [#1339](https://github.com/MGYamada/Vastitas/issues/1339) owns the
  forms that the source does not have for them, and
  [#1340](https://github.com/MGYamada/Vastitas/issues/1340) the cost of a
  value against C.
- Results are pure values of Core from the same step.
  [#1343](https://github.com/MGYamada/Vastitas/issues/1343) owns the forms
  that the source does not have for them, and
  [#1344](https://github.com/MGYamada/Vastitas/issues/1344) the cost of a
  result against C.
- The error types `ErrorKind` and `UTF8Error` are pure types of Core from
  the same step.
  [#1347](https://github.com/MGYamada/Vastitas/issues/1347) owns the forms
  that the source does not have for them, and
  [#1348](https://github.com/MGYamada/Vastitas/issues/1348) the cost of a
  kind against C.
- `IOError` is a pure type of Core from the same step.
  [#1352](https://github.com/MGYamada/Vastitas/issues/1352) owns the forms
  that the source does not have for it, and
  [#1353](https://github.com/MGYamada/Vastitas/issues/1353) the cost of an
  IO error against C.
- `String` is a pure type of Core from the same step.
  [#1355](https://github.com/MGYamada/Vastitas/issues/1355) owns the forms
  that the source does not have for it,
  [#1356](https://github.com/MGYamada/Vastitas/issues/1356) the cost of a
  string against C, and
  [#1358](https://github.com/MGYamada/Vastitas/issues/1358) the memory of a
  build whose string literals exceed the limit of the LLVM text.

### Finite geometry migration acceptance

This is the acceptance map for #49 and #58–63. It covers the existing ordinary
and smooth affine descriptor language. The [Stage 1 ledger](../stage1-completion.md) records the later finite storage, linear algebra and network integration and the Stage 2 performance handoff.

The implementation is declaration driven. The public route loads
`stdlib/src/geometry/{scheme,smooth}/mod.vast` through the single `stdlib`
entrypoint. Flat programs and explicit `--lib` keep their syntax; their
requests carry `legacy_geometry`, and the kernel checks them with the same
`Indexed.AuthoritySource.checkProgram`. The old checked-Core translator is not
a public acceptance path. The temporary `stdlib/indexed` facade is removed.

#### Scope of completion

The migration preserves the supported source workflows, nominal rejection rules,
finite primitive results and typed terminating evaluation of the actual returned
Core. Source compatibility is tested through `check`, `build` and generated
executables. The primitive result equations are proved against the retained
runtime definitions. Full surface operational equivalence and native toolchain
equivalence are not proved; #62 explicitly excludes those claims from this gate.
Earlier progress notes saying “legacy semantics/native refinement pending” must
not be read as either a proof of those stronger results or a requirement to prove
an entire native compiler before completing this finite migration.

The old `Declaration.TypeAnnotation`, `Elaboration` and `SourceModuleSafety`
theorems describe the retained legacy Core APIs. Public declarations instead use
`IndexedSource`, `IndexedSourceTypes`, the common function/dispatch/authority
compiler and their input-indexed certificates. Their proofs import those actual
definitions and retain the exact resolution/lowering and returned-Core equations.
No accepted old geometric body is used as evidence for a body of the common checker.

#### Special-case inventory and disposition

Paths in this table are relative to the repository. Kernel paths abbreviate
`lean-kernel/VastitasKernel/`; oracle paths abbreviate `lean/VastitasOracle/`.
“Adapter” means syntax compatibility followed by common independent checking,
not an alternative semantic acceptance rule.

| Concern / location | Current disposition and independent boundary |
| --- | --- |
| Legacy keywords, reserved names, ring positions and type syntax: `cli/Frontend/Parser.lean`, `cli/Frontend/Resolve.lean`, kernel `Surface.lean` | Adapter: retains Scheme/CInfScheme/Point/Morphism/Pointed syntax and coefficient paths. A marker is not a runtime object. Qualified indexed syntax is parsed separately. The kernel checks types independently of the parser. |
| Indexed parsing and strict wire schema: `cli/Frontend/Indexed.lean`, `cli/Frontend/Modules.lean`, `cli/Frontend/Packages.lean`, `cli/Frontend/Wire.lean`, kernel `IndexedProtocol.lean`, `IndexedBodyProtocol.lean`, `ResourceProtocol.lean` | General mechanism: unresolved paths, enclosing owners, family kinds/arity, explicit bindings and complete source bodies; no frontend-supplied authority or checked flag. A request of another version is rejected by its version alone. |
| Compatibility profile: kernel `CompatibilityProfile.lean`, `ResourceProtocol.lean`, `ResourceSource.lean` | Adapter: a request with the field `legacy_geometry` (`ResourceSource.Program.legacyGeometry`) keeps its bodies, namespaces and edit metadata. The kernel validates the request's namespace before adding an ordinary closed unresolved profile (`CompatibilityProfile.profilePackage`) and rejects a request package that claims a reserved identity. That profile passes the same declaration and role checks as a source library. |
| Namespace reservations and lookup: kernel `NamespaceResolve.lean`, `NamespaceValidate.lean`, `NamespaceLower.lean`, `IndexedSourceChecker.lean` | General mechanism with compatibility reservations: canonical package/module/declaration IDs, actual visibility/re-exports and shared-name collision checks. Indexed declarations may use geometry spellings; an ordinary function alias cannot acquire those reserved declaration roles. Modules may take the seven geometric operation names; a bare call of an operation falls back to it when the name is unbound or names a child module (`legacyFallback_uncallable`). |
| Classification and representation: kernel `Indexed.lean`, `IndexedAudit.lean`; stdlib `geometry/{scheme,smooth}/mod.vast` | Library plus general mechanism: distinct finite classifications, coefficient markers and implementations. Classification membership does not identify individual objects or add origin/dimension capability. |
| Point/Morphism/Pointed definitions: stdlib `geometry/mod.vast`; kernel `IndexedPackages.lean`, `IndexedContractAudit.lean` | Library plus general mechanism: declared indexed families, same-base constraints, sealed representations, finite single-witness package cases and ordered field templates. General test objects are permitted; Pointed specifically uses the declared base object. |
| Type annotations and legacy type names: kernel `IndexedSourceTypes.lean` | Adapter maps legacy syntax using a selected validated profile; general annotation checking validates declared kinds, sorts, arities, refinement and scope. Object-valued indices and coefficient markers remain distinct. |
| Profile selection: kernel `IndexedGeometryProfile.lean`, `IndexedSource.lean` | Explicit library contract: resolve role paths; validate both settings, distinct markers, exact family/primitive/package roles and complete domains. Exactly one export is needed for legacy syntax. Qualified indexed syntax needs no export and supports independent libraries. |
| Calls named Affine/Base/origin/id/dim/compose/apply: kernel `IndexedSourceBodies.lean`, `IndexedFunctionBodies.lean` | Adapter chooses profile declaration IDs, then invokes the same primitive emitter as qualified calls. Fallback is permitted only for an unresolved legacy name (`E_NAME`); a resolved declaration or visibility error never falls back. Operands execute once, in source order. |
| Capture and global-name handling: kernel `IndexedFunctionScope.lean`, `IndexedFunctionBodies.lean` | General mechanism plus adapter names: traverse type indices and package fields as well as expressions; distinguish global declarations from local bindings. Independent lambdas cannot capture outer bindings. Scalar/Fn signature limits remain unchanged. |
| Object identity, substitution and escape: kernel `IndexedCore.lean`, `IndexedTyping.lean`, `IndexedTypeAudit.lean` | General mechanism: unique allocation serials, fixed globals, dependent substitution, generative ordinary object returns/branch merges/openings, and traversal of every free type index, including tokens. Equal descriptors are not identity evidence. |
| Primitive behavior: kernel `IndexedPrimitiveBinding.lean`, `IndexedPrimitiveShapes.lean`, `IndexedPrimitiveValues.lean`, `IndexedPrimitiveDescriptors.lean`, `IndexedPrimitiveRegistry.lean`, `IndexedPrimitiveFamilies.lean`, `IndexedPrimitives.lean`, `IndexedContractAudit.lean`, `IndexedSemantics.lean`, `IndexedRuntime.lean`; `primitives` of `cli/Frontend/Indexed.lean` | Closed explicit registry; see the table below. The wire form comes from the family table of `IndexedPrimitiveFamilies.lean`: the decoder and the resolver read it, `scripts/check_primitive_table.py` compares the frontend's table with it, and a family grants no authority. No arbitrary native registration, certificate string or mathematical axiom is admitted. |
| Diagnostic names/locations: kernel `IndexedSourceDiagnostics.lean`, `IndexedSourceBodies.lean` | Presentation only. “Affine” introduction notes do not choose implementation, merge identities or authorize an operation. |
| Native lowering: kernel `MidIR/` and `LLVM/` | General Core lowering selected by validated binding/representation tags, not source spelling. It takes only a module whose declarations, types, scopes, freshness and actual dependencies the complete audit accepts. A pure program calls `PrimitiveRuntime` and the integer runtime. Mutable storage has operations of its own. |
| Retained legacy `Checker`, `Declaration`, `Elaboration`, `FunctionScope`, `Core`, `Semantics`, `Runtime`, `LegacyIndexed` | Internal API/regression/proof boundary. Scalar/namespace header validation remains reusable; old geometric body acceptance is not called by public `check`/`build`. Their theorems do not substitute for proofs about public indexed Core. |

The compatibility profile remains intentionally supported. Removal requires an
explicit decision to retire the corresponding old syntax, not merely deleting
reserved names. No temporary second public geometry checker remains to remove.

#### Primitive and proof inventory

Every binding is independently checked against the actual declaration environment.
Family constructors are sealed. `origin` and `dim` require capabilities for
the complete input implementation domain; arbitrary future Scheme implementations
need not provide either operation.

| Role | Contract and finite runtime result | Evidence |
| --- | --- | --- |
| Affine descriptor | Nat dimension → fresh local object of the declared implementation; runtime stores dimension | `constructor_is_generative`, `descriptor_total`, `GeometryResults.affine_result` |
| Canonical base | No operands → the exact declared global; zero-dimensional runtime descriptor | `global_total`, `global_object_descriptor`, `GeometryResults.base_result` |
| Origin | X → Point<X, declared base>; whole-domain origin support and matching marker | `origin_requires_entire_domain`, `origin_total`, `GeometryResults.origin_result` |
| Identity | X → Morphism<X,X> in the bound family | `identity_total`, `GeometryResults.identity_result` |
| Dimension | Object in an explicitly supported finite domain → Nat dimension | `dimension_requires_entire_domain`, `dimension_total`, `GeometryResults.dimension_result` |
| Compose | (Y→Z, X→Y) → X→Z; exact middle nominal reference | `compose_endpoints`, `compose_middle_agrees`, `GeometryResults.compose_result` |
| Apply | (X→Y, Point<X,S>) → Point<Y,S>; S retained exactly | `apply_preserves_test_object`, `apply_total`, `GeometryResults.apply_result` |

The first names come from `IndexedPrimitives`/`IndexedSemantics` in the oracle.
`GeometryResults` uses the profile's actual declaration lookup and the existing
registry evaluator. `declared_primitive_erasure` connects logical evaluation to
these runtime equations. `GeometryCompatibility.checked_profile` supplies the
validated profile for public inputs; `wire_dimension_result` gives a direct
public-checker instance.

The equations erase implementation/marker tags just as the runtime does. They
do not authorize mixing bases or identify two static objects; those obligations
are established before erasure. Worlds remain non-injective. The auxiliary
rational zero/identity coordinate interpretation is not a formalization of
arbitrary schemes, all points/maps, or smooth geometry.

#### Acceptance-to-evidence map

| Issue / obligation | Implementation, proof and regression evidence |
| --- | --- |
| #58 declarations, kinds, finite domains, versioned unresolved IR | [declaration audits](#indexed-declaration-foundation) and the [source reference](../indexed-source.md), `IndexedSource` and `IndexedSourceTypes`; `tests/indexed.lean`, `IndexedRegression`, `IndexedSourceRegression`, `IndexedSourceTypeRegression` cover missing/duplicate IDs, sorts/arity, marker metadata, inheritance and order. |
| #58/#63 no privileged library spelling | `tests/stdlib_geometry.lean`: `coherent_renaming_retains_contracts_without_privileged_geometry_names`, `legacy_profile_paths_can_be_coherently_renamed`, `missing_or_ambiguous_profiles_do_not_supply_legacy_meaning`; `tests/indexed.lean::nongeometric_indexed_family_uses_the_same_annotation_checker`. Renaming source, references and profile together preserves native results. |
| #59 nominal identities, substitutions and package association | `IndexedCore`, `IndexedSubstitution`, `IndexedPackageSemantics`, `IndexedWorld`, `IndexedCallTransport`, `IndexedArgumentSafety`; `IndexedCoreRegression` rejects reused brands, forged call substitutions, global rewriting and erased index obligations; package regressions test wrong witnesses and repeated openings. |
| #60 explicit primitives and trust | Registry table above, `IndexedPrimitiveRegression` and actual wire mutations in `tests/stdlib_geometry.lean`; unknown bindings, false roles/capabilities, purported owner/trusted fields and invalid constructors are rejected. No arbitrary evidence registration. |
| #61 existing stdlib workflows and representation freedom | Canonical scheme/smooth module directories, ordinary `pointed` functions, independent abstract annotations, dependent calls/repacking and native 42/2 examples. [Library documentation](https://github.com/MGYamada/Vastitas/blob/main/stdlib/docs/geometry.md#representation-and-future-design) describes future matrix/equation/subspace/opaque Stiefel/Grassmannian representations without mandatory stored charts. |
| #62 exact accepted Core, typing, all-body coverage and terminating evaluation | `ResourceSource` and `IndexedReverseCore` expose exact executable Core, and `IndexedAuthority.both_passes` the typing of both passes; `IndexedFunctions`, `IndexedDispatch`, `IndexedAuthority` cover unused/lifted/nonwinning/out-of-domain/applied/unapplied bodies; `IndexedProgramSafety.checked_functions_total_and_typed` and `checked_main_total` discharge call contracts using the actual dependency order. |
| #62 final independent codegen audit | The lowering requires a strong typed/ordered certificate. `IndexedCoreRegression` rejects forged declarations/endpoints/substitutions/packages/brand reuse before that certificate can be constructed; `TypeAuditRegression` tests that the adapter of the legacy Core rejects weaker annotation-only certificates. `scripts/check_indexed_codegen.lean` and both OS native/no-mathlib CI exercise accepted native generation. |
| #63 compatibility and documentation | Public source matrix below; unchanged flat and `--lib` programs, the rejection of other wire versions, actual wire mutations, direct namespace/profile/Core regressions, full oracle/axiom audit, this inventory and linked current specifications. |

##### Public source regression matrix

These named tests are in `tests/stdlib_geometry.lean`, using an actual copied
library package and the normal CLI and Lean backend. Valid fixtures run `check`,
`build` and the executable. The rejection matrix runs both `check` and `build`,
requires the diagnostic category, and verifies that an existing output file is
unchanged. Tests for flat old inputs remain in `tests/compiler.lean`,
`tests/functions.lean` and `tests/usability.lean`.

| Required behavior | Test |
| --- | --- |
| Standalone pointed and smooth examples with the coefficient import, declared equivalents | `legacy_examples_with_import_use_the_declared_stdlib_profile`, `pointed_and_smooth_workflows_migrate_without_erasing_abstract_annotations` |
| Dependent Point<X,S> calls, aliases, same-identity branches, repacking, anonymous outer endpoint scope | `dependent_morphism_calls_retain_the_point_test_object_through_repacking`, `legacy_and_declared_types_share_endpoints_packages_and_primitives`, `legacy_alias_branches_and_anonymous_outer_endpoints_survive_library_lowering` |
| Equal-dimensional different objects in apply/compose; wrong base or coefficient-as-object; Affine(QQ,0) vs Base(QQ) | `legacy_endpoint_base_and_scope_failures_preserve_existing_output` |
| Wrong package witness/base; escaping point/morphism/opened field; two opens; ordinary object-return generativity; distinct-object branch merge | `legacy_endpoint_base_and_scope_failures_preserve_existing_output` |
| Bare opened object survives a block, aliases and repackaging; dependent fields still cannot escape or cross openings/call activations | `opened_objects_survive_blocks_in_both_geometry_modules`, `opened_objects_do_not_export_dependent_fields_or_merge_identities`, `legacy_opened_objects_remain_first_class`; Core `escapedObjectFixture` is checked, evaluated and compiled by the standalone native regression |
| Independent lambdas and unused invalid Fn bodies | `legacy_geometry_inside_independent_lambdas_is_checked` |
| Missing capabilities, module visibility, wrong owner/base and false compatibility roles | `classification_does_not_manufacture_missing_implementation_capabilities`, `kernel_reconstructs_module_visibility_and_geometry_contracts_from_wire`, `raw_compatibility_roles_and_misplaced_exports_are_rejected` |

#### Verification and remaining boundaries

PR #240 (`f2876ef`) established the common public source checker. PR #250
(`6d1d752`) added total typed evaluation: 26 kernel regression targets,
22 native fixtures, full oracle, 14,719-declaration axiom audit and all eight
hosted checks passed. [PR #255](https://github.com/MGYamada/Vastitas/pull/255) adds the primitive result
equations and strengthens the public compatibility matrix. Its final validation
record covers 252 Rust tests (including 21 geometry tests), formatting/strict
Clippy, the 129-job kernel, 26 regression targets, 22 native fixtures, the 734-job
oracle and the 14,749-declaration axiom audit. The PR records the exact final head,
hosted macOS/Linux checks, review and merge; issue closure follows that merge.

The trust boundary includes parsing and serialization, generated source and the
Lean/C/native toolchain. Tests exercise those boundaries; the formal guarantees
start at decoded input and refer to the actual accepted Core. No theorem here
claims complete source-specialization equivalence, general geometry, mutable
storage safety, floating-point accuracy or C-equivalent performance.

#23/#24's broader identity-result/applicative decisions, #28's provenance
architecture and the unimplemented portions of #48/#52/#64 remain open.
No further dispatch keys, geometric Fn signatures, polymorphic object construction,
charts, gluing, tensors or numerical buffers are introduced by this migration.
